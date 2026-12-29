"""Call the compiled Lean verifier on normalized columns, preserving order."""

import json
import subprocess
from pathlib import Path

from .codec import integer, matrix, require, source, target, transpose, unpack

ROOT = Path(__file__).resolve().parents[1]


def core(op, value):
    exe = ROOT / ".lake/build/bin/audit-core"
    require(exe.is_file(), "run lake build in the repository first")
    result = subprocess.run([exe, op], input=json.dumps(value, separators=(",", ":")),
                            capture_output=True, text=True, encoding="utf-8")
    require(result.returncode == 0, f"Lean {op} failed ({result.returncode}) {result.stderr.strip()}")
    return json.loads(result.stdout)


def bad_pair(xs):
    """Find indices of one violation in linear time, preserving duplicates."""
    up = down = 0
    for j in range(1, len(xs)):
        b = xs[j]
        if xs[up] + b > 128 or xs[down] + b < -128:
            i = up if xs[up] + b > 128 else down
            wide = 255 * (xs[i] + b)
            return {"i": i, "j": j, "a": xs[i], "b": b,
                    "wide": wide, "narrow": min(max(wide, -32768), 32767)}
        if b > xs[up]:
            up = j
        if b < xs[down]:
            down = j
    return None


def inspect(sites):
    # Each physical operand receives a separate all-pairing verdict.
    layers = []
    for i, site in enumerate(sites):
        for key in ("weights", "residual"):
            if key in site:
                layers.append((i, key, {
                    "name": f"p{i}_{key}", "input": f"x{i}_{key}", "zero": site["zero"],
                    "k": len(site[key]), "columns": transpose(site[key])}))
    plan = core("inspect", [s for _, _, s in layers])
    entries = [{"name": s["name"], "safe": True, "mass": 0, "unsafe_columns": 0} for s in sites]
    checks = []
    for idx, (i, key, physical) in enumerate(layers):
        entry = entries[i]
        entry["mass"] += plan["costs"][idx]
        safe = True
        for j, col in enumerate(physical["columns"]):
            pair = bad_pair(col)
            if pair:
                entry["safe"] = safe = False
                entry["unsafe_columns"] += 1
                # Keep one independently checked witness for each failing site.
                if "witness" not in entry:
                    entry["witness"] = dict(branch=key, column=j, **pair)
                    checks.append({"source": col, "pair": pair})
        require(safe == plan["safe"][idx], "Lean and index scan disagree on safety")
    require(not checks or core("witness", checks), "Lean rejected the stored pair")
    return {"safe": all(e["safe"] for e in entries), "sites": entries,
            "mass": sum(e["mass"] for e in entries)}


def propose(sites):
    ss = [source(s) for s in sites]
    plan = core("propose", ss)
    return [unpack(t) for t in plan["targets"]], sum(plan["costs"])


def first_difference(expected, actual):
    if len(expected) != len(actual):
        return {"field": "site_count", "expected": len(expected), "actual": len(actual)}
    for i, (e, a) in enumerate(zip(expected, actual)):
        for field in ("name", "input", "zero", "gather", "weights", "residual"):
            if e.get(field) == a.get(field):
                continue
            bad = {"site": i, "field": field}
            if field in ("name", "input", "zero"):
                return dict(bad, expected=e[field], actual=a[field])
            desired, got = e.get(field, []), a.get(field, [])
            if len(desired) != len(got):
                return dict(bad, expected_length=len(desired), actual_length=len(got))
            for row, (r1, r2) in enumerate(zip(desired, got)):
                if r1 == r2:
                    continue
                if field == "gather":
                    return dict(bad, row=row, expected=r1, actual=r2)
                if len(r1) != len(r2):
                    return dict(bad, row=row, expected_width=len(r1), actual_width=len(r2))
                col = next(j for j in range(len(r1)) if r1[j] != r2[j])
                return dict(bad, row=row, column=col, expected=r1[col], actual=r2[col])
    return None


def comparison(original, candidate, canonical=None):
    expected, cost = canonical if canonical is not None else propose(original)
    request = {"sources": [source(s) for s in original],
               "targets": [target(t) for t in candidate], "cost": cost}
    verified = core("verify", request)
    mismatch = first_difference(expected, candidate)
    require(verified == (mismatch is None), "serialized candidates disagree with the Lean verdict")
    result = {"ok": verified, "mass": cost, "sites": len(original)}
    if verified:
        result["gather_rows"] = [len(t.get("gather", ())) for t in candidate]
    else:
        result["difference"] = mismatch
    return result, request


def evaluate(sites, rows, wide=False, order=None):
    require(type(rows) is dict and set(rows) == {s["input"] for s in sites},
            "input names must match the model")
    samples = []
    count = []
    for site in sites:
        x = rows[site["input"]]
        _, k = matrix(x, site["input"], 0, 255)
        require(k == len(site["weights"]), f"wrong K for {site['name']}")
        count.append(2 if "gather" in site else 1)
        for key in ("weights", "residual"):
            if key not in site:
                continue
            ids = site["gather"] if key == "residual" else list(range(k))
            a = [[row[i] for i in ids] for row in x]
            b = site[key]
            if order is not None and key == "weights":
                require(len(order) == k and all(integer(j, 0, k-1) for j in order)
                        and sorted(order) == list(range(k)), "invalid physical order")
                a = [[row[i] for i in order] for row in a]
                b = [b[i] for i in order]
            samples.append({"inputs": a, "weights": transpose(b), "zero": site["zero"]})
    all_passes = iter(core("wide" if wide else "pair", samples))
    out = {}
    for site, n in zip(sites, count, strict=True):
        ys = next(all_passes)
        if n == 2:
            ys = [[u+v for u, v in zip(row, corr, strict=True)]
                  for row, corr in zip(ys, next(all_passes), strict=True)]
        out[site["name"]] = ys
    return out


def observed(expected, record):
    """Compare a specific captured run, including every output of every row."""
    require(type(record) is dict and set(record) == {"outputs"}, "expected an outputs object")
    values = record["outputs"]
    require(type(values) is dict and values.keys() == expected.keys(), "mismatched output names")
    count = 0
    difference = None
    total = 0
    for name, rows in expected.items():
        actual = values[name]
        require(matrix(actual, name, -(2**31), 2**31-1) == (len(rows),len(rows[0])),
                f"mismatched output shape for {name}")
        for i, (r,s) in enumerate(zip(rows,actual,strict=True)):
            for j, (x,y) in enumerate(zip(r,s,strict=True)):
                total += 1
                if x != y:
                    count += 1
                    if difference is None:
                        difference = dict(output=name,row=i,column=j,expected=x,observed=y)
    report = dict(matches=count==0,cells=total,mismatches=count)
    if difference:
        report["difference"] = difference
    return report
