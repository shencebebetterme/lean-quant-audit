"""Check an asymmetric U8 × S8 VNNI trace and replay its closed Lean certificate."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from deploy.codec import decode_json, integer, require  # noqa: E402

CAP = 128
MAX_BYTES = 64 * 1024
I32 = (-2147483648, 2147483647)


def validate(t):
    """Reject ambiguous or unbounded data before generating any Lean source."""
    keys = {"version", "za", "zw", "x", "w", "order", "packedX", "packedW", "crossK", "seen"}
    require(type(t) is dict and set(t) == keys and integer(t["version"], 1, 1),
            "expected a version 1 VNNI trace")
    require(integer(t["za"], 0, 255) and integer(t["zw"], -128, 127), "invalid zero point")
    require(type(t["w"]) is list and 1 <= len(t["w"]) <= CAP, f"K must be in 1..{CAP}")
    k = len(t["w"])
    width = (k + 15) // 16 * 16

    def vector(xs, name, size, lo, hi):
        require(type(xs) is list and len(xs) == size and all(integer(x, lo, hi) for x in xs),
                f"expected {size} integers in {lo}..{hi} for {name}")

    vector(t["x"], "x", k, 0, 255)
    vector(t["w"], "w", k, -128, 127)
    vector(t["order"], "order", k, 0, k - 1)
    vector(t["packedX"], "packedX", width, 0, 255)
    vector(t["packedW"], "packedW", width, -128, 127)
    require(integer(t["crossK"], 0, CAP), "invalid crossK")
    seen = t["seen"]
    scalars = ("raw", "sumX", "sumW", "output", "onnx")
    require(type(seen) is dict and set(seen) == {"states", "merged", *scalars},
            "invalid observation fields")
    for name in scalars:
        require(integer(seen[name], *I32), f"invalid INT32 {name}")
    vector(seen["merged"], "merged", 4, *I32)
    states = seen["states"]
    require(type(states) is list and len(states) <= CAP // 16, "invalid register journal")
    for i, state in enumerate(states):
        require(type(state) is list and len(state) == 2, f"expected two banks at step {i}")
        for j, bank in enumerate(state):
            vector(bank, f"states[{i}][{j}]", 4, *I32)


def predict(t):
    """Independent integer diagnostic. All intermediate magnitudes fit at CAP."""
    x, w = t["packedX"], t["packedW"]
    banks = [[0] * 4 for _ in range(2)]
    states = []
    for i, (u, v) in enumerate(zip(x, w, strict=True)):
        banks[(i // 16) % 2][(i // 4) % 4] += u * v
        if i % 16 == 15:
            states.append([bank.copy() for bank in banks])
    merged = [a + b for a, b in zip(*banks, strict=True)]
    raw = sum(merged)
    a, b = t["za"], t["zw"]
    pre = raw - a * sum(w) - b * sum(x)
    return dict(states=states, merged=merged, raw=raw, sumX=sum(x), sumW=sum(w),
                output=pre + t["crossK"] * a * b, onnx=pre + len(x) * a * b)


def first_difference(field, actual, expected):
    if type(actual) is list:
        if len(actual) != len(expected):
            return dict(field=field + ".length", observed=len(actual), expected=len(expected))
        for i, (x, y) in enumerate(zip(actual, expected, strict=True)):
            if x != y:
                return first_difference(f"{field}[{i}]", x, y)
    return dict(field=field, observed=actual, expected=expected)


def classify(t):
    validate(t)
    k, width = len(t["w"]), len(t["packedX"])
    seen = t["seen"]
    checks = [
        ("packedX", t["packedX"], [t["x"][i] for i in t["order"]] + [t["za"]] * (width-k),
         "activation packing"),
        ("packedW", t["packedW"], [t["w"][i] for i in t["order"]] + [t["zw"]] * (width-k),
         "weight packing"),
    ]
    order = t["order"]
    missing = set(range(k)).difference(order)
    layout = not missing and t["crossK"] <= width and all(x == y for _, x, y, _ in checks)
    model = predict(t)
    for field, expected in model.items():
        checks.append((field, seen[field], expected, "observation mismatch"))
    checks.append(("crossK", t["crossK"], width, "cross-term count"))
    error = detail = None
    if missing:
        # Report the original repeated slot, not an index in a sorted copy.
        i = next(i for i, j in enumerate(order) if j in order[:i])
        error = "not a permutation"
        detail = dict(field=f"order[{i}]", observed=order[i], first=order.index(order[i]),
                      missing=sorted(missing))
    else:
        for name, actual, expected, reason in checks:
            if actual != expected:
                error = reason
                detail = first_difference(name, actual, expected)
                break
    return dict(accepted=error is None, error=error, detail=detail, layout=layout,
                replay=seen == model, k=k, padded=width, blocks=width // 16,
                crossK=t["crossK"], raw=seen["raw"], output=seen["output"],
                onnx=seen["onnx"], delta=seen["output"] - seen["onnx"])


def certificate(t, digest, result):
    """Only validated integers, booleans and the byte digest enter the template."""
    def vector(xs):
        return "[" + ",".join(map(str, xs)) + "]"

    def quad(xs):
        return "⟨" + ",".join(map(str, xs)) + "⟩"

    seen = t["seen"]
    states = ",".join(f"⟨{quad(even)},{quad(odd)}⟩" for even, odd in seen["states"])
    lines = [
        f"-- VNNI trace SHA-256 {digest}",
        "import DeploymentAudit.VNNI",
        "namespace VNNIReplay",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 8000000",
        "def sample : DeploymentAudit.VNNI.Trace := {",
        f'  za := {t["za"]}, zw := {t["zw"]}',
        *(f"  {name} := {vector(t[name])}" for name in ("x", "w", "order", "packedX", "packedW")),
        f'  crossK := {t["crossK"]}',
        f'  seen := ⟨[{states}],{quad(seen["merged"])},{seen["raw"]},{seen["sumX"]},'
        f'{seen["sumW"]},{seen["output"]},{seen["onnx"]}⟩',
        "}",
    ]
    if result["accepted"]:
        lines += [
            "theorem checked : sample.check = true := by decide +kernel",
            "theorem result : DeploymentAudit.VNNI.Agreement sample :=",
            "  DeploymentAudit.VNNI.sound checked",
        ]
    else:
        lines += [
            "theorem rejected : sample.check = false := by decide +kernel",
            f'theorem layout : sample.layout = {str(result["layout"]).lower()} := by decide +kernel',
            f'theorem replay : sample.replay = {str(result["replay"]).lower()} := by decide +kernel',
        ]
        if result["layout"] and result["replay"]:
            lines += [
                "theorem measured : sample.recorded = true := by",
                "  exact (Bool.and_eq_true ..).mpr ⟨layout, replay⟩",
                f'theorem difference : sample.seen.output - sample.seen.onnx = {result["delta"]} :=',
                "  (DeploymentAudit.VNNI.Trace.discrepancy measured).trans (by decide +kernel)",
                "theorem corrected : sample.repair.check = true :=",
                "  DeploymentAudit.VNNI.Trace.repair_checked measured",
            ]
    return ("\n".join(lines + ["end VNNIReplay", ""])).encode()


def audit(path, write=None, verify=None):
    with path.open("rb") as f:
        data = f.read(MAX_BYTES + 1)
    require(len(data) <= MAX_BYTES, "trace exceeds 64 KiB")
    trace = decode_json(data)
    result = classify(trace)
    source = certificate(trace, hashlib.sha256(data).hexdigest(), result)
    if verify is not None:
        require(verify.is_file(), "certificate mismatch: missing proof")
        with verify.open("rb") as f:
            require(f.read(len(source) + 1) == source, "certificate mismatch")
    # Compile only a private, freshly regenerated module, even after a byte match.
    with tempfile.TemporaryDirectory(prefix="vnni-") as d:
        fresh = Path(d) / "VNNIReplay.lean"
        fresh.write_bytes(source)
        run = subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000",
                              "-DwarningAsError=true", fresh], cwd=ROOT,
                             capture_output=True, timeout=90)
        require(run.returncode == 0, "kernel replay failed\n" +
                (run.stdout + run.stderr)[:2000].decode(errors="replace"))
    if write is not None:
        with write.open("xb") as f:
            f.write(source)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("trace", type=Path)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, metavar="NEW.lean")
    mode.add_argument("--verify", type=Path, metavar="PROOF.lean")
    args = cli.parse_args()
    try:
        result = audit(args.trace, args.write, args.verify)
    except (OSError, ValueError, RecursionError, subprocess.TimeoutExpired) as exc:
        print(json.dumps({"error": str(exc)}), file=sys.stderr)
        return 2
    print(json.dumps(result, sort_keys=True))
    return 0 if result["accepted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
