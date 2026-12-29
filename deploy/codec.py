"""Strict model format. Keep every potentially evaluated operand explicit."""

import json
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"duplicate JSON field {key!r}")
        obj[key] = value
    return obj


def decode_json(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique)


def read_json(path):
    return decode_json(Path(path).read_bytes())


def integer(x, lo, hi):
    return type(x) is int and lo <= x <= hi


def matrix(data, name, low=-128, high=127):
    require(isinstance(data, list) and data, f"{name} must have rows")
    n = None
    for i, row in enumerate(data):
        require(isinstance(row, list) and row, f"{name}[{i}] is not a nonempty array")
        if n is None:
            n = len(row)
        require(len(row) == n, f"{name} is ragged at row {i}")
        require(all(integer(x, low, high) for x in row), f"out-of-range or non-integer value in {name}[{i}]")
    return len(data), n


def validate(model):
    require(type(model) is dict and set(model) == {"version", "sites"} and
            integer(model["version"], 1, 1), "expected a version 1 model")
    sites = model["sites"]
    require(type(sites) is list and sites, "sites must be nonempty")
    outputs, widths = set(), {}
    for i, s in enumerate(sites):
        need = {"name", "input", "zero", "weights"}
        require(type(s) is dict and set(s) in (need, need | {"gather", "residual"}),
                f"invalid fields on site {i}")
        for key in ("name", "input"):
            value = s[key]
            require(isinstance(value, str) and value and value.isprintable(), f"invalid {key}")
        name, x = s["name"], s["input"]
        require(name not in outputs, f"duplicate output {name}")
        outputs.add(name)
        require(integer(s["zero"], 0, 255), f"{name}: zero must be U8")
        k, n = matrix(s["weights"], f"{name}.weights")
        require(k <= 16384 and widths.setdefault(x, k) == k, f"{name}: invalid or inconsistent K")
        if "gather" in s:
            ids = s["gather"]
            require(type(ids) is list and ids and all(integer(j, 0, k - 1) for j in ids)
                    and ids == sorted(set(ids)), f"{name}: invalid gather indices")
            require(matrix(s["residual"], f"{name}.residual") == (len(ids), n),
                    f"{name}: residual shape mismatch")
    require(outputs.isdisjoint(widths), "only independent projections are accepted")
    return sites


def read_model(path):
    return decode_model(path, path.read_bytes())


def decode_model(path, data):
    if path.suffix == ".onnx":
        from .onnx_adapter import load
        obj, ports = load(data)
    else:
        require(path.suffix == ".json", "model path must end in .json or .onnx")
        obj, ports = decode_json(data), None
    return validate(obj), ports


def encode_model(path, sites, ports=None):
    obj = {"version": 1, "sites": sites}
    validate(obj)
    if path.suffix == ".onnx":
        from .onnx_adapter import dump
        return dump(sites, ports)
    require(path.suffix == ".json", "output path must end in .json or .onnx")
    return (json.dumps(obj, ensure_ascii=False, separators=(",", ":")) + "\n").encode()


def transpose(rows):
    return [list(r) for r in zip(*rows, strict=True)]


def source(site):
    require("gather" not in site, "a source cannot contain an existing residual")
    return {"name": site["name"], "input": site["input"], "zero": site["zero"],
            "k": len(site["weights"]), "columns": transpose(site["weights"])}


def target(site):
    cols = transpose(site["weights"])
    keep = set(site.get("gather", ()))
    dy = transpose(site["residual"]) if keep else [[] for _ in cols]
    return {"name": site["name"], "input": site["input"], "zero": site["zero"],
            "mask": [j in keep for j in range(len(site["weights"]))],
            "passes": [{"primary": c, "residual": d} for c, d in zip(cols, dy, strict=True)]}


def unpack(t):
    s = {key: t[key] for key in ("name", "input", "zero")}
    s["weights"] = transpose([p["primary"] for p in t["passes"]])
    ids = [j for j, keep in enumerate(t["mask"]) if keep]
    if ids:
        s["gather"] = ids
        s["residual"] = transpose([p["residual"] for p in t["passes"]])
    return s
