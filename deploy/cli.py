"""Command-line input/output and return codes."""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from .codec import decode_json, decode_model, encode_model, matrix, read_json, require
from .engine import comparison, evaluate, inspect, observed, propose
from .proofs import certificate, check_certificate, replay


def parser():
    app = argparse.ArgumentParser(description="Audit schedule-independent U8 × S8 projections.")
    commands = app.add_subparsers(dest="action", required=True)
    for name, help_text in [
        ("check", "check every physical column under arbitrary pairing"),
        ("repair", "write and re-read a new two-pass model"),
        ("compare", "compare a candidate to the canonical repair"),
        ("verify", "regenerate and replay a Lean proof for a candidate"),
        ("run", "evaluate normalized operands on the supplied activation rows"),
        ("observe", "execute a supported ONNX graph with ONNX Runtime CPU"),
    ]:
        sub = commands.add_parser(name, help=help_text)
        sub.add_argument("model", type=Path, help="projection model (.json or .onnx)")
        if name in ("compare", "verify", "repair"):
            sub.add_argument("candidate", type=Path)
        if name in ("check", "verify", "repair"):
            group = sub.add_mutually_exclusive_group()
            group.add_argument("--certificate", type=Path,
                               help="save a kernel-checked .lean proof or match an existing one")
            group.add_argument("--require-certificate", type=Path,
                               help="match and replay an existing proof, fail if missing")
        if name == "verify":
            sub.add_argument("--rows", type=Path, help="include the U8 input batches in the proof")
            sub.add_argument("--observed", type=Path, help="include captured INT32 batches with --rows")
        if name in ("run","observe"):
            sub.add_argument("inputs", type=Path, help="JSON object mapping inputs to U8 row batches")
        if name == "run":
            sub.add_argument("--observed", type=Path, help="compare with stored INT32 outputs")
            sub.add_argument("--wide", action="store_true", help="use the exact centered dot")
            sub.add_argument("--order", help="primary physical order, e.g. 0,2,1,3")
    return app


def audited(path):
    # Parse and hash exactly the same snapshot.
    data = path.read_bytes()
    model, ports = decode_model(path, data)
    return model, hashlib.sha256(data).hexdigest(), ports


def ports_match(src, old, new):
    if new and not old:
        from .onnx_adapter import defaults
        old = defaults(src)
    return old == new


def prove(args, proof):
    replay(proof, args.require_certificate or args.certificate,
           required=args.require_certificate is not None)


def repair(args, src, digest, ports):
    out = args.candidate
    require(not out.exists(), f"output already exists: {out}")
    plan = propose(src)
    require(not ports or out.suffix == ".onnx", "use an ONNX output for an ONNX source")
    data = encode_model(out, plan[0], ports)
    with tempfile.TemporaryDirectory(dir=out.parent, prefix=".audit-") as tmp:
        staged = Path(tmp) / ("target" + out.suffix)
        staged.write_bytes(data)
        actual, dest_digest, stored_ports = audited(staged)
        require(ports_match(src, ports, stored_ports), "ONNX ports changed")
        result, claim = comparison(src, actual, plan)
        require(result["ok"], "serialized model differs from Lean repair")
        if args.certificate or args.require_certificate:
            prove(args, certificate(claim, {"source": digest, "target": dest_digest},
                                    (src, ports), (actual, stored_ports)))
            result["replayed"] = True
        # Link into place atomically without overwriting an existing model.
        os.link(staged, out)
    return result, 0


def input_rows(rows, ports):
    if ports:
        require(type(rows) is dict and set(rows) == {n for n,_,_ in ports["inputs"]},
                "input names must match the model")
        seen = {}
        for name, extent, k in ports["inputs"]:
            n, width = matrix(rows[name],name,0,255)
            require(width == k, f"invalid K for {name}")
            if isinstance(extent, int):
                require(n == extent, "invalid fixed batch size")
            elif extent:
                require(n == seen.setdefault(extent, n), "inconsistent dynamic batch")
    return rows


def sample(args, src, ports, digests):
    # Parse, check and hash the same two observation snapshots.
    data, result = args.rows.read_bytes(), args.observed.read_bytes()
    rows = input_rows(decode_json(data), ports)
    outputs = decode_json(result)
    evidence = observed(evaluate(src, rows, wide=True), outputs)
    digests["rows"] = hashlib.sha256(data).hexdigest()
    digests["observed"] = hashlib.sha256(result).hexdigest()
    return evidence, (rows, outputs["outputs"])


def dispatch(args):
    if args.action == "verify":
        require(bool(args.rows) == bool(args.observed), "supply --rows and --observed together")
    if args.action == "observe":
        require(args.model.suffix == ".onnx", "observe expects an ONNX model")
        from .onnx_adapter import observe_cpu
        data = args.model.read_bytes()
        _, ports = decode_model(args.model, data)
        rows = input_rows(read_json(args.inputs), ports)
        return {"outputs": observe_cpu(data,ports,rows)}, 0
    src, digest, ports = audited(args.model)
    if args.action == "run":
        order = None if args.order is None else [int(v) for v in args.order.split(",")]
        rows = input_rows(read_json(args.inputs), ports)
        outputs = evaluate(src, rows, args.wide, order)
        if args.observed:
            report = observed(outputs, read_json(args.observed))
            return report, 0 if report["matches"] else 1
        return {"outputs": outputs}, 0
    if args.action == "check":
        result = inspect(src)
        if args.certificate or args.require_certificate:
            prove(args, check_certificate(src, result, {"model": digest}, ports))
            result["replayed"] = True
        return result, 0 if result["safe"] else 1
    if args.action == "repair":
        return repair(args, src, digest, ports)
    tgt, dest_digest, new_ports = audited(args.candidate)
    if not ports_match(src, ports, new_ports):
        return {"ok": False, "difference": {"field": "onnx_ports"}}, 1
    result, claim = comparison(src, tgt)
    if result["ok"] and args.action == "verify":
        digests = {"source": digest, "target": dest_digest}
        capture = None
        if args.rows:
            evidence, capture = sample(args, src, new_ports, digests)
            result["observation"] = evidence
            if not evidence["matches"]:
                result["ok"] = False
                return result, 1
        prove(args, certificate(claim, digests, (src, ports), (tgt, new_ports), capture))
        result["replayed"] = True
    return result, 0 if result["ok"] else 1


def main():
    args = parser().parse_args()
    try:
        result, status = dispatch(args)
    except (ValueError, OSError, ImportError, subprocess.SubprocessError, RecursionError) as error:
        print(json.dumps({"error": str(error)}), file=sys.stderr)
        return 2
    print(json.dumps(result, ensure_ascii=False))
    return status
