"""Compile the local VNNI kernel and compare it with MatMulInteger on ONNX Runtime CPU."""

import argparse
import ctypes as c
import json
from pathlib import Path
import random
import re
import subprocess
import tempfile

import numpy as np
import onnx
from onnx import TensorProto as T, helper as h
import onnxruntime as ort

from vnni import CAP, ROOT, classify, predict, require

NORMAL, LOGICAL_COUNT, SWAPPED_WEIGHTS = range(3)
Quad = c.c_int32 * 4


class Measurement(c.Structure):
    _fields_ = [
        ("packed_x", c.c_uint8 * CAP),
        ("packed_w", c.c_int8 * CAP),
        ("states", (Quad * 2) * (CAP // 16)),
        ("merged", Quad),
        ("raw", c.c_int32),
        ("sum_x", c.c_int32),
        ("sum_w", c.c_int32),
        ("cross_k", c.c_int32),
        ("output", c.c_int32),
    ]


def compile_kernel(work):
    flags = Path("/proc/cpuinfo").read_text().split("flags", 1)[-1].splitlines()[0].split()
    require({"avx512f", "avx512vl", "avx512_vnni"}.issubset(flags),
            "capture requires an x86-64 Linux CPU with AVX-512F, VL and VNNI")
    library = work / "vnni.so"
    subprocess.run(["gcc", "-std=c11", "-O2", "-fPIC", "-shared", "-Wall", "-Wextra", "-Werror",
                    "-mavx512f", "-mavx512vl", "-mavx512vnni", "-fno-tree-vectorize",
                    ROOT / "scripts/vnni_kernel.c", "-o", library], check=True)
    asm = subprocess.check_output(["objdump", "-d", library], text=True)
    destinations = set(re.findall(r"\bvpdpbusd\s+[^\n]+,(%xmm\d+)", asm))
    require(len(destinations) >= 2 and re.search(r"\bvpaddd\s+%xmm", asm),
            "missing dual XMM dot products or dword merge in the compiled object")
    capture = c.CDLL(str(library)).capture
    capture.argtypes = [c.c_int, c.POINTER(c.c_uint8), c.POINTER(c.c_int8), c.POINTER(c.c_uint8),
                        c.c_uint8, c.c_int8, c.c_int, c.POINTER(Measurement), c.c_size_t]
    capture.restype = c.c_int
    return capture


def session():
    inputs = [h.make_tensor_value_info(name, dtype, shape) for name, dtype, shape in
              [("x", T.UINT8, [1, "K"]), ("w", T.INT8, ["K", 1]),
               ("za", T.UINT8, []), ("zw", T.INT8, [])]]
    node = h.make_node("MatMulInteger", ["x", "w", "za", "zw"], ["y"])
    outputs = [h.make_tensor_value_info("y", T.INT32, [1, 1])]
    graph = h.make_graph([node], "asymmetric", inputs, outputs)
    model = h.make_model(graph, ir_version=9, opset_imports=[h.make_opsetid("", 18)])
    onnx.checker.check_model(model)
    options = ort.SessionOptions()
    options.intra_op_num_threads = options.inter_op_num_threads = 1
    return ort.InferenceSession(model.SerializeToString(), options, providers=["CPUExecutionProvider"])


def measure(kernel, cpu, x, w, order, za, zw, mode):
    k = len(w)
    require(1 <= k <= CAP and k == len(x) and sorted(order) == list(range(k)), "bad test input")
    feed = dict(x=np.asarray([x], np.uint8), w=np.asarray(w, np.int8).reshape(k, 1),
                za=np.asarray(za, np.uint8), zw=np.asarray(zw, np.int8))
    onnx_cell = int(cpu.run(None, feed)[0][0, 0])
    exact = sum((u - za) * (v - zw) for u, v in zip(x, w, strict=True))
    require(onnx_cell == exact, f"ONNX Runtime CPU mismatch at K={k}: {onnx_cell} vs {exact}")

    m = Measurement()
    u8 = c.c_uint8 * k
    require(kernel(k, u8(*x), (c.c_int8 * k)(*w), u8(*order), za, zw, mode, c.byref(m), c.sizeof(m)),
            "capture failed")
    width = (k + 15) // 16 * 16
    states = [[list(bank) for bank in state] for state in m.states[:width // 16]]
    seen = dict(states=states, merged=list(m.merged), raw=m.raw, sumX=m.sum_x, sumW=m.sum_w,
                output=m.output, onnx=onnx_cell)
    t = dict(version=1, za=za, zw=zw, x=x, w=w, order=order,
             packedX=m.packed_x[:width], packedW=m.packed_w[:width], crossK=m.cross_k, seen=seen)
    outcome = classify(t)
    # The probe deliberately swaps weights in C. Check every C readback against
    # the physical bytes and keep ONNX tied to the original logical column.
    require(seen == dict(predict(t), onnx=exact), "physical journal or logical ONNX mismatch")
    expected_error, drift = None, 0
    if mode == LOGICAL_COUNT and k != width:
        expected_error, drift = "cross-term count", (k - width) * za * zw
    if mode == SWAPPED_WEIGHTS:
        i, j = order[:2]
        expected_error, drift = "weight packing", (x[i] - x[j]) * (w[j] - w[i])
    require(outcome["error"] == expected_error and m.output == exact + drift,
            f"unexpected kernel result: {outcome}")
    return t


def examples(run):
    k = 37
    order = [11 * i % k for i in range(k)]
    x = [(91*i + 19*i*i + 7) % 256 for i in range(k)]
    w = [(37*i + i*i + 13) % 256 - 128 for i in range(k)]
    x[0] = x[11] = 255
    w[0], w[11] = 127, 100
    primary = run(x, w, order, 113, -17, NORMAL)
    bad = run(x, w, order, 113, -17, LOGICAL_COUNT)
    swap = run(x, w, order, 113, -17, SWAPPED_WEIGHTS)
    require(swap["seen"] == primary["seen"], "the packing edit should hide in the captured row")
    probe = run([0] + x[1:], w, order, 113, -17, SWAPPED_WEIGHTS)
    alt = run([(251*i + 1) % 256 for i in range(64)], [(59*i) % 256 - 128 for i in range(64)],
              [7*i % 64 for i in range(64)], 255, 127, NORMAL)
    return {"vnni": primary, "vnni-alt": alt, "vnni-bad-count": bad,
            "vnni-swap": swap, "vnni-probe": probe}


def sweep(run):
    rng = random.Random(731)
    cases = refused = shifted = snapshots = 0
    zeros = [(0, 0), (0, -128), (255, 0), (255, -128), (1, 1), (37, -71), (113, -17), (127, 127)]
    for k in range(1, CAP + 1):
        for n, (a, b) in enumerate(zeros):
            order = list(range(k))
            rng.shuffle(order)
            if n < 2:
                x, w = [255] * k, [127 if n == 0 else -128] * k
            else:
                x = [rng.randrange(256) for _ in range(k)]
                w = [rng.randrange(-128, 128) for _ in range(k)]
            for mode in (NORMAL, LOGICAL_COUNT):
                t = run(x, w, order, a, b, mode)
                cases += 1
                refused += t["crossK"] != len(t["packedX"])
                shifted += t["seen"]["output"] != t["seen"]["onnx"]
                snapshots += len(t["seen"]["states"])
    return dict(cases=cases, refused=refused, shifted=shifted,
                masked=refused-shifted, register_dwords=snapshots*8)


def encode(trace):
    # Keep vectors on single lines for review without a binary attachment.
    records = [f'  "{k}": {json.dumps(v)}' for k, v in trace.items() if k != "seen"]
    observations = [f'    "{k}": {json.dumps(v)}' for k, v in trace["seen"].items()]
    records.append('  "seen": {\n' + ",\n".join(observations) + "\n  }")
    return "{\n" + ",\n".join(records) + "\n}\n"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path)
    cli.add_argument("--sweep", action="store_true", help="also test all widths 1..128")
    args = cli.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    require(not args.out.is_symlink() and not any(args.out.iterdir()), "expected an empty capture directory")
    with tempfile.TemporaryDirectory(prefix="vnni-capture-") as work:
        kernel = compile_kernel(Path(work))
        cpu = session()

        def run(*values):
            return measure(kernel, cpu, *values)

        traces = examples(run)
        summary = dict(gcc=subprocess.check_output(["gcc", "-dumpfullversion"], text=True).strip(),
                       onnx=onnx.__version__, runtime=ort.__version__, numpy=np.__version__,
                       captures={name: classify(t) for name, t in traces.items()})
        if args.sweep:
            summary["sweep"] = sweep(run)
        for name, trace in traces.items():
            with (args.out / (name + ".json")).open("x", encoding="utf-8") as f:
                f.write(encode(trace))
        print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
