"""Replay frozen oneDNN lane increments and an MLAS column's observed changes.

This script reads only data files from a local lean-quantization checkout.
It never imports other project code or launches neural network runtimes.
"""

import argparse
import hashlib
from itertools import permutations
import json
import lzma
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from deploy.codec import read_model, require, transpose
from deploy.engine import comparison, evaluate, propose
from deploy.proofs import certificate, replay

FILES = {
    "onednn/evidence/qwen.json": "0d69ef7d0ede6f94084327af62c317a1d33e9b031eda2b97735bbaee99dc83a4",
    "mlas/guard/input.xz": "24243df0a41bdd7d448f5d20ca4e3c97c629c5a61b4cbae47f46c02dc8c770f4",
    "mlas/guard/delta.xz": "3f6c029bd6f3ceb49c070d1e76f8f7d80e70fdfbd963247cfb0eb5a5943e0a00",
}


def read(root, key):
    data = (root/"examples"/key).read_bytes()
    require(hashlib.sha256(data).hexdigest() == FILES[key], f"unexpected evidence at {key}")
    return data


def certify(source):
    targets, _ = propose(source)
    verdict, claim = comparison(source, targets)
    require(verdict["ok"], "normalized operand check failed")
    replay(certificate(claim, {}, (source, None), (targets, None)), None)
    return targets, verdict


def onednn(root):
    phases = json.loads(read(root,"onednn/evidence/qwen.json"))["phases"]
    labels = ["prefill","decode"]
    inputs, columns, expected_pair, expected_wide = [], [], [], []
    for phase in labels:
        lanes = phases[phase]["first_clipped"]["live_lanes"]
        a, b = lanes["avx2"], lanes["native"]
        for key in ("a_u8","b_s8","row","column","k"):
            require(a[key] == b[key], f"mismatched captures for {phase}")
        inputs.append(a["a_u8"])
        columns.append(a["b_s8"])
        expected_pair.append(a["after"]-a["before"])
        expected_wide.append(b["after"]-b["before"])

    # These increments precede zero-point compensation. The two observations
    # are independent. Only the diagonal entries are physical observations.
    site = {"name":"pair","input":"x","zero":0,"weights":transpose(columns)}
    fixture = read_model(ROOT/"examples/sparse.json")[0][0]
    require(site["weights"] == fixture["weights"], "sparse example no longer matches observations")
    repaired, report = certify([site])
    rows = {"x":inputs}
    pair = evaluate([site],rows)["pair"]
    wide = evaluate([site],rows,wide=True)["pair"]
    for i in range(2):
        require(pair[i][i] == expected_pair[i] and wide[i][i] == expected_wide[i],
                f"recorded lane increment differs for {labels[i]}")
    for order in permutations(range(4)):
        require(evaluate(repaired,rows,order=order)["pair"] == wide, "repair changes under packing")
    require(report["mass"] == 93 and repaired[0]["gather"] == [2,3], "repair policy changed")
    return dict(phases=labels, observed_avx2=expected_pair, observed_native=expected_wide,
                repaired=[wide[i][i] for i in range(2)], primary_orders=24, mass=report["mass"])


def mlas(root):
    # The third XOR delta in GuardTrace is against the original i32 matrix.
    data = lzma.decompress(read(root,"mlas/guard/input.xz"))
    delta = lzma.decompress(read(root,"mlas/guard/delta.xz"))
    rows, k, n = 2002, 4864, 896
    size = 4*rows*n
    require(len(data) == rows*(k+1)+size and len(delta) == 3*size, "unexpected guard shapes")
    activations = {"x":[list(data[i*k+2246:i*k+2248]) for i in range(rows)]}
    # The same compensation cancels when taking a difference. Reconstruct
    # only the changed two-lane contribution of output 62 in each row.
    source = [{"name":"y","input":"x","zero":0,"weights":[[-7],[-127]]}]
    target, report = certify(source)
    pair = evaluate(source,activations)["y"]
    wide = evaluate(source,activations,wide=True)["y"]
    repaired = evaluate(target,activations)["y"]
    require(repaired == wide and report["mass"] == 6, "MLAS correction mismatch")
    changed = 0
    for i in range(rows):
        offset = 4*(i*n+62)
        before = struct.unpack_from("<i",data,len(data)-size+offset)[0]
        xor = struct.unpack_from("<i",delta,2*size+offset)[0]
        after = before ^ xor
        require(repaired[i][0]-pair[i][0] == after-before, f"row {i} changed by a different amount")
        changed += after != before
    require(changed == 1970, "unexpected changed row count")
    return dict(rows=rows,column=62,lanes=[2246,2247],nonzero_deltas=changed,mass=report["mass"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    root = parser.parse_args().checkout
    try:
        print(json.dumps(dict(onednn=onednn(root),mlas=mlas(root))))
    except (ValueError, OSError) as e:
        parser.error(str(e))
