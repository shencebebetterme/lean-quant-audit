# Lean Quantization Audit

Find unsafe weight pairings in U8 × S8 kernels, check zero-point corrections and verify a two-pass repair.

[中文说明](README.zh-CN.md) · [VNNI traces and proofs](#audit-a-packed-vnni-projection) · [Repair pair saturation](#reproduce-the-example) · [Hexagon paper](https://hexagonmath.org/2612.12388v1) · [BibTeX](#citation) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

> **Both VNNI accumulators matched the model after every block. The final dot product was 21,131 too high.**

The [C test harness](scripts/vnni_kernel.c) deliberately kept the logical length of 37 after padding the tail. Use the packed bytes, register snapshots and an independent ONNX Runtime CPU result to check which length a U8 × S8 kernel uses for zero-point correction.

Replay from the repository root with [Lean 4.35.0](lean-toolchain) and the Python 3.10+ standard library. The offline check needs no VNNI hardware or ONNX packages.

```sh
lake build DeploymentAudit.VNNI
python3 -S scripts/vnni.py examples/vnni.json

# Counterexample, expected exit 1
python3 -S scripts/vnni.py examples/vnni-bad-count.json
```

| [Trace checker](scripts/vnni.py) input | `crossK` | Raw dot product | C output | ONNX CPU | Exit |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Padded length](examples/vnni.json) | 48 | 25,879 | 37,626 | 37,626 | `0` |
| [Logical length](examples/vnni-bad-count.json) | 37 | 25,879 | 58,757 | 37,626 | `1` |

The second report flags **`cross-term count`**. Both `layout` and `replay` are true because the packing is correct and the recorded count reproduces the observed result.

Three 16-byte blocks include 11 padding positions. Both byte sums include them, so the cross term must also count all 48 positions. With zero points 113 and −17, the [error formula](DeploymentAudit/VNNI.lean#L99) gives `(37 − 48) × 113 × (−17) = 21,131`.

**Set `crossK` to the padded length** and recapture the run. Once the trace passes, [Lean](DeploymentAudit/VNNI.lean#L122) proves that the model computes the exact centered dot product for every same-length U8 row with the recorded weights and packing.

The CLI checks one row and one column of length 1–128 and trusts CPU capture and decoding. Input, certificate or kernel replay errors return `2`.

[Save and replay a certificate](#offline-replay) · [Project proof replays](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-quant-audit)

## When a new packing saturates

For weights with zero point 0, `lean-audit` also checks the U8 × S8 pair saturation risk described in the [ONNX Runtime quantization guide](https://onnxruntime.ai/docs/performance/model-optimizations/quantization.html#data-type-selection). It checks every pairing, gives a [concrete counterexample](examples/Counterexample.lean), writes a [certified two-pass replacement](examples/Report.lean) when needed and rechecks the stored operands. The [proof](DeploymentAudit/Plan.lean) covers all legal U8 rows and independent lane orders in both passes. Whether saturation occurs on a device depends on the backend and hardware.

**Can a quantized projection pass today's test and change under a different weight packing?**
Yes. Take the signed column `[127, 1, 127, 1]`, activation `[255, 0, 255, 0]` and activation zero point 7. Each adjacent pair in the file is safe. Put lanes 0 and 2 together and the first raw pair sum of 64,770 saturates to 32,767. The centered output changes by **−32,003**.

| Physical order | Original projection | Repaired projection | Exact integer reference |
| --- | ---: | ---: | ---: |
| `0,1,2,3` | 62,978 | 62,978 | 62,978 |
| `0,2,1,3` | 30,975 | 62,978 | 62,978 |

## Reproduce the example

Use Elan with [Lean 4.35.0](lean-toolchain) and Python 3.10 or newer. The JSON path uses the Python standard library and the bundled Lean libraries. Run from the repository root.

```bash
lake build
out=$(mktemp -d)
./lean-audit check examples/fanout.json --certificate "$out/Failure.lean" || test "$?" = 1
./lean-audit repair examples/fanout.json "$out/fixed.json" --certificate "$out/Report.lean"
./lean-audit check "$out/fixed.json"
./lean-audit verify examples/fanout.json "$out/fixed.json" --require-certificate "$out/Report.lean"
```

The original has two unsafe columns on output `y` and a safe output `q`. The canonical replacement leaves `q` alone and reports `"mass":238` and `"gather_rows":[4,0]`. Mass is the sum of absolute residual coefficients. [The sparse example](examples/sparse.json) needs only rows 2 and 3 of the activation matrix and has mass 93.

```bash
./lean-audit run examples/fanout.json examples/rows.json --order 0,2,1,3 > "$out/observed.json"
./lean-audit run examples/fanout.json examples/rows.json --wide \
  --observed "$out/observed.json" || test "$?" = 1
./lean-audit run "$out/fixed.json" examples/rows.json --order 0,2,1,3
```

Four of twelve observed cells differ from the exact reference. The first difference is `y[0,0]` in the table. Replace `observed.json` with captured INT32 outputs to check your own run. Agreement on a sample has no universal implication.

## Replay a captured ONNX deployment offline

[The repaired graph](examples/fanout.repaired.onnx) produced 12 INT32 cells
on ONNX Runtime 1.32.0 CPU. With only Lean and the Python standard library,
check the archived [source](examples/fanout.json), [target](examples/fanout.repaired.json),
[rows](examples/rows.json) and [observations](examples/cpu.json) together.

```sh
./lean-audit verify examples/fanout.json examples/fanout.repaired.json \
  --rows examples/rows.json --observed examples/cpu.json \
  --require-certificate examples/Observed.lean
```

This returns `"cells": 12` and `"mismatches": 0`. To generate a new proof,
replace the final option with `--certificate "$out/Observed.lean"`.
[Capture.agrees](DeploymentAudit/Capture.lean) checks every recorded cell
against the unsplit exact dot. It then proves the stored replacement
would give that same cell under **every** allowed packing of both passes.
The optional integration tests regenerate the ONNX pair from the archived
operands, execute it, and verify the actual protobuf files too.

## Command contract

| Command | Result |
| --- | --- |
| `check MODEL` | Check each physical primary and residual separately. Report unsafe column counts and one Lean-validated failing pair per failing site. An unsafe split branch can be masked by another branch in a particular full execution. |
| `repair SOURCE NEW` | Compute the canonical split, serialize to a fresh file, read it back, verify the exact normalized target with compiled Lean and publish without overwriting an existing file. |
| `compare SOURCE TARGET` | Check the canonical operands, site order, names, zero points, shared Gather indices, shapes and ONNX ports. Report the first difference. A different valid decomposition can fail this contract. |
| `verify SOURCE TARGET` | Run the comparison and replay a closed Lean proof on success. Add both `--rows FILE` and `--observed FILE` to include a complete captured batch. |
| `observe MODEL.onnx ROWS` | Run the validated ONNX file with ONNX Runtime CPU and emit the resulting INT32 output batches for `--observed`. This is the only `lean-audit` subcommand that executes a backend. |
| `run MODEL ROWS` | Simulate saturating pairs in file order. `--wide` uses exact centered arithmetic. `--order i,j,...` permutes primary lanes jointly for weights and activations in each site of matching K. The residual retains file order. `--observed FILE` compares every output cell. |

Exit 0 means success. Exit 1 means an unsafe check, a comparison mismatch or observed differences. Exit 2 covers invalid input, unsupported graphs, I/O errors and failed proof replay. Results are JSON on stdout. Failures to process data go to stderr.

For `check`, `repair` and `verify`, `--certificate FILE.lean` saves a new proof or checks an existing one. Use **`--require-certificate FILE.lean`** in CI to fail if it is missing. The CLI compares the entire proof against a fresh rendering and runs only the regenerated source. Never run an untrusted proof directly. SHA-256 comments bind the byte snapshots used for decoding, including both observation files when supplied. An extra newline in either JSON or changed ONNX metadata invalidates the saved certificate even if `compare` still passes. A missing required proof or mismatched proof returns 2. A verified unsafe `check` still returns 1. A noncanonical target or an observed mismatch returns 1 without certifying the candidate.

## Accepted files

A JSON source has the shape below. Arrays in files use **K rows × N outputs**. Each output name is distinct and every site reads an external input. Shared input names have the same K. All names are nonempty printable strings.

```json
{"version":1,"sites":[{"name":"y","input":"x","zero":7,"weights":[[127],[7],[-5]]}]}
```

- `zero` is a scalar integer in 0…255. Every weight is an integer in −128…127. K is 1…16,384 and N is positive. B has zero point 0.
- A split target adds `"gather":[0]` and `"residual":[[6]]` to the example and changes the first primary coefficient to 121. Indices are unique, strictly increasing and zero-based. Each residual column uses the same kept rows. The two fields are omitted together if no correction is necessary.
- `run` consumes a map from input names to nonempty U8 row batches, for example `{"x":[[255,255,0]]}`. Observations take the form `{"outputs":{"y":[[33267]]}}` with exactly the corresponding signed INT32 shapes.
- A source to `repair`, `compare` or `verify` must contain only original, unsplit projections. Both source and split models are accepted by `check` and `run`.

### Optional ONNX adapter

The integration tests use Python 3.13 with [pinned packages](requirements-onnx.txt).

```bash
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-onnx.txt
.venv/bin/python lean-audit repair examples/fanout.onnx "$out/fixed.onnx"
.venv/bin/python lean-audit observe "$out/fixed.onnx" examples/rows.json > "$out/cpu.json"
.venv/bin/python lean-audit verify examples/fanout.onnx "$out/fixed.onnx" \
  --rows examples/rows.json --observed "$out/cpu.json" --certificate "$out/Onnx.lean"
PYTHON="$PWD/.venv/bin/python" scripts/check.sh --onnx
```

Use `repair original.onnx fixed.onnx` on a supported ONNX source. The adapter accepts a fan-out of rank-two [MatMulInteger](https://onnx.ai/onnx/operators/onnx__MatMulInteger.html) nodes with U8 inputs, inline constant S8 weights and INT32 outputs. Batch extents may be fixed, symbolic or anonymous. The scalar A zero point can be omitted. B's zero point can be omitted or supplied as an all-zero scalar or all-zero length-N vector. The graph uses one default-domain opset from 13 through the installed ONNX version and IR version 7 or later supported by that package.

Each repaired site is one projection or the ordered [Add](https://onnx.ai/onnx/operators/onnx__Add.html) of a primary projection and a correction projection after [Gather](https://onnx.ai/onnx/operators/onnx__Gather.html) along K. The reader checks common activation wiring and zero point, rank-one INT32 or INT64 Gather indices and shape consistency. ONNX-to-ONNX repair preserves the number, order, type and shape of ports, IR and opset. JSON-to-ONNX uses IR 9, opset 18 and a dynamic batch per distinct input. The writer regenerates internal names and metadata.

The grammar rejects unused nodes, extra constants, external data, overridable initializers, shared intermediates, training graphs, custom domains and unsupported operators. Extract the relevant independent projections before using a larger network. The tool does not edit an arbitrary network in place.

## Why the split works

1. For each distinct pair of signed slots, require `−128 ≤ wᵢ + wⱼ ≤ 128`. With valid signed bytes this is necessary and sufficient for all inputs under every pairing. A violating pair admits a two-hot input of 255 on those slots and 0 elsewhere. [Kernel](DeploymentAudit/Kernel.lean) proves the criterion and [Evidence](DeploymentAudit/Evidence.lean) proves the exact INT32 output error for the reported pair.
2. Treat positive and negative magnitudes separately. For each sign take the second-largest magnitude `s`, counting duplicates and filling a missing value with 0. Cap that sign at `max(64, 128 − s)`. [Optimal](DeploymentAudit/Optimal.lean) and [Split](DeploymentAudit/Split.lean) show the primary is safe and any competitor keeping more at one slot must surrender at least that much elsewhere. Residual magnitudes are at most 64.
3. Keep the union of rows with a nonzero residual. [Mask](DeploymentAudit/Mask.lean) proves that every sufficient common mask for this chosen primary must contain those rows. [Certificate](DeploymentAudit/Certificate.lean) proves that the two independently packed projections plus a 32-bit add recover the original integer dot.
4. [Plan](DeploymentAudit/Plan.lean) ties each stored target column and input wire to its source. `verify_sound` proves the reported mass equals the absolute sum of **stored** residual bytes and is minimal over all aligned primaries satisfying the pair bound. Different optimal primaries may keep different rows. This objective provides no latency, memory or minimum changed-row guarantee across those alternatives.
5. [Archive.equivalent](DeploymentAudit/Archive.lean) starts from the decoded **K × N matrices**. Lean rebuilds the normalized columns and the mask, checks that its ordered positions equal the stored Gather indices, and proves the result using the explicit index vector. For example, `[0,2]` and `[2,0]` have the same membership mask. [Only the intended order passes](tests/Examples.lean). For ONNX, the proof checks ordered ports, batch extents, IR and opset. A negative `check` proof links each reported witness to the exact site, physical branch, column and zero point, and checks the per-site counts and mass.

The simulation first clamps two raw products summed together to [−32,768, 32,767], handles an odd tail and then applies `−zero × Σ weights`. [Word](DeploymentAudit/Word.lean) proves prefix and compensation bounds with the stated K guard. The theorem assumes a permutation of complete activation–weight lanes, correct Gather wiring and the modeled operations. ONNX parsing, hashing, backend dispatch, runtime fusions, machine-code execution and downstream floating-point behavior remain outside the proof.

## Validation and captured evidence

```bash
scripts/check.sh
# Optional, with a local checkout of the sibling project
python3 scripts/replay_quantization.py ../lean-quantization
```

The offline suite builds with warnings as errors, audits library dependencies, runs `leanchecker`, rebinds the three committed Lean certificates, tests every one of the 65,536 signed-byte pairs, checks small permutations and exercises K = 16,384. The optional ONNX suite runs repaired models on ONNX Runtime CPU with optimization disabled and enabled, compares them with independent INT64 references and rejects altered graphs. Compiled checks handle larger operands than kernel reduction of literal certificates. Keep replay inputs small, especially for dense matrices. A replay failure or 90-second kernel timeout returns an error. The L5 claim applies to replayed records within this grammar. File provenance, parsing, the conversion of the graph to stored operands, hash computation and execution on a real device remain trusted. The observed sample establishes agreement on those particular rows.

The optional [trace adapter](scripts/replay_quantization.py) reads three data files by digest from a [lean-quantization](https://github.com/shencebebetterme/lean-quantization) checkout with matching captures. It replays oneDNN prefill and decode lane increments of −16,696 and 21,613. The repaired increments equal the captured wide increments of −17,018 and 26,046 for all 24 primary orders. For MLAS it reconstructs the contribution of slots 2,246 and 2,247 to column 62, matching the recorded change on 2,002 rows, including 1,970 nonzero changes. Only those local observations are compared. The adapter neither runs the complete models nor requires the sibling project to build.

## Audit a packed VNNI projection

The remaining traces test full blocks and a weight swap. All five C runs are compared with a separate ONNX Runtime CPU `MatMulInteger` execution on the logical operands.

| Recording | K | Count | C result | ONNX CPU | Verdict |
| --- | ---: | ---: | ---: | ---: | --- |
| [Padded tail](examples/vnni.json) | 37 | 48 | 37,626 | 37,626 | Accept |
| [Four full blocks](examples/vnni-alt.json) | 64 | 64 | 906,176 | 906,176 | Accept |
| [Logical count](examples/vnni-bad-count.json) | 37 | 37 | 58,757 | 37,626 | Reject count |
| [Two packed weights exchanged](examples/vnni-swap.json) | 37 | 48 | 37,626 | 37,626 | Reject layout |
| [Same exchange with a probe row](examples/vnni-probe.json) | 37 | 48 | 7,791 | 906 | Reject layout |

The two faults were injected in the local C harness. In the fourth run, physical lanes 0 and 1 both read 255. Exchanging weights 127 and 100 leaves all register snapshots, the merge and the scalar unchanged. Changing just logical input byte 0 from 255 to 0 exposes a **6,885** difference. The [joint Lean test](tests/VNNI.lean.in) checks these observations, refutes universal agreement after that exchange and proves that repairing the count yields exactly the first record.

### Offline replay

After `lake build`, use the separate [trace CLI](scripts/vnni.py) with Python 3.10+ and the standard library. No VNNI CPU or ONNX package is needed for replay.

```sh
out=$(mktemp -d)
python3 -S scripts/vnni.py examples/vnni.json --write "$out/Good.lean"
python3 -S scripts/vnni.py examples/vnni.json --verify "$out/Good.lean"
python3 -S scripts/vnni.py examples/vnni-bad-count.json --write "$out/Bad.lean" || test "$?" = 1
python3 -S scripts/vnni.py examples/vnni-bad-count.json --verify "$out/Bad.lean" || test "$?" = 1
python3 -S tests/test_vnni.py Replay.test_five_captures_together
```

The CLI emits JSON and returns 0 for agreement or 1 for a proved rejection. `--write` requires a fresh path. A negative certificate records the failed predicate and, when layout and execution agree, the exact output difference and a check on the hypothetical corrected record. The original still fails. Malformed data, I/O errors, a 90-second timeout or a kernel failure return 2. `--verify` compares the entire regenerated source, including the SHA-256 of the JSON bytes. A stale proof returns 2 with `certificate mismatch`. Only the freshly rendered source runs through Lean with `--trust=0`.

### Trace and guarantee

Each version 1 JSON object contains one U8 row `x`, one S8 column `w`, scalar U8 `za`, scalar S8 `zw` and a permutation `order` of `0..K−1`. Physical lane `i` reads logical position `order[i]`. Both `packedX` and `packedW` include zero-point padding to width `P = 16 × ceil(K / 16)`. The trace CLI accepts 1–128 logical lanes and up to 64 KiB. It requires integer fields and rejects unknown or duplicate keys. The original `lean-audit` graph grammar still requires `zw = 0`.

`seen.states` stores both four-dword registers after each alternating `VPDPBUSD` step, even then odd. Each dword receives four U8 × S8 products. `seen.merged` adds the registers lane by lane. The checker verifies the final horizontal sum `raw`, both physical sums `sumX` and `sumW`, the C `output` and the independent `onnx` cell. A canonical capture requires `crossK = P`. In the report, `layout` checks the input bytes, order and count range. `replay` compares the recorded values with the physical model. For the bad count both are true but the structural count check fails.

The probe already has `replay=false` because the swapped weights give 7,791 while ONNX returns 906. That verdict alone cannot reveal a second error in a register. The capture script checks every C readback against the packed bytes and ONNX against the logical operands. The [joint Lean test](tests/VNNI.lean.in) reconstructs the entire probe from the first recording. Both checks reject a change from 0 to 42 in the inactive bank at `seen.states[0][1][3]`, even though both scalars stay fixed.

```text
output = raw − za × sumW − zw × sumX + crossK × za × zw
output − Σᵢ (xᵢ − za)(wᵢ − zw) = (crossK − P) × za × zw
```

[Registers](DeploymentAudit/VNNI/Registers.lean) proves both the total and each of the eight dwords at every prefix modulo 2³². A dword at index `j` receives exactly the four products at offsets `16 × block + 4 × j` through `16 × block + 4 × j + 3` for its bank’s block parity. The tests reject opposite changes in two banks that preserve all prefix merges. [Projection](DeploymentAudit/VNNI/Projection.lean) proves the signed error formula for joint permutations, K up to 16,384 and counts in 0…P. [VNNI.sound](DeploymentAudit/VNNI.lean) proves agreement for the captured row and every legal U8 row under this model with the stored weight bytes. A wrong count can be invisible exactly when a zero point vanishes. The structural check still rejects it. The modeled repair subtracts the bias from the measured output, retaining both byte streams and the complete journal.

### Optional CPU recapture

Tested on x86-64 Linux with AVX-512F, VL and VNNI, GCC 11.5.0, GNU objdump 2.35.2, Python 3.13.2 and [the pinned ONNX packages](requirements-onnx.txt). The [capture script](scripts/capture_vnni.py) checks for two XMM dot-product destinations and a dword merge in the disassembly. Use a fresh or empty output directory.

```sh
out=$(mktemp -d)
.venv/bin/python scripts/capture_vnni.py "$out/live" --sweep
PYTHON="$PWD/.venv/bin/python" scripts/check.sh --vnni
```

The sweep compares 2,048 C executions with ONNX Runtime CPU and checks 73,728 register dwords against the integer simulator. Of 960 wrong counts, 600 shifted the scalar and 360 were masked by a zero point. The optional suite also runs [65,536 scalar comparisons](tests/vnni_bounds.c) with GCC bounds and undefined-behavior traps enabled. The five archived captures have individual kernel replays. The sweep provides differential evidence. The bounded L5 guarantee assumes faithful capture, decoding and hashing. It does not establish correctness of the compiler, processor, runtime dispatch, arbitrary kernels or downstream floating-point operations.

## Citation

Ce Shen. [Optimal Repairs for Saturating Byte Dot Products with lean-quantization and lean-quant-audit](https://hexagonmath.org/2612.12388v1). Hexagon, 2026.

[PDF](https://hexagonmath.org/pdf/2612.12388v1) · [Download BibTeX](https://hexagonmath.org/api/bibtex/2612.12388v1)

```bibtex
@misc{hexagon:2612.12388v1,
  title={{Optimal Repairs for Saturating Byte Dot Products
          with lean-quantization and lean-quant-audit}},
  author={{Ce Shen}},
  key={hexagon:2612.12388v1},
  howpublished={Hexagon preprint hexagon:2612.12388v1},
  year={2026},
  note={Contributor credit: Ce Shen. Text origin: Primarily AI-generated.
        All parts of this contribution have been checked and understood by a human.
        Declared AI tools: OpenAI generative AI tool (AI)},
  url={https://hexagonmath.org/2612.12388v1}
}
```
