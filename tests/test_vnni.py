"""Offline VNNI replay, with an optional hardware and runtime recapture."""

import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from vnni import MAX_BYTES, certificate, classify, decode_json, predict  # noqa: E402

LIVE = "--live" in sys.argv
if LIVE:
    sys.argv.remove("--live")

# Names, filenames, classification, C result and ONNX Runtime result.
CASES = {
    "Good": ("vnni", None, 37626, 37626),
    "Alt": ("vnni-alt", None, 906176, 906176),
    "Count": ("vnni-bad-count", "cross-term count", 58757, 37626),
    "Swap": ("vnni-swap", "weight packing", 37626, 37626),
    "Probe": ("vnni-probe", "weight packing", 7791, 906),
}


def cli(trace, *args, status=0):
    p = subprocess.run([sys.executable, "-S", ROOT / "scripts/vnni.py", trace, *args],
                       capture_output=True, timeout=110, cwd=ROOT)
    if p.returncode != status:
        raise AssertionError((trace, args, status, p.returncode, p.stdout, p.stderr))
    return json.loads(p.stderr if status == 2 else p.stdout)


def render(raw):
    trace = decode_json(raw)
    return certificate(trace, hashlib.sha256(raw).hexdigest(), classify(trace))


def combine(folder, modules, suffix=""):
    # Every source here was freshly rendered from validated integer data in this process.
    text = ["import DeploymentAudit.VNNI"]
    for ns, source in modules.items():
        body = source.decode().replace("import DeploymentAudit.VNNI\n", "")
        text.append(f"namespace {ns}\n{body}end {ns}\n")
    path = folder / "Combined.lean"
    path.write_text("\n".join([*text, suffix]), encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000",
                    "-DwarningAsError=true", path], cwd=ROOT, timeout=120, check=True)


class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = tempfile.TemporaryDirectory()
        cls.addClassCleanup(scratch.cleanup)
        cls.d = Path(scratch.name)
        cls.inputs = {}
        cls.proofs = {}
        cls.reports = {}
        for ns, (name, error, _, _) in CASES.items():
            path = ROOT / "examples" / (name + ".json")
            proof = cls.d / (ns + ".lean")
            cls.inputs[ns] = path
            cls.proofs[ns] = proof
            cls.reports[ns] = cli(path, "--write", proof, status=int(error is not None))

    def test_issued_and_relocated(self):
        for ns, (_, error, output, onnx) in CASES.items():
            with self.subTest(ns=ns):
                path, proof = self.inputs[ns], self.proofs[ns]
                raw = path.read_bytes()
                self.assertEqual(proof.read_bytes(), render(raw))
                self.assertIn(hashlib.sha256(raw).hexdigest().encode(), proof.read_bytes())
                relocated = self.d / "copy.json"
                relocated.write_bytes(raw)
                report = cli(relocated, "--verify", proof, status=int(error is not None))
                self.assertEqual(report, self.reports[ns])
                self.assertEqual(report["accepted"], error is None)
                self.assertEqual(report["error"], error)
                self.assertEqual((report["output"], report["onnx"], report["delta"]),
                                 (output, onnx, output - onnx))
        self.assertEqual(cli(self.inputs["Count"], status=1), self.reports["Count"])
        self.assertEqual(self.reports["Count"]["detail"], dict(field="crossK", observed=37, expected=48))

    def test_crossed_and_altered(self):
        # All 20 cross-pairs include substitutions between two distinct failures.
        for a, path in self.inputs.items():
            for b, proof in self.proofs.items():
                if a != b:
                    message = cli(path, "--verify", proof, status=2)
                    self.assertIn("certificate mismatch", message["error"])
        marker = self.d / "executed"
        for key in ("Good", "Count"):
            path, proof = self.inputs[key], self.proofs[key]
            original = proof.read_bytes()
            candidate = self.d / "Edited.lean"
            for data in (original[:-1], original + f'#eval IO.FS.writeFile "{marker}" "bad"\n'.encode()):
                candidate.write_bytes(data)
                self.assertIn("certificate mismatch", cli(path, "--verify", candidate, status=2)["error"])
                self.assertEqual(candidate.read_bytes(), data)
                self.assertFalse(marker.exists())
            self.assertIn("certificate mismatch",
                          cli(path, "--verify", self.d / "Absent.lean", status=2)["error"])
            cli(path, "--write", proof, status=2)
            self.assertEqual(proof.read_bytes(), original)

    def test_format_binding(self):
        for key in ("Good", "Alt", "Count"):
            path, proof = self.inputs[key], self.proofs[key]
            spaced = self.d / "format.json"
            spaced.write_bytes(path.read_bytes() + b"\n")
            self.assertIn("certificate mismatch", cli(spaced, "--verify", proof, status=2)["error"])
            fresh = self.d / f"Spaced{key}.lean"
            self.assertEqual(cli(spaced, "--write", fresh, status=int(key == "Count")), self.reports[key])
            self.assertNotEqual(proof.read_bytes(), fresh.read_bytes())
            self.assertEqual(proof.read_text().splitlines()[1:], fresh.read_text().splitlines()[1:])
            self.assertIn("certificate mismatch", cli(path, "--verify", fresh, status=2)["error"])

    def test_five_captures_together(self):
        combine(self.d, {ns: render(path.read_bytes()) for ns, path in self.inputs.items()},
                (ROOT / "tests/VNNI.lean.in").read_text())

    def test_malformed(self):
        raw = self.inputs["Good"].read_bytes()
        t = decode_json(raw)
        faults = [
            raw.replace(b'"version": 1', b'"version": 1, "version": 1'),
            raw.replace(b'"sumX": 6002', b'"sumX": 6002, "sumX": 6002'),
            b"{}", b"\xff", b"[" * 4000, raw + b" " * MAX_BYTES,
        ]
        for edit in (dict(version=True), dict(za=1.0), dict(zw=-129), dict(crossK=-1),
                     dict(za='1\n#eval panic! ""'), dict(unused=False), dict(order=[37]*37),
                     dict(x=t["x"][:-1]), dict(w=[]), dict(packedX=[256]*48), dict(packedW=[128]*48),
                     dict(seen=dict(t["seen"], raw=2147483648)), dict(seen=dict(t["seen"], states=[[0]]))):
            faults.append(json.dumps(dict(t, **edit)).encode())
        for i, bad in enumerate(faults):
            with self.subTest(i=i):
                path, proof = self.d / "invalid.json", self.d / "Absent.lean"
                path.write_bytes(bad)
                cli(path, "--write", proof, status=2)
                self.assertFalse(proof.exists())

    def test_all_lanes_and_fields(self):
        original = decode_json(self.inputs["Good"].read_bytes())
        edits = []
        for name in ("za", "zw", "crossK"):
            edits.append((name,))
        for name in ("x", "w", "packedX", "packedW"):
            edits.extend((name, i) for i in range(len(original[name])))
        for i in range(3):
            for j in range(2):
                edits.extend(("seen", "states", i, j, k) for k in range(4))
        edits.extend(("seen", "merged", i) for i in range(4))
        edits.extend(("seen", name) for name in ("raw", "sumX", "sumW", "output", "onnx"))
        self.assertEqual(len(edits), 206)
        representatives = {}
        for path in edits:
            t = copy.deepcopy(original)
            parent = t
            for item in path[:-1]:
                parent = parent[item]
            parent[path[-1]] ^= 1
            report = classify(t)
            self.assertFalse(report["accepted"], path)
            # Check a representative of each kind in Lean as well.
            key = path[1] if path[0] == "seen" else path[0]
            representatives.setdefault(key, t)
        for key in ("order", "truncated", "cancel"):
            t = copy.deepcopy(original)
            if key == "order":
                t["order"][1] = t["order"][0]
            if key == "truncated":
                t["seen"]["states"].pop()
            if key == "cancel":
                # Opposite dword changes preserve every final merge and every prefix sum.
                t["seen"]["states"][1][0][0] += 1
                t["seen"]["states"][1][1][0] -= 1
                self.assertEqual(classify(t)["detail"]["field"], "states[1][0][0]")
            self.assertFalse(classify(t)["accepted"])
            representatives[key] = t
        combine(self.d, {f"Edit{i}": render(json.dumps(t).encode())
                         for i, t in enumerate(representatives.values())})

    def test_width_and_masked_error(self):
        for size, za, zw, cross in ((1, 255, -128, 16), (17, 0, 99, 17), (128, 255, -128, 128)):
            width = (size + 15) // 16 * 16
            t = dict(version=1, za=za, zw=zw, x=[0]*size, w=[127]*size, order=list(reversed(range(size))),
                     packedX=[0]*size + [za]*(width-size), packedW=[127]*size + [zw]*(width-size),
                     crossK=cross)
            t["seen"] = predict(t)
            path = self.d / "edge.json"
            path.write_text(json.dumps(t))
            report = cli(path, status=int(cross != width))
            self.assertEqual(report["output"], -za * (127-zw) * size)
            self.assertEqual(report["delta"], 0)
            self.assertEqual(report["error"], None if cross == width else "cross-term count")
            if size == 128:
                # All rows have the same values, so only the permutation check can fail.
                t["order"][81] = t["order"][42]
                path.write_text(json.dumps(t))
                duplicate = cli(path, status=1)
                self.assertTrue(duplicate["replay"])
                self.assertEqual(duplicate["error"], "not a permutation")
                self.assertEqual(duplicate["detail"], dict(field="order[81]", observed=85,
                                                           first=42, missing=[46]))


if LIVE:
    class Live(unittest.TestCase):
        def test_probe_second_fault(self):
            import ctypes
            from capture_vnni import Measurement, SWAPPED_WEIGHTS, compile_kernel, measure, session

            probe = decode_json((ROOT / "examples/vnni-probe.json").read_bytes())
            args = (probe["x"], probe["w"], probe["order"], probe["za"], probe["zw"], SWAPPED_WEIGHTS)
            with tempfile.TemporaryDirectory() as d:
                kernel, cpu = compile_kernel(Path(d)), session()
                self.assertEqual(measure(kernel, cpu, *args), probe)

                def corrupt(k, x, w, order, za, zw, mode, dest, size):
                    ok = kernel(k, x, w, order, za, zw, mode, dest, size)
                    # The first instruction leaves the odd bank untouched.
                    m = ctypes.cast(dest, ctypes.POINTER(Measurement)).contents
                    self.assertEqual(m.states[0][1][3], 0)
                    m.states[0][1][3] = 42
                    return ok

                with self.assertRaisesRegex(ValueError, "physical journal"):
                    measure(corrupt, cpu, *args)

        def test_capture(self):
            with tempfile.TemporaryDirectory() as d:
                out = Path(d) / "fresh"
                cmd = [sys.executable, ROOT / "scripts/capture_vnni.py", out, "--sweep"]
                result = json.loads(subprocess.check_output(cmd, cwd=ROOT, timeout=180))
                self.assertEqual(result["sweep"], dict(cases=2048, refused=960, shifted=600,
                                                       masked=360, register_dwords=73728))
                self.assertEqual(set(result["captures"]), {name for name, *_ in CASES.values()})
                for name in result["captures"]:
                    path = out / f"{name}.json"
                    self.assertEqual(path.read_bytes(), (ROOT / "examples" / path.name).read_bytes())
                binary = Path(d) / "bounds"
                subprocess.run(["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                                "-mavx512f", "-mavx512vl", "-mavx512vnni", "-fno-tree-vectorize",
                                "-fsanitize=undefined,bounds", "-fsanitize-undefined-trap-on-error",
                                ROOT / "tests/vnni_bounds.c", "-o", binary], check=True, timeout=60)
                comparisons = int(subprocess.check_output([binary], timeout=60))
                self.assertEqual(comparisons, 65536)
                print(json.dumps(dict(result["sweep"], scalar_checks=comparisons), sort_keys=True))


if __name__ == "__main__":
    unittest.main()
