"""Differential tests with no third-party Python dependencies."""

from itertools import combinations, permutations, product
import json
import random
import subprocess
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from deploy.codec import read_json
from deploy.engine import comparison, core, evaluate, inspect, propose


def run(*args, status=0):
    p = subprocess.run([sys.executable, ROOT/"lean-audit", *args], cwd=ROOT,
                       text=True, capture_output=True)
    if p.returncode != status:
        raise AssertionError((args, status, p.returncode, p.stdout[:600], p.stderr[:600]))
    return json.loads(p.stdout if status != 2 else p.stderr)


def clean(col):
    return all(-128 <= a+b <= 128 for a,b in combinations(col, 2))


def wide(row, col, z):
    return sum((a-z)*b for a,b in zip(row, col, strict=True))


def possible(xs, ws, z):
    # Exhaust all possible pairings including any unpaired lane.
    result = set()
    for order in permutations(range(len(ws))):
        products = [xs[i]*ws[i] for i in order]
        result.add(sum(min(32767, max(-32768, sum(products[j:j+2])))
                       for j in range(0, len(ws), 2)) - z*sum(ws))
    return result


class Mathematics(unittest.TestCase):
    def test_all_pairs(self):
        # For two weights the full-scale positive or negative excess is
        # an independent lower bound, and the repair must achieve it.
        cols = list(product(range(-128,128), repeat=2))
        source = {"name": "all", "input": "x", "zero": 255, "k": 2, "columns": cols}
        plan = core("propose", [source])
        target = plan["targets"][0]
        self.assertEqual(target["mask"], [True, True])
        expected = 0
        for ws, p in zip(cols, target["passes"], strict=True):
            base, delta = p["primary"], p["residual"]
            cost = max(0, abs(sum(ws))-128)
            expected += cost
            self.assertEqual(sum(map(abs,delta)), cost)
            self.assertTrue(clean(base) and clean(delta))
            self.assertEqual(tuple(map(sum, zip(base,delta))), ws)
        self.assertEqual(plan["costs"], [expected])

    def test_minimum_by_search(self):
        # All 65,536 potential primaries (including sign reversals).
        legal = [(a,b) for a,b in product(range(-128,128), repeat=2) if abs(a+b) <= 128]
        cols = [[127,127], [-128,-128], [-3,-126], [127,2], [-127,126], [-128,0]]
        s = {"name": "x", "input": "in", "zero": 0, "k": 2, "columns": cols}
        target = core("propose", [s])["targets"][0]
        for (x,y), p in zip(cols, target["passes"], strict=True):
            best = min(abs(x-a)+abs(y-b) for a,b in legal)
            self.assertEqual(sum(map(abs, p["residual"])), best)

    def test_arbitrary_schedules(self):
        rng = random.Random(2538)
        ss, rows = [], {}
        values = [-128,-127,-65,-64,-1,0,1,64,65,127]
        for i in range(72):
            k, n = 1+i%6, 1+(i//6)%5
            xs = [[rng.randrange(256) for _ in range(k)], [255]*k]
            rows[f"x{i}"] = xs
            w = [[rng.choice(values) for _ in range(n)] for _ in range(k)]
            ss.append(dict(name=str(i), input=f"x{i}", weights=w, zero=rng.randrange(256)))
        targets, cost = propose(ss)
        self.assertTrue(comparison(ss, targets)[0]["ok"])
        self.assertEqual(evaluate(ss, rows, wide=True), evaluate(targets, rows))
        self.assertEqual(inspect(ss)["mass"], cost)
        self.assertEqual(inspect(targets)["mass"], 0)
        observed = 0
        for src, target in zip(ss, targets):
            keep = target.get("gather", [])
            self.assertEqual(keep, [i for i,(w,b) in enumerate(
                zip(src["weights"],target["weights"])) if w!=b])
            z = src["zero"]
            for j, ws in enumerate(zip(*src["weights"])):
                main = [row[j] for row in target["weights"]]
                delta = [row[j] for row in target.get("residual", [])]
                self.assertTrue(clean(main) and clean(delta))
                self.assertEqual(list(ws)==main, clean(ws))
                observed += sum(map(abs,delta))
                for x in rows[src["input"]]:
                    primary = possible(x, main, z)
                    correction = possible([x[i] for i in keep], delta, z)
                    self.assertEqual({a+b for a in primary for b in correction}, {wide(x,ws,z)})
        self.assertEqual(observed,cost)

    def test_length_guard_and_words(self):
        k = 16384
        site = {"name": "limit", "input": "x", "zero": 255, "weights": [[-128,127]] * k}
        rows = {"x":[[0]*k,[255]*k]}
        targets, cost = propose([site])
        self.assertEqual(cost, 127*k)
        self.assertEqual(evaluate(targets, rows)["limit"], [[255*128*k,-255*127*k],[0,0]])
        self.assertTrue(comparison([site],targets)[0]["ok"])
        site["weights"].append([0,0])
        with self.assertRaises(ValueError):
            propose([site])


class Files(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.src = ROOT/"examples/fanout.json"
        self.target = self.d/"output.json"
        self.proof = self.d/"Report.lean"

    def write(self, obj):
        p = self.d/"input.json"
        p.write_text(json.dumps(obj))
        return p

    def test_committed_evidence(self):
        d = ROOT/"examples"
        self.assertTrue(run("check",self.src,"--require-certificate",
                            d/"Counterexample.lean",status=1)["replayed"])
        self.assertTrue(run("verify",self.src,d/"fanout.repaired.json",
                            "--require-certificate",d/"Report.lean")["replayed"])
        replay = run("verify", self.src, d/"fanout.repaired.json", "--rows", d/"rows.json",
                     "--observed", d/"cpu.json", "--require-certificate", d/"Observed.lean")
        self.assertEqual(replay["observation"], dict(matches=True, cells=12, mismatches=0))
        run("repair",self.src,self.target)
        self.assertEqual(self.target.read_bytes(),(d/"fanout.repaired.json").read_bytes())

    def test_strict_replay(self):
        args = ["verify", self.src, ROOT/"examples/fanout.repaired.json"]
        missing = run(*args, "--require-certificate", self.proof, status=2)
        self.assertIn("missing", missing["error"])
        self.assertFalse(self.proof.exists())
        run(*args, "--certificate", self.proof)
        self.assertTrue(run(*args, "--require-certificate", self.proof)["replayed"])
        for index in (1, 2):
            edited = self.d/"alternate.json"
            edited.write_bytes(args[index].read_bytes() + b"\n")
            images = args.copy()
            images[index] = edited
            self.assertTrue(run("compare", *images[1:])["ok"])
            mismatch = run(*images, "--require-certificate", self.proof, status=2)
            self.assertIn("stored certificate does not match regenerated bytes", mismatch["error"])

        # An unrelated but equally valid deployment and a proof with copied
        # digest lines must both be rejected. No user code may run.
        alt = self.write({**read_json(self.src), "sites": read_json(self.src)["sites"][1:]})
        cert = self.d/"Other.lean"
        run("repair", alt, self.target, "--certificate", cert)
        run("verify", alt, self.target, "--require-certificate", cert)
        run(*args, "--require-certificate", cert, status=2)
        lines = self.proof.read_bytes().splitlines(keepends=True)
        body = cert.read_bytes().splitlines(keepends=True)
        cert.write_bytes(b"".join(lines[:2] + body[2:]))
        run(*args, "--require-certificate", cert, status=2)
        marker = self.d/"executed"
        self.proof.write_bytes(b"".join(lines) + f'#eval IO.FS.writeFile "{marker}" "run"\n'.encode())
        run(*args, "--require-certificate", self.proof, status=2)
        self.assertFalse(marker.exists())

    def test_archived_capture(self):
        d = ROOT/"examples"
        args = ["verify", self.src, d/"fanout.repaired.json", "--rows", d/"rows.json",
                "--observed", d/"cpu.json"]
        run(*args, "--certificate", self.proof)
        run(*args[:3], "--require-certificate", self.proof, status=2)
        for index in (4, 6):
            alternate = self.d/"equivalent.json"
            alternate.write_bytes(args[index].read_bytes() + b" ")
            samples = args.copy()
            samples[index] = alternate
            run(*samples, "--require-certificate", self.proof, status=2)
        for flag, path in (("--rows", args[4]), ("--observed", args[6])):
            run(*args[:3], flag, path, status=2)
        wrong = read_json(args[6])
        wrong["outputs"]["q"][3][0] += 1
        altered = run(*args[:-1], self.write(wrong), "--require-certificate", self.proof, status=1)
        self.assertFalse(altered["ok"])
        self.assertNotIn("replayed", altered)
        self.assertEqual(altered["observation"]["difference"],
                         dict(output="q", row=3, column=0, expected=35, observed=36))
        wrong["outputs"]["q"].pop()
        run(*args[:-1], self.write(wrong), status=2)
        wrong = read_json(args[4])
        wrong["x"][0][0] = 256
        run(*args[:4], self.write(wrong), *args[5:], status=2)

    def test_residual_witness(self):
        # Only the second residual column is unsafe. The proof identifies
        # the site, physical branch, zero point and actual column in the file.
        src = self.write({"version": 1, "sites": [
            {"name": "y", "input": "x", "zero": 17, "weights": [[0,0],[0,0],[0,0]],
             "gather": [0,2], "residual": [[1,127],[1,127]]}]})
        result = run("check", src, "--certificate", self.proof, status=1)
        self.assertEqual(result["sites"][0]["witness"]["branch"], "residual")
        self.assertIn("model.operand 0 true 1", self.proof.read_text())
        self.assertTrue(run("check", src, "--require-certificate", self.proof, status=1)["replayed"])
        src.write_bytes(src.read_bytes() + b"\n")
        run("check", src, "--require-certificate", self.proof, status=2)

    def test_check_and_replay(self):
        original = run("check", self.src, "--certificate",self.proof,status=1)
        self.assertEqual(original["mass"],238)
        witness = original["sites"][0]["witness"]
        self.assertEqual((witness["i"],witness["j"],witness["wide"],witness["narrow"]),
                         (0,2,64770,32767))
        out = run("repair",self.src,self.target)
        self.assertEqual(out["gather_rows"],[4,0])
        self.assertEqual(run("check", self.target, "--certificate", self.d/"safe.lean")["mass"],0)
        path = self.d/"fresh.lean"
        self.assertTrue(run("verify",self.src,self.target,"--certificate",path)["replayed"])
        self.assertTrue(run("verify",self.src,self.target,"--certificate",path)["replayed"])
        path.write_text("invalid Lean source")
        rejected = run("verify",self.src,self.target,"--certificate",path,status=2)
        self.assertIn("does not match",rejected["error"])
        self.assertEqual(path.read_text(),"invalid Lean source")

    def test_no_overwrite_or_partial_publication(self):
        self.target.write_bytes(b"preserve")
        run("repair",self.src,self.target,status=2)
        self.assertEqual(self.target.read_bytes(),b"preserve")
        self.target.unlink()
        self.proof.write_bytes(b"mismatched")
        run("repair",self.src,self.target,"--certificate",self.proof,status=2)
        self.assertFalse(self.target.exists())

    def test_mutations(self):
        run("repair",self.src,self.target)
        original = read_json(self.target)
        for key, value in [("name","new"),("input","y2"),("zero",8)]:
            obj = read_json(self.target)
            obj["sites"][0][key] = value
            diff = run("compare",self.src,self.write(obj),status=1)["difference"]
            self.assertEqual(diff["field"],key)
        for key in ("weights","residual"):
            obj = read_json(self.target)
            obj["sites"][0][key][1][1] += 1
            diff = run("verify",self.src,self.write(obj),"--certificate",self.proof,status=1)
            self.assertEqual(diff["difference"]["field"],key)
            self.assertFalse(self.proof.exists())
        # Different but safe and exact decomposition, rejected by canonical verification.
        obj = read_json(self.target)
        obj["sites"][0]["weights"][1][0] -= 1
        obj["sites"][0]["residual"][1][0] += 1
        alt = self.write(obj)
        self.assertTrue(run("check",alt)["safe"])
        run("verify",self.src,alt,status=1)
        self.assertEqual(original,read_json(self.target))

    def test_unsupported_json(self):
        p = self.write({})
        for raw in ['{"version":1,"version":1,"sites":[]}', '{"version":1}', '[]', '{bad']:
            p.write_text(raw)
            run("check",p,status=2)
        for key, value in [
            ("zero",True),("zero",1.0),("zero",256),("weights",[[1],[1,2]]),
            ("weights",[[128]]),("weights",[[-129]]),("weights",[[True]]),
            ("weights",[]),("input","y"),("name","q"),("extra",3),("name",""),
            ("weights",[[0],[0],[0]]),
        ]:
            obj = read_json(self.src)
            obj["sites"][0][key] = value
            run("check",self.write(obj),status=2)
        run("repair",self.src,self.target)
        for ids in ([],[2,1,0,3],[1,1,1,1],[0,1,2,4],[0,1,2],[-1,0,1,2]):
            obj = read_json(self.target)
            obj["sites"][0]["gather"] = ids
            run("check",self.write(obj),status=2)
        run("repair",self.target,self.d/"second.json",status=2)

    def test_run(self):
        run("repair",self.src,self.target)
        rows = ROOT/"examples/rows.json"
        self.assertEqual(run("run",self.src,rows,"--order","0,2,1,3")["outputs"]["y"][0][0],30975)
        expected = run("run",self.src,rows,"--wide")
        self.assertEqual(expected["outputs"]["y"][0][0],62978)
        self.assertEqual(run("run",self.src,rows),expected)
        self.assertEqual(run("run",self.target,rows,"--order","0,2,1,3"),expected)
        run("run",self.target,rows,"--order","0,0,1,2",status=2)
        run("run",self.target,self.write({"x":[[1,255,0,256]]}),status=2)
        run("run",self.target,self.write({"x":[[1,0,0]]}),status=2)

    def test_observations(self):
        rows = ROOT/"examples/rows.json"
        before = run("run",self.src,rows,"--order","0,2,1,3")
        record = self.write(before)
        self.assertTrue(run("run",self.src,rows,"--order","0,2,1,3",
                            "--observed",record)["matches"])
        diff = run("run",self.src,rows,"--wide","--observed",record,status=1)
        self.assertEqual(diff["cells"],12)
        self.assertEqual(diff["difference"], dict(output="y",row=0,column=0,
                                                 expected=62978,observed=30975))
        for invalid in [{}, {"outputs":{}}, {"outputs":{"y":[],"q":[]}}]:
            run("run",self.src,rows,"--observed",self.write(invalid),status=2)
        before["outputs"]["y"][0][0] = 2**31
        run("run",self.src,rows,"--observed",self.write(before),status=2)

    def test_names_are_data(self):
        obj = read_json(self.src)
        obj["sites"][0]["name"] = 'δ\"#eval "injection"/输出'
        p = self.write(obj)
        run("repair",p,self.target,"--certificate",self.proof)
        self.assertNotIn("injection",self.proof.read_text())


if __name__ == "__main__":
    unittest.main(verbosity=2)
