"""Optional integration with protobuf, ONNX shape inference and ONNX Runtime CPU."""

import copy
import json
import tempfile
from pathlib import Path
import unittest

import numpy as np
import onnx
from onnx import TensorProto as T, helper as h, numpy_helper
import onnxruntime as ort

from test_core import ROOT, run
from deploy.codec import read_model
from deploy.engine import evaluate


# This graph is built independently of the repair serializer. It shares an
# input, has an implicit zero, a per-column B zero and an odd-length correction.
W = [[127, -31], [7, 0], [-7, 4], [4, -14], [7, 7]]
Q = [[-120], [0], [8], [5], [2]]
ROWS = [[0,255,1,227,77], [127]*5, [255]*5, [0]*5, [255,255,0,0,0]]


def base(batch="rows"):
    constants = [h.make_tensor("w",T.INT8,[5,2],sum(W, [])),
                 h.make_tensor("q",T.INT8,[5,1],sum(Q, [])),
                 h.make_tensor("za",T.UINT8,[],[127]),
                 h.make_tensor("zb",T.INT8,[2],[0,0])]
    nodes = [h.make_node("MatMulInteger", ["x","w","za","zb"], ["Y"]),
             h.make_node("MatMulInteger", ["x","q"], ["Q"])]
    g = h.make_graph(nodes, "source",
                     [h.make_tensor_value_info("x",T.UINT8,[batch,5])],
                     [h.make_tensor_value_info("Y",T.INT32,[batch,2]),
                      h.make_tensor_value_info("Q",T.INT32,[batch,1])],
                     initializer=constants)
    return h.make_model(g, ir_version=9, opset_imports=[h.make_opsetid("",18)])


def cpu(path, rows, optimized=True):
    options = ort.SessionOptions()
    options.graph_optimization_level = (ort.GraphOptimizationLevel.ORT_ENABLE_ALL if optimized
                                        else ort.GraphOptimizationLevel.ORT_DISABLE_ALL)
    options.inter_op_num_threads = options.intra_op_num_threads = 1
    session = ort.InferenceSession(str(path), sess_options=options, providers=["CPUExecutionProvider"])
    return {p.name: x.tolist() for p,x in zip(session.get_outputs(),
            session.run(None, {k:np.asarray(v, dtype=np.uint8) for k,v in rows.items()}), strict=True)}


def model_output(path, m):
    path.write_bytes(m.SerializeToString(deterministic=True))
    return path


class ONNX(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.src = model_output(self.d/"before.onnx",base())
        self.out = self.d/"after.onnx"
        self.proof = self.d/"Evidence.lean"

    def test_dynamic_fanout(self):
        src = read_model(self.src)[0]
        self.assertEqual(run("check",self.src,status=1)["mass"], 6)
        repaired = run("repair",self.src,self.out,"--certificate",self.proof)
        self.assertEqual(repaired["gather_rows"],[1,0])
        self.assertTrue(run("verify",self.src,self.out,"--certificate",self.proof)["replayed"])
        self.assertTrue(run("check",self.out)["safe"])
        self.assertEqual(read_model(self.out)[0][0]["gather"],[0])
        self.assertEqual([n.op_type for n in onnx.load(self.out).graph.node],
                         ["MatMulInteger","Gather","MatMulInteger","Add","MatMulInteger"])
        inferred = onnx.shape_inference.infer_shapes(onnx.load(self.out))
        self.assertEqual(read_model(model_output(self.d/"inferred.onnx",inferred)),read_model(self.out))
        for rows in [ROWS,ROWS[:1], np.random.default_rng(8).integers(0,256,size=(31,5)).tolist()]:
            matrix = np.asarray(rows,dtype=np.int64)
            expected = {"Y": ((matrix-127) @ W).tolist(), "Q": (matrix @ Q).tolist()}
            for optimized in (False, True):
                self.assertEqual(cpu(self.out, {"x":rows}, optimized), expected)
            self.assertEqual(evaluate(src, {"x":rows}, wide=True), expected)

    def test_json_to_onnx(self):
        source = ROOT/"examples/fanout.json"
        run("repair",source,self.out)
        result = run("verify",source,self.out)
        self.assertEqual(result["gather_rows"],[4,0])
        rows = json.loads((ROOT/"examples/rows.json").read_text())
        self.assertEqual(cpu(self.out, rows), evaluate(read_model(source)[0], rows, wide=True))
        m = onnx.load(self.out)
        m.opset_import[0].version += 1
        diff = run("verify", source, model_output(self.out,m), status=1)
        self.assertEqual(diff["difference"]["field"],"onnx_ports")

    def test_observe_cpu(self):
        from deploy.codec import encode_model
        source = ROOT/"examples/fanout.onnx"
        sites = read_model(source.with_suffix(".json"))[0]
        self.assertEqual(source.read_bytes(), encode_model(source,sites))
        rows = ROOT/"examples/rows.json"
        run("repair",source,self.out)
        self.assertEqual(self.out.read_bytes(), (ROOT/"examples/fanout.repaired.onnx").read_bytes())
        observed = run("observe",self.out,rows)
        self.assertEqual(observed, json.loads((ROOT/"examples/cpu.json").read_bytes()))
        self.assertEqual(observed["outputs"], cpu(self.out,json.loads(rows.read_text())))
        capture = self.d/"capture.json"
        capture.write_text(json.dumps(observed))
        match = run("run",source,rows,"--wide","--observed",capture)
        self.assertEqual(match,dict(matches=True,cells=12,mismatches=0))
        args = ["verify", source, self.out, "--rows", rows, "--observed", capture]
        self.assertEqual(run(*args, "--certificate", self.proof)["observation"], match)
        self.assertTrue(run(*args, "--require-certificate", self.proof)["replayed"])
        self.assertIn("theorem observations", self.proof.read_text())
        for i in (1, 2):
            changed = onnx.load(args[i])
            changed.doc_string = "only the serialized metadata changed"
            updated = args.copy()
            updated[i] = model_output(self.d/"alternate.onnx", changed)
            self.assertTrue(run("compare", *updated[1:3])["ok"])
            stale = run(*updated, "--require-certificate", self.proof, status=2)
            self.assertIn("does not match", stale["error"])
        for bad in [[1,2,3],[1,2,3,-1],[1,2,3,256],[0,0,0,False]]:
            capture.write_text(json.dumps({"x":[bad]}))
            run("observe",self.out,capture,status=2)
        run("observe",source.with_suffix(".json"),rows,status=2)

    def test_multiple_inputs(self):
        graph = base()
        graph.graph.input.append(h.make_tensor_value_info("second", T.UINT8, ["rows", 5]))
        graph.graph.node[1].input[0] = "second"
        model_output(self.src, graph)
        run("repair", self.src, self.out)
        rows, observed = self.d/"rows.json", self.d/"cpu.json"
        rows.write_text(json.dumps({"x": ROWS, "second": ROWS[::-1]}))
        recorded = run("observe", self.out, rows)
        observed.write_text(json.dumps(recorded))
        args = ["verify", self.src, self.out, "--rows", rows, "--observed", observed]
        checked = run(*args, "--certificate", self.proof)
        self.assertEqual(checked["observation"]["cells"], 15)
        changing = onnx.load(self.out)
        changing.graph.input.reverse()
        diff = run("verify", self.src, model_output(self.d/"swapped.onnx", changing), status=1)
        self.assertEqual(diff["difference"]["field"], "onnx_ports")
        rows.write_text(json.dumps({"x": ROWS, "second": ROWS[:1]}))
        self.assertIn("dynamic batch", run(*args, status=2)["error"])

    def test_static_shape(self):
        model_output(self.src,base(5))
        run("repair",self.src,self.out)
        p = self.d/"input.json"
        p.write_text(json.dumps({"x":ROWS}))
        self.assertEqual(run("run", self.out,p)["outputs"], cpu(self.out, {"x":ROWS}))
        p.write_text(json.dumps({"x":ROWS[:2]}))
        run("run",self.out,p,status=2)
        diff = run("compare",model_output(self.src,base(4)),self.out,status=1)
        self.assertEqual(diff["difference"]["field"], "onnx_ports")

    def test_tampering(self):
        run("repair",self.src,self.out,"--certificate",self.proof)
        modified = onnx.load(self.out)
        modified.doc_string = "harmless metadata"
        self.assertTrue(run("compare",self.src,model_output(self.out,modified))["ok"])
        self.assertIn("does not match",run("verify",self.src,self.out,
            "--certificate",self.proof,status=2)["error"])
        for k, expected in [(0,"weights"), (1,"gather"), (2,"residual")]:
            m = copy.deepcopy(modified)
            name = m.graph.node[k].input[1]
            t = next(t for t in m.graph.initializer if t.name == name)
            a = numpy_helper.to_array(t).copy()
            a.flat[0] += 1
            t.CopyFrom(numpy_helper.from_array(a, name))
            diff = run("verify",self.src,model_output(self.out,m),status=1)
            self.assertEqual(diff["difference"]["field"],expected)
        modified.graph.node[1].attribute[0].i = 0
        run("check",model_output(self.out, modified),status=2)

    def test_invalid_models(self):
        # Rejected entirely, with no best-effort extraction of a valid subgraph.
        cases = [base() for _ in range(12)]
        cases[0].graph.initializer[-1].int32_data[0] = 1
        cases[1].graph.initializer[0].int32_data[0] = 256
        cases[2].graph.initializer[0].data_location = T.EXTERNAL
        cases[3].graph.initializer[0].raw_data = b"\x00"*10
        cases[4].graph.node[1].domain = "custom"
        cases[5].graph.input.append(h.make_tensor_value_info("w", T.INT8, [5,2]))
        cases[6].graph.initializer.append(h.make_tensor("extra", T.INT8, [], [0]))
        cases[7].graph.node.append(h.make_node("MatMulInteger",["x","q"],["dead"]))
        cases[8].graph.output[0].type.tensor_type.shape.dim[1].dim_value = 3
        cases[9].graph.node[0].op_type = "MatMul"
        cases[10].graph.initializer[2].dims.append(1)
        cases[11].graph.value_info.append(h.make_tensor_value_info("Y",T.UINT8,["rows",2]))
        for i,m in enumerate(cases):
            with self.subTest(case=i), self.assertRaises(ValueError):
                read_model(model_output(self.src,m))
        self.src.write_bytes(b"\xff")
        run("check",self.src,status=2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
