"""Closed ONNX grammar. Read inline protobuf tensors and never execute custom operators."""

import numpy as np
import onnx
from google.protobuf.message import DecodeError
from onnx import TensorProto as T, helper, numpy_helper

from .codec import require


def port(info, dtype):
    t = info.type.tensor_type
    require(info.type.WhichOneof("value") == "tensor_type" and t.elem_type == dtype
            and len(t.shape.dim) == 2, f"expected a rank-2 port {info.name!r}")
    leading, trailing = t.shape.dim
    kind = leading.WhichOneof("value")
    batch = getattr(leading, kind) if kind else None
    require(type(batch) is not int or batch > 0, "nonpositive batch extent")
    require(trailing.dim_value > 0, "K and N must be positive constants")
    return (info.name, batch, trailing.dim_value)


def inline_data(t):
    types = {T.INT8: np.int8, T.UINT8: np.uint8, T.INT64: np.int64, T.INT32: np.int32}
    require(t.data_type in types, f"unsupported initializer type for {t.name}")
    require(t.data_location == T.DEFAULT and not t.external_data and not t.HasField("segment"),
            "only whole inline tensors are accepted")
    require(len(t.dims) <= 2 and all(n > 0 for n in t.dims), "invalid tensor dimensions")
    field = "int64_data" if t.data_type == T.INT64 else "int32_data"
    if t.HasField("raw_data"):
        field = "raw_data"
    allowed = {"dims", "data_type", "name", "doc_string", "metadata_props", "data_location", field}
    require(all(f.name in allowed for f, _ in t.ListFields()), "ambiguous tensor payload")
    if field == "int32_data":
        lim = np.iinfo(types[t.data_type])
        require(all(lim.min <= x <= lim.max for x in t.int32_data), "invalid typed initializer")
    return numpy_helper.to_array(t)


def parse(blob):
    m = onnx.load_model_from_string(blob)
    require(7 <= m.ir_version <= onnx.IR_VERSION and len(m.opset_import) == 1
            and m.opset_import[0].domain == "" and
            13 <= m.opset_import[0].version <= onnx.defs.onnx_opset_version(),
            "expected one default opset >= 13 with supported IR version")
    require(not m.functions and not m.training_info and not m.configuration,
            "unsupported functions, training or device configuration")
    g = m.graph
    require(not g.sparse_initializer and not g.quantization_annotation, "unsupported graph metadata")
    require(all(not t.external_data and t.data_location == T.DEFAULT for t in g.initializer),
            "external initializers are unsupported")
    inputs = [port(i, T.UINT8) for i in g.input]
    outputs = [port(i, T.INT32) for i in g.output]
    ports = {"inputs": inputs, "outputs": outputs, "ir": m.ir_version,
             "opset": m.opset_import[0].version}
    shapes = {a: (b,k) for a,b,k in inputs}
    constants = {t.name: t for t in g.initializer}
    require(len(constants) == len(g.initializer) and len(shapes) == len(inputs),
            "duplicate initializer or graph input")
    require(set(constants).isdisjoint(shapes), "overridable initializer")
    nodes = {}
    for node in g.node:
        require(not node.domain and not node.overload and not node.device_configurations
                and node.op_type in {"MatMulInteger", "Gather", "Add"} and
                len(node.output) == 1 and node.output[0] and node.output[0] not in nodes,
                f"unsupported node {node.op_type!r}")
        nodes[node.output[0]] = node

    used, inputs_read, constants_read = set(), set(), set()

    def read_node(name, op):
        require(name in nodes and nodes[name].op_type == op, f"expected {op} at {name!r}")
        require(name not in used, f"shared intermediate {name!r}")
        used.add(name)
        node = nodes[name]
        if op != "Gather":
            require(not node.attribute, f"unexpected attributes on {name!r}")
        return node

    def init(name, types, ranks):
        require(name in constants, f"missing constant {name!r}")
        t = constants[name]
        require(t.data_type in types and len(t.dims) in ranks, f"bad tensor {name!r}")
        constants_read.add(name)
        return inline_data(t)

    def projection(name):
        node = read_node(name, "MatMulInteger")
        require(2 <= len(node.input) <= 4, "invalid MatMulInteger")
        a, w, za, zb = (list(node.input) + ["",""])[:4]
        matrix = init(w, (T.INT8,), (2,))
        z = int(init(za, (T.UINT8,), (0,))) if za else 0
        if zb:
            b = init(zb, (T.INT8,), (0,1))
            require((not b.ndim or b.shape == (matrix.shape[1],)) and not np.any(b),
                    "B zero point must be zero per tensor or per column")
        return a, matrix, z

    sites, intermediates = [], {}
    for name, batch, n in outputs:
        require(name in nodes, "each output must be a computed projection")
        s = {"name": name}
        if nodes[name].op_type == "Add":
            add = read_node(name, "Add")
            require(len(add.input) == 2, "invalid Add arity")
            x, w, z = projection(add.input[0])
            gathered, residual, zr = projection(add.input[1])
            gather = read_node(gathered, "Gather")
            require(len(gather.input) == 2 and len(gather.attribute) == 1 and
                    gather.attribute[0].type == onnx.AttributeProto.INT and
                    gather.attribute[0].name == "axis" and
                    helper.get_attribute_value(gather.attribute[0]) in (-1,1),
                    "expected Gather on axis 1 or -1")
            require(gather.input[0] == x and zr == z, "residual wire or zero point changed")
            indices = init(gather.input[1], (T.INT64,T.INT32), (1,))
            require(residual.shape == (indices.size,n), "residual shape disagrees with Gather")
            s.update(gather=indices.tolist(), residual=residual.tolist())
            intermediates[gathered] = (T.UINT8,batch,indices.size)
            for branch in add.input:
                intermediates[branch] = (T.INT32,batch,n)
        else:
            x, w, z = projection(name)
        require(x in shapes and shapes[x] == (batch, w.shape[0]) and w.shape[1] == n,
                f"inconsistent ports for output {name!r}")
        inputs_read.add(x)
        s.update(input=x, weights=w.tolist(), zero=z)
        sites.append(s)
    require(inputs_read == set(shapes) and constants_read == set(constants)
            and used == set(nodes), "unused inputs, constants or nodes")
    seen = set()
    for info in g.value_info:
        require(info.name in intermediates and info.name not in seen, "unexpected value_info")
        seen.add(info.name)
        ty, batch, n = intermediates[info.name]
        require(port(info, ty) == (info.name, batch, n), "inconsistent intermediate shape")
    onnx.checker.check_model(m, full_check=True)
    return {"version": 1, "sites": sites}, ports


def load(data):
    try:
        return parse(data)
    except (DecodeError, onnx.checker.ValidationError, onnx.shape_inference.InferenceError, RuntimeError,
            TypeError, OverflowError, KeyError) as e:
        raise ValueError(f"invalid ONNX model: {e}") from e


def defaults(sites):
    dimensions = {s["input"]: len(s["weights"]) for s in sites}
    batch = {name: f"batch_{i}" for i, name in enumerate(dimensions)}
    return {"inputs": [(name, batch[name], k) for name,k in dimensions.items()],
            "outputs": [(s["name"], batch[s["input"]], len(s["weights"][0])) for s in sites],
            "ir": 9, "opset": 18}


def dump(sites, ports=None):
    ports = ports or defaults(sites)
    nodes, tensors = [], []
    used = {n for n, _, _ in ports["inputs"] + ports["outputs"]}

    def fresh():
        name = f"__audit_{len(used)}"
        while name in used:
            name += "_"
        used.add(name)
        return name

    def const(value, dtype):
        name = fresh()
        tensors.append(numpy_helper.from_array(np.asarray(value, dtype=dtype), name))
        return name

    def node(op, operands, output, **attrs):
        nodes.append(helper.make_node(op, operands, [output], **attrs))

    for s in sites:
        x, y = s["input"], s["name"]
        z = const(s["zero"], np.uint8)
        left = fresh() if "gather" in s else y
        node("MatMulInteger", [x, const(s["weights"], np.int8), z], left)
        if left != y:
            x2, right = fresh(), fresh()
            node("Gather", [x, const(s["gather"], np.int64)], x2, axis=1)
            node("MatMulInteger", [x2, const(s["residual"], np.int8), z], right)
            node("Add", [left, right], y)
    graph = helper.make_graph(
        nodes, "PairSafe",
        [helper.make_tensor_value_info(n,T.UINT8,[b,k]) for n,b,k in ports["inputs"]],
        [helper.make_tensor_value_info(n,T.INT32,[b,k]) for n,b,k in ports["outputs"]],
        initializer=tensors)
    model = helper.make_model(graph, ir_version=ports["ir"],
                              opset_imports=[helper.make_opsetid("", ports["opset"])])
    onnx.checker.check_model(model)
    return model.SerializeToString(deterministic=True)


def observe_cpu(data, ports, rows):
    """Run a validated ONNX snapshot, with no custom operator extensions."""
    import onnxruntime as ort
    values = {k: np.asarray(v, dtype=np.uint8) for k,v in rows.items()}
    options = ort.SessionOptions()
    options.intra_op_num_threads = options.inter_op_num_threads = 1
    try:
        session = ort.InferenceSession(data, sess_options=options, providers=["CPUExecutionProvider"])
        result = session.run([name for name,_,_ in ports["outputs"]], values)
    except Exception as e:
        # ORT exposes several separate exception classes for runtime failures.
        raise ValueError(f"ONNX Runtime CPU rejected the model or inputs: {e}") from e
    return {name: y.tolist() for (name,_,_),y in zip(ports["outputs"], result, strict=True)}
