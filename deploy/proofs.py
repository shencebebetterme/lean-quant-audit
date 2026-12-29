"""Emit closed theorem instances. File data can only become numbers or Booleans."""

import subprocess
import tempfile
from pathlib import Path

from .codec import require
from .engine import ROOT


def list_of(xs, render=str):
    return "[" + ",".join(render(x) for x in xs) + "]"


def string(value):
    # Do not interpolate names from an untrusted file into Lean syntax.
    return f"(String.ofList (List.map Char.ofNat {list_of(map(ord, value))}))"


def source_def(s):
    return (f'⟨{string(s["name"])},{string(s["input"])},{s["zero"]},{s["k"]},'
            f'{list_of(s["columns"], list_of)}⟩')


def target_def(t):
    def vector(p):
        return f'⟨{list_of(p["primary"])},{list_of(p["residual"])}⟩'
    bs = list_of(t["mask"], lambda b: "true" if b else "false")
    return (f'⟨{string(t["name"])},{string(t["input"])},{t["zero"]},{bs},'
            f'{list_of(t["passes"], vector)}⟩')


def header(digests):
    comments = [f"-- {key} SHA-256 {value}" for key, value in digests.items()]
    return comments + ["import DeploymentAudit", "open DeploymentAudit",
                       "namespace ProjectionEvidence", "set_option maxRecDepth 8192",
                       "set_option maxHeartbeats 4000000", ""]


def port_def(port):
    name, batch, size = port
    if batch is None:
        extent = ".anonymous"
    elif type(batch) is int:
        extent = f".fixed {batch}"
    else:
        extent = f".symbolic {string(batch)}"
    return f"⟨{string(name)},{extent},{size}⟩"


def archive_def(sites, ports):
    # Render the actual row layout and index sequence. Do not transpose or
    # convert indices to a membership mask in this path.
    def stored(s):
        return (f'⟨{string(s["name"])},{string(s["input"])},{s["zero"]},'
                f'{list_of(s["weights"], list_of)},{list_of(s.get("gather", []))},'
                f'{list_of(s.get("residual", []), list_of)}⟩')

    interface = "none"
    if ports is not None:
        interface = (f'some ⟨{list_of(ports["inputs"], port_def)},'
                     f'{list_of(ports["outputs"], port_def)},{ports["ir"]},{ports["opset"]}⟩')
    return f"⟨{list_of(sites, stored)},{interface}⟩"


def named_rows(tables):
    def entry(item):
        name, rows = item
        return f"({string(name)},{list_of(rows, list_of)})"
    return list_of(tables.items(), entry)


def certificate(request, digests, original, repaired, capture=None):
    lines = header(digests)
    lines.extend([
        f'def original : Archive := {archive_def(*original)}',
        f'def repaired : Archive := {archive_def(*repaired)}',
        f'def sources : List Source := {list_of(request["sources"], source_def)}',
        f'def targets : List Target := {list_of(request["targets"], target_def)}',
        'theorem source_layout : original.sources = sources := by decide +kernel',
        'theorem target_layout : repaired.targets = targets := by decide +kernel',
        f'theorem verdict : original.check repaired {request["cost"]} = true := by decide +kernel',
        f'theorem deployment : Certified sources targets {request["cost"]} := by',
        '  rw [← source_layout, ← target_layout]',
        '  exact Archive.certified verdict',
        'theorem stored_outputs : original.Equivalent repaired := Archive.equivalent verdict',
        '#print axioms deployment',
        '#print axioms stored_outputs'])
    if capture is not None:
        rows, observed = capture
        lines.extend([
            f'def capture : Capture := ⟨{named_rows(rows)},{named_rows(observed)}⟩',
            'theorem sampled : capture.fits original = true := by decide +kernel',
            'theorem observations : capture.Agrees original repaired := Capture.agrees verdict sampled',
            '#print axioms observations'])
    lines.extend(['end ProjectionEvidence', ''])
    return "\n".join(lines)


def check_certificate(sites, report, digests, ports):
    def stat(site):
        return f'({str(site["safe"]).lower()},{site["unsafe_columns"]},{site["mass"]})'

    lines = header(digests)
    lines.extend([
        f'def model : Archive := {archive_def(sites, ports)}',
        'theorem layout : model.valid = true := by decide +kernel',
        f'theorem verdict : model.safe = {str(report["safe"]).lower()} := by decide +kernel',
        f'theorem reports : model.sites.map Stored.report = {list_of(report["sites"], stat)} :=',
        '  by decide +kernel',
        f'theorem total : (model.sites.map fun s => s.report.2.2).sum = {report["mass"]} :=',
        '  by decide +kernel',
        '#print axioms verdict'])
    if report["safe"]:
        lines.extend([
            'theorem safety : ∀ s ∈ model.sites, AllSchedules s.physical := Archive.all_safe verdict',
            '#print axioms safety'])
    for j, (site, result) in enumerate(zip(sites, report["sites"], strict=True)):
        if result["safe"]:
            lines.extend([
                f'theorem safe_{j} : AllSchedules (model.sites.get ⟨{j}, by decide +kernel⟩).physical :=',
                '  allSchedules (by decide +kernel)',
                f'#print axioms safe_{j}'])
            continue
        w = result["witness"]
        col = [row[w["column"]] for row in site[w["branch"]]]
        fields = ",".join(str(w[k]) for k in ("i", "j", "a", "b", "wide", "narrow"))
        lines.extend([
            f'-- site {j}, {w["branch"]}, column {w["column"]}',
            f'def witness{j} : Witness := ⟨{fields}⟩',
            f'def column{j} : List Int := {list_of(col)}',
            f'theorem checked{j} : witness{j}.check column{j} = true := by decide +kernel',
            f'theorem unsafe{j} : ¬ Clean column{j} := Witness.refutes checked{j}',
            f'def zero{j} : Int := {site["zero"]}',
            f'theorem origin{j} : model.operand {j} {str(w["branch"] == "residual").lower()} '
            f'{w["column"]} = some (zero{j}, column{j}) := by decide +kernel',
            f'def lanes{j} := witness{j}.lanes column{j}',
            f'theorem loss{j} : Valid lanes{j} ∧ (lanes{j}.map Prod.snd).Perm column{j} ∧',
            f'    (run32 zero{j} lanes{j}).toInt - exactDot zero{j} lanes{j} = {w["narrow"] - w["wide"]} := by',
            f'  have e := Witness.effect checked{j} (z := zero{j}) (by decide +kernel)',
            '  exact ⟨e.1,e.2.1,e.2.2.1.trans (by decide +kernel)⟩',
            f'#print axioms loss{j}'])
    return "\n".join(lines + ['end ProjectionEvidence', ''])


def replay(proof, dest, *, required=False):
    data = proof.encode("utf-8")
    save = False
    if dest is not None:
        require(dest.suffix == ".lean", "certificate path must end in .lean")
        try:
            with dest.open("rb") as stream:
                require(stream.read(len(data) + 1) == data,
                        "stored certificate does not match regenerated bytes")
        except FileNotFoundError:
            require(not required, "required certificate is missing")
            save = True
    # Always compile the freshly rendered file. Never run user-supplied Lean code.
    with tempfile.TemporaryDirectory(prefix="audit-") as d:
        fresh = Path(d) / "Report.lean"
        fresh.write_bytes(data)
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", fresh], cwd=ROOT,
                             text=True, capture_output=True, encoding="utf-8", timeout=90)
        require(run.returncode == 0 and "sorryAx" not in run.stdout,
                "certificate replay failed\n" +
                (run.stdout + run.stderr)[:1800])
    if save:
        with dest.open("xb") as stream:
            stream.write(data)
