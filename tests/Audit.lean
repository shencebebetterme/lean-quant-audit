import Lean
import DeploymentAudit

open Lean

#print axioms DeploymentAudit.Capture.agrees
#print axioms DeploymentAudit.Archive.equivalent
#print axioms DeploymentAudit.Archive.ports_preserved
#print axioms DeploymentAudit.Archive.all_safe
#print axioms DeploymentAudit.verify_sound
#print axioms DeploymentAudit.optimal
#print axioms DeploymentAudit.realized
#print axioms DeploymentAudit.plan_min
#print axioms DeploymentAudit.input_width
#print axioms DeploymentAudit.clean_iff
#print axioms DeploymentAudit.Witness.deploy_counterexample
#print axioms DeploymentAudit.Witness.effect
#print axioms DeploymentAudit.allSchedules
#print axioms DeploymentAudit.partial_fits
#print axioms DeploymentAudit.VNNI.sound
#print axioms DeploymentAudit.VNNI.Trace.repair_agrees
#print axioms DeploymentAudit.VNNI.Trace.output_eq_iff

run_cmd do
  let header := (← getEnv).header
  let mut n : Nat := 0
  for name in header.moduleNames, md in header.moduleData do
    if name.getRoot == `DeploymentAudit then
      for info in md.constants do
        if info.isAxiom then throwError "axiom {info.name}"
        for dep in ← collectAxioms info.name do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
            throwError "unexpected dependency {dep} in {info.name}"
        n := n + 1
  if n = 0 then throwError "empty audit"
  logInfo m!"Checked dependencies of {n} library declarations"
