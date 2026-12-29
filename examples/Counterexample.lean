-- model SHA-256 fd27401c22d52a2060acde616605691a3db8ca42f1f7c8eb55f475c543e6407f
import DeploymentAudit
open DeploymentAudit
namespace ProjectionEvidence
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- site 0, weights, column 0
def witness0 : Witness := ⟨0,2,127,127,64770,32767⟩
def column0 : List Int := [127,1,127,1]
theorem checked0 : witness0.check column0 = true := by decide +kernel
theorem unsafe0 : ¬ Clean column0 := Witness.refutes checked0
def zero0 : Int := 7
def lanes0 := witness0.lanes column0
theorem loss0 : Valid lanes0 ∧ (lanes0.map Prod.snd).Perm column0 ∧
    (run32 zero0 lanes0).toInt - exactDot zero0 lanes0 = -32003 := by
  have e := Witness.effect checked0 (z := zero0) (by decide +kernel)
  exact ⟨e.1,e.2.1,e.2.2.1.trans (by decide +kernel)⟩
#print axioms loss0
theorem safe_1_weights : AllSchedules [[120,-127,8,4]] :=
  allSchedules (by decide +kernel)
#print axioms safe_1_weights
end ProjectionEvidence
