-- model SHA-256 fd27401c22d52a2060acde616605691a3db8ca42f1f7c8eb55f475c543e6407f
import DeploymentAudit
open DeploymentAudit
namespace ProjectionEvidence
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def model : Archive := ⟨[⟨(String.ofList (List.map Char.ofNat [121])),(String.ofList (List.map Char.ofNat [120])),7,[[127,1],[1,-120],[127,2],[1,-120]],[],[]⟩,⟨(String.ofList (List.map Char.ofNat [113])),(String.ofList (List.map Char.ofNat [120])),0,[[120],[-127],[8],[4]],[],[]⟩],none⟩
theorem layout : model.valid = true := by decide +kernel
theorem verdict : model.safe = false := by decide +kernel
theorem reports : model.sites.map Stored.report = [(false,2,238),(true,0,0)] :=
  by decide +kernel
theorem total : (model.sites.map fun s => s.report.2.2).sum = 238 :=
  by decide +kernel
#print axioms verdict
-- site 0, weights, column 0
def witness0 : Witness := ⟨0,2,127,127,64770,32767⟩
def column0 : List Int := [127,1,127,1]
theorem checked0 : witness0.check column0 = true := by decide +kernel
theorem unsafe0 : ¬ Clean column0 := Witness.refutes checked0
def zero0 : Int := 7
theorem origin0 : model.operand 0 false 0 = some (zero0, column0) := by decide +kernel
def lanes0 := witness0.lanes column0
theorem loss0 : Valid lanes0 ∧ (lanes0.map Prod.snd).Perm column0 ∧
    (run32 zero0 lanes0).toInt - exactDot zero0 lanes0 = -32003 := by
  have e := Witness.effect checked0 (z := zero0) (by decide +kernel)
  exact ⟨e.1,e.2.1,e.2.2.1.trans (by decide +kernel)⟩
#print axioms loss0
theorem safe_1 : AllSchedules (model.sites.get ⟨1, by decide +kernel⟩).physical :=
  allSchedules (by decide +kernel)
#print axioms safe_1
end ProjectionEvidence
