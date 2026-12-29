-- source SHA-256 fd27401c22d52a2060acde616605691a3db8ca42f1f7c8eb55f475c543e6407f
-- target SHA-256 edea96aa1453e70f0729d53ee81fa3a328bc712859d1d20ca3cd7b8bea3123fd
-- rows SHA-256 a5200c3daf3f6de1cb2c6803bf3459f312d6ad3bac1b4bb14c12d58666f1fab4
-- observed SHA-256 e7199fafad0660dfca5a2ced218ed1b8618ea9431c398cfda8fd2640e1bf7c7f
import DeploymentAudit
open DeploymentAudit
namespace ProjectionEvidence
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def original : Archive := ⟨[⟨(String.ofList (List.map Char.ofNat [121])),(String.ofList (List.map Char.ofNat [120])),7,[[127,1],[1,-120],[127,2],[1,-120]],[],[]⟩,⟨(String.ofList (List.map Char.ofNat [113])),(String.ofList (List.map Char.ofNat [120])),0,[[120],[-127],[8],[4]],[],[]⟩],none⟩
def repaired : Archive := ⟨[⟨(String.ofList (List.map Char.ofNat [121])),(String.ofList (List.map Char.ofNat [120])),7,[[64,1],[1,-64],[64,2],[1,-64]],[0,1,2,3],[[63,0],[0,-56],[63,0],[0,-56]]⟩,⟨(String.ofList (List.map Char.ofNat [113])),(String.ofList (List.map Char.ofNat [120])),0,[[120],[-127],[8],[4]],[],[]⟩],none⟩
def sources : List Source := [⟨(String.ofList (List.map Char.ofNat [121])),(String.ofList (List.map Char.ofNat [120])),7,4,[[127,1,127,1],[1,-120,2,-120]]⟩,⟨(String.ofList (List.map Char.ofNat [113])),(String.ofList (List.map Char.ofNat [120])),0,4,[[120,-127,8,4]]⟩]
def targets : List Target := [⟨(String.ofList (List.map Char.ofNat [121])),(String.ofList (List.map Char.ofNat [120])),7,[true,true,true,true],[⟨[64,1,64,1],[63,0,63,0]⟩,⟨[1,-64,2,-64],[0,-56,0,-56]⟩]⟩,⟨(String.ofList (List.map Char.ofNat [113])),(String.ofList (List.map Char.ofNat [120])),0,[false,false,false,false],[⟨[120,-127,8,4],[]⟩]⟩]
theorem source_layout : original.sources = sources := by decide +kernel
theorem target_layout : repaired.targets = targets := by decide +kernel
theorem verdict : original.check repaired 238 = true := by decide +kernel
theorem deployment : Certified sources targets 238 := by
  rw [← source_layout, ← target_layout]
  exact Archive.certified verdict
theorem stored_outputs : original.Equivalent repaired := Archive.equivalent verdict
#print axioms deployment
#print axioms stored_outputs
def capture : Capture := ⟨[((String.ofList (List.map Char.ofNat [120])),[[255,0,255,0],[0,255,0,255],[255,255,255,255],[7,7,7,7]])],[((String.ofList (List.map Char.ofNat [121])),[[62978,2424],[-1282,-59541],[63488,-58776],[0,0]]),((String.ofList (List.map Char.ofNat [113])),[[32640],[-31365],[1275],[35]])]⟩
theorem sampled : capture.fits original = true := by decide +kernel
theorem observations : capture.Agrees original repaired := Capture.agrees verdict sampled
#print axioms observations
end ProjectionEvidence
