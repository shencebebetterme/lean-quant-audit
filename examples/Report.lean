-- source SHA-256 fd27401c22d52a2060acde616605691a3db8ca42f1f7c8eb55f475c543e6407f
-- target SHA-256 edea96aa1453e70f0729d53ee81fa3a328bc712859d1d20ca3cd7b8bea3123fd
import DeploymentAudit
open DeploymentAudit
namespace ProjectionEvidence
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sources : List Source := [⟨(String.ofList (List.map Char.ofNat [121])),(String.ofList (List.map Char.ofNat [120])),7,4,[[127,1,127,1],[1,-120,2,-120]]⟩,⟨(String.ofList (List.map Char.ofNat [113])),(String.ofList (List.map Char.ofNat [120])),0,4,[[120,-127,8,4]]⟩]
def targets : List Target := [⟨(String.ofList (List.map Char.ofNat [121])),(String.ofList (List.map Char.ofNat [120])),7,[true,true,true,true],[⟨[64,1,64,1],[63,0,63,0]⟩,⟨[1,-64,2,-64],[0,-56,0,-56]⟩]⟩,⟨(String.ofList (List.map Char.ofNat [113])),(String.ofList (List.map Char.ofNat [120])),0,[false,false,false,false],[⟨[120,-127,8,4],[]⟩]⟩]
theorem deployment : Certified sources targets 238 :=
  verify_sound (by decide +kernel)
#print axioms deployment
end ProjectionEvidence
