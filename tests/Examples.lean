import DeploymentAudit
open DeploymentAudit

example : clip (limits [127, 3, 41]) 127 = 87 := by decide +kernel
example : mainWeights [-128, -7, 80, -112, 49] = [-64, -7, 79, -64, 49] := by decide +kernel
example : correction [-128, -7, 80, -112, 49] = [-64, 0, 1, -48, 0] := by decide +kernel
example : (⟨0, 2, 127, 127, 64770, 32767⟩ : Witness).check [127, 1, 127, 1] := by
  decide +kernel
example : (⟨0, 2, 127, 126, 64515, 32767⟩ : Witness).check [127, 1, 127, 1] = false := by
  decide +kernel
example : cleanCheck [1,127,1] := by decide +kernel
example : cleanCheck [1,-128,0,-1] = false := by decide +kernel

def source : Source := ⟨"y","x",7,4,[[127,1,127,1],[1,-120,2,-120]]⟩
def target : Target := ⟨"y","x",7,[true,true,true,true],
    [⟨[64,1,64,1], [63,0,63,0]⟩, ⟨[1,-64,2,-64],[0,-56,0,-56]⟩]⟩

example : Certified [source] [target] 238 := verify_sound (by decide +kernel)
example : verify [source] [{target with zero := 0}] 238 = false := by decide +kernel
example : verify [source] [target] 237 = false := by decide +kernel
example : verify [source, source] [target, target] 476 = false := by decide +kernel
example : expand [false, true] [34, 0] = none := by decide +kernel
example : expand [false, true] [] = none := by decide +kernel
example : expand [false, true] [63] = some [0,63] := by decide +kernel

example : storedCost [target] = 238 := by decide +kernel
example : planOK [source,⟨"q","x",0,2,[[1,2]]⟩] = false := by decide +kernel
example : planOK [source,⟨"q","x",0,4,[[1,2,3,4]]⟩] = true := by decide +kernel
example : planOK [source,⟨"q","y",0,4,[[1,2,3,4]]⟩] = false := by decide +kernel
example : planOK [source,⟨"q","z",0,2,[[1,2]]⟩] = true := by decide +kernel

-- The same membership mask can hide a different physical Gather order.
def rawSite : Stored := ⟨"y", "x", 7, [[127],[1],[127],[1]], [], []⟩
def splitSite : Stored := ⟨"y", "x", 7, [[64],[1],[64],[1]], [0,2], [[63],[63]]⟩
def rawFile : Archive := ⟨[rawSite], none⟩
def splitFile : Archive := ⟨[splitSite], none⟩
def reordered : Archive := ⟨[{splitSite with indices := [2,0]}], none⟩

example : reordered.targets = splitFile.targets := by decide +kernel
example : rawFile.check reordered 126 = false := by decide +kernel
example : rawFile.Equivalent splitFile :=
  Archive.equivalent (cost := 126) (by decide +kernel)
example : Stored.layout {splitSite with indices := [0,0,2]} = false := by decide +kernel
example : Stored.layout {splitSite with residual := [[63],[63,0]]} = false := by decide +kernel
example : rawFile.operand 0 false 0 = some (7,[127,1,127,1]) := by decide +kernel

def sample : Capture := ⟨[("x",[[255,0,255,0]])],[("y",[[62978]])]⟩
example : sample.Agrees rawFile splitFile :=
  Capture.agrees (cost := 126) (by decide +kernel) (by decide +kernel)
example : Capture.fits {sample with outputs := [("y",[[30975]])]} rawFile = false := by
  decide +kernel
example : Capture.fits {sample with outputs := []} rawFile = false := by decide +kernel
example : Capture.fits {sample with inputs := [("x",[])]} rawFile = false := by decide +kernel
example : Capture.fits {sample with inputs := sample.inputs ++ sample.inputs} rawFile = false := by
  decide +kernel
