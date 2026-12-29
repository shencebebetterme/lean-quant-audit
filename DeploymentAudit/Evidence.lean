import DeploymentAudit.Plan

/-!
Verifiable examples of the uncorrected failure. A witness stores the
indices, the corresponding original signed bytes and the two reported sums.
It does not require paired saturation to occur on any particular processor.
-/
namespace DeploymentAudit

structure Witness where
  i : Nat
  j : Nat
  a : Int
  b : Int
  wide : Int
  narrow : Int
  deriving Repr, DecidableEq

namespace Witness

def check (w : Witness) (xs : List Int) : Bool :=
  admissible xs && decide (w.i < w.j ∧ xs[w.i]? = some w.a ∧ xs[w.j]? = some w.b ∧
    w.wide = 255*w.a + 255*w.b ∧ w.narrow = sat w.wide ∧ w.wide ≠ w.narrow)

/-- A checked pair disproves the safety condition on the supplied operands. -/
theorem refutes {w : Witness} {xs : List Int} (ok : w.check xs = true) : ¬ Clean xs := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨_,ij, hi, hj, wide, narrow, diff⟩ := ok
  obtain ⟨i, a⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨j, b⟩ := List.getElem?_eq_some_iff.mp hj
  intro clean
  have bound := List.pairwise_iff_getElem.mp clean w.i w.j i j ij
  rw [a,b] at bound
  rw [narrow, wide, (test_pair _ _).mpr bound] at diff
  exact diff rfl

theorem deploy_counterexample {w : Witness} {xs : List Int} (ok : w.check xs = true)
    (z : Int) : ∃ l : List Lane,
    Valid l ∧ (l.map Prod.snd).Perm xs ∧ run z l ≠ exactDot z l := by
  have good := (admissible_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  apply Classical.byContradiction
  intro hs
  apply refutes ok
  apply (clean_iff good z).mpr
  intro l valid p
  exact Classical.byContradiction fun h => hs ⟨l,valid,p,h⟩

end Witness

/-- A checked verdict for one physical column in isolation. -/
def cleanCheck (xs : List Int) : Bool := admissible xs && mainWeights xs == xs

theorem cleanCheck_sound {xs : List Int} (h : cleanCheck xs = true) (z : Int) :
    ∀ l : List Lane, Valid l → (l.map Prod.snd).Perm xs →
      run z l = exactDot z l := by
  simp only [cleanCheck, Bool.and_eq_true, beq_iff_eq] at h
  have bytes := (admissible_iff.mp h.1).2
  exact (clean_iff bytes z).mp ((unchanged_iff bytes).mp h.2)

end DeploymentAudit
