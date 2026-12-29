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

private theorem pull {xs : List Int} {i : Nat} {a : Int} (h : xs[i]? = some a) :
    (a :: xs.eraseIdx i).Perm xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons b xs ih =>
    cases i with
    | zero => simp at h; rw [h]; exact .refl _
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      change (a :: b :: xs.eraseIdx i).Perm _
      exact (List.Perm.swap b a _).trans (.cons b (ih h))

/-- Place the selected slots first. The remaining slots retain their order. -/
def lanes (w : Witness) (xs : List Int) : List Lane :=
  spike w.a w.b ((xs.eraseIdx w.j).eraseIdx w.i)

/-- The exact signed error on the concrete two-hot input survives both
zero-point compensation and the 32-bit accumulator. -/
theorem effect {w : Witness} {xs : List Int} (ok : w.check xs = true)
    {z : Int} (hz : U8 z) :
    Valid (w.lanes xs) ∧ ((w.lanes xs).map Prod.snd).Perm xs ∧
    (run32 z (w.lanes xs)).toInt - exactDot z (w.lanes xs) = w.narrow - w.wide ∧
    w.narrow ≠ w.wide := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨adm,ij,hi,hj,wide,narrow,diff⟩ := ok
  obtain ⟨⟨_,k⟩,bytes⟩ := admissible_iff.mp adm
  let rest := (xs.eraseIdx w.j).eraseIdx w.i
  have p : (w.a :: rest).Perm (xs.eraseIdx w.j) :=
    pull ((List.getElem?_eraseIdx_of_lt ij).trans hi)
  have two : (w.a :: w.b :: rest).Perm xs :=
    (List.Perm.swap w.b w.a rest).trans ((List.Perm.cons w.b p).trans (pull hj))
  have order : ((w.lanes xs).map Prod.snd).Perm xs := by
    simpa [lanes, spike, rest, Function.comp_def] using two
  have v : Valid (w.lanes xs) := by
    intro l hl
    refine ⟨?_, bytes _ (order.mem_iff.mp (List.mem_map_of_mem hl))⟩
    simp only [lanes, spike, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl|rfl|⟨y,_,rfl⟩ <;> simp [U8]
  have length : (w.lanes xs).length ≤ 16384 := by
    have := order.length_eq
    rw [List.length_map] at this
    omega
  refine ⟨v,order,?_,diff.symm⟩
  rw [run32_exact v length hz, run, exact_unfold]
  have zero : (rest.map fun _ => (0:Int)).sum = 0 := by
    induction rest <;> simp [*]
  rw [narrow, wide]
  simp only [lanes, spike, terms, List.map_cons, List.sum_cons, zero_terms, product,
    List.map_map, Function.comp_def, Int.zero_mul, Int.add_zero]
  unfold rest at zero
  rw [zero]
  omega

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

theorem cleanCheck_word {xs : List Int} (h : cleanCheck xs = true) {z : Int} (hz : U8 z)
    {l : List Lane} (v : Valid l) (p : (l.map Prod.snd).Perm xs) :
    (run32 z l).toInt = exactDot z l := by
  have len := p.length_eq
  rw [List.length_map] at len
  have bound := (admissible_iff.mp (Bool.and_eq_true_iff.mp h).1).1.2
  rw [run32_exact v (by omega) hz, cleanCheck_sound h z l v p]

def AllSchedules (columns : List (List Int)) : Prop :=
  ∀ xs ∈ columns, ∀ z, U8 z → ∀ l : List Lane, Valid l → (l.map Prod.snd).Perm xs →
    (run32 z l).toInt = exactDot z l

theorem allSchedules {cols : List (List Int)} (h : cols.all cleanCheck = true) :
    AllSchedules cols := by
  intro xs hx _ hz _ v p
  exact cleanCheck_word (List.all_eq_true.mp h xs hx) hz v p

end DeploymentAudit
