import Std

/-!
Count an output column's two largest nonnegative magnitudes with multiplicity.
Clipping at 64 always works. If the runner-up is small, the largest coefficient
can keep more of its original magnitude. The resulting rule minimizes the sum
of absolute corrections among all main weights safe under arbitrary pairing.
-/

namespace DeploymentAudit

namespace Magnitudes

structure Peaks where
  high : Nat
  second : Nat
  deriving Repr, DecidableEq

def insert (x : Nat) (t : Peaks) : Peaks :=
  ⟨max x t.high, max t.second (min x t.high)⟩

def peaks (xs : List Nat) : Peaks := xs.foldr insert ⟨0, 0⟩

@[simp] theorem peaks_cons (x : Nat) (xs : List Nat) :
    peaks (x :: xs) = insert x (peaks xs) := rfl

theorem perm {xs ys : List Nat} (p : xs.Perm ys) : peaks xs = peaks ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y xs =>
    simp only [peaks_cons, insert, Peaks.mk.injEq]
    constructor <;> omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem ordered (xs : List Nat) : (peaks xs).second ≤ (peaks xs).high := by
  induction xs with
  | nil => decide
  | cons x xs ih => simp only [peaks_cons, insert]; omega

theorem reaches {xs : List Nat} (h : 0 < (peaks xs).high) : (peaks xs).high ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [peaks_cons, insert, List.mem_cons] at h ⊢
    by_cases high : (peaks xs).high ≤ x
    · exact .inl (Nat.max_eq_left high)
    · rw [Nat.max_eq_right (by omega)]
      exact .inr (ih (by omega))

theorem bound {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ (peaks xs).high := by
  rw [perm (List.perm_cons_erase hx), peaks_cons]
  exact Nat.le_max_left ..

theorem runner_up (xs : List Nat) :
    xs.Pairwise (fun x y => min x y ≤ (peaks xs).second) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.pairwise_cons, peaks_cons, insert]
    constructor
    · intro y h
      have := bound h
      omega
    · exact ih.imp (by intro a b h; omega)

def cap (xs : List Nat) : Nat := max 64 (128 - (peaks xs).second)

theorem safe (xs : List Nat) :
    xs.Pairwise (fun x y => min x (cap xs) + min y (cap xs) ≤ 128) := by
  apply (runner_up xs).imp
  intro x y h
  unfold cap
  omega

variable {α : Type}

theorem sum_perm {xs ys : List α} (p : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem sum_le {xs : List α} {f g : α → Nat} (le : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (le x (by simp)) (ih (by grind))

/-- To keep more than the cap on one entry a competitor has to sacrifice at
least that much on another entry. A third entry can never escape our cap. -/
theorem max_kept (xs : List α) (d t : α → Nat)
    (width : ∀ x ∈ xs, d x ≤ 128) (kept : ∀ x ∈ xs, t x ≤ d x)
    (safeT : xs.Pairwise (fun x y => t x + t y ≤ 128)) :
    (xs.map t).sum ≤ (xs.map (fun x => min (d x) (cap (xs.map d)))).sum := by
  classical
  by_cases ok : ∀ x ∈ xs, t x ≤ cap (xs.map d)
  · exact sum_le fun x hx => Nat.le_min.mpr ⟨kept x hx, ok x hx⟩
  obtain ⟨x, hx, excess⟩ : ∃ x ∈ xs, cap (xs.map d) < t x := by
    apply Classical.byContradiction
    intro h
    exact ok fun x hx => Nat.le_of_not_gt fun a => h ⟨x, hx, a⟩
  let tail := xs.erase x
  have px : xs.Perm (x :: tail) := List.perm_cons_erase hx
  have pairs := (List.pairwise_cons.mp (px.pairwise safeT (by intros; omega))).1
  have sec : (peaks (xs.map d)).second ≤ (peaks (tail.map d)).high := by
    rw [perm (px.map d), List.map_cons, peaks_cons]
    have := ordered (tail.map d)
    simp only [insert]
    omega
  have tx := kept x hx
  have dx := width x hx
  unfold cap at excess ⊢
  obtain ⟨y, hy, dmax⟩ := List.mem_map.mp (reaches (xs := tail.map d) (by omega))
  have py := List.perm_cons_erase hy
  have pxy : xs.Perm (x :: y :: tail.erase y) := px.trans (.cons x py)
  rw [sum_perm pxy, sum_perm pxy]
  simp only [List.map_cons, List.sum_cons]
  have rest : ∀ z ∈ tail.erase y, t z ≤ min (d z) (max 64 (128 - (peaks (xs.map d)).second)) := by
    intro z hz
    have mem := py.mem_iff.mpr (List.mem_cons_of_mem y hz)
    have h₁ := pairs z mem
    have h₂ := kept z (px.mem_iff.mpr (List.mem_cons_of_mem x mem))
    omega
  have sumRest := sum_le (g := fun z => min (d z) (max 64 (128 - (peaks (xs.map d)).second))) rest
  have := pairs y hy
  omega

end Magnitudes
end DeploymentAudit
