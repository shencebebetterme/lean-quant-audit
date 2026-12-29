import DeploymentAudit.Optimal

/-! A schedule-independent split for one K-column of signed weights. -/

namespace DeploymentAudit
open Magnitudes

def U8 (x : Int) : Prop := 0 ≤ x ∧ x ≤ 255
def S8 (x : Int) : Prop := -128 ≤ x ∧ x ≤ 127
def Bound (a b : Int) : Prop := -128 ≤ a+b ∧ a+b ≤ 128

instance (x : Int) : Decidable (U8 x) := by unfold U8; infer_instance
instance (x : Int) : Decidable (S8 x) := by unfold S8; infer_instance
instance (a b : Int) : Decidable (Bound a b) := by unfold Bound; infer_instance

abbrev Bytes (xs : List Int) := ∀ x ∈ xs, S8 x
abbrev Clean (xs : List Int) := xs.Pairwise Bound

def pos (x : Int) := x.toNat
def neg (x : Int) := (-x).toNat

structure Limits where
  upper : Nat
  lower : Nat
  deriving Repr, DecidableEq

def limits (xs : List Int) : Limits :=
  ⟨cap (xs.map pos), cap (xs.map neg)⟩

def clip (c : Limits) (x : Int) : Int :=
  (↑(min (pos x) c.upper) : Int) - ↑(min (neg x) c.lower)

def mainWeights (xs : List Int) := xs.map (clip (limits xs))
def correction (xs : List Int) :=
  let c := limits xs
  xs.map fun x => x - clip c x

theorem clip_byte {x : Int} (h : S8 x) (c : Limits) : S8 (clip c x) := by
  unfold S8 clip pos neg at *
  omega

theorem delta_small {x : Int} (h : S8 x) (xs : List Int) :
    -64 ≤ x - clip (limits xs) x ∧ x - clip (limits xs) x ≤ 64 := by
  unfold S8 clip limits cap pos neg at *
  simp only
  omega

theorem main_bytes {xs : List Int} (h : Bytes xs) : Bytes (mainWeights xs) := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact clip_byte (h w hw) _

theorem small {xs : List Int} (h : Bytes xs) :
    ∀ y ∈ correction xs, -64 ≤ y ∧ y ≤ 64 := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact delta_small (h w hw) _

theorem correction_bytes {xs : List Int} (h : Bytes xs) : Bytes (correction xs) := by
  intro x hx
  have := small h x hx
  unfold S8
  omega

theorem correction_clean {xs : List Int} (h : Bytes xs) : Clean (correction xs) := by
  have good := small h
  have any : (correction xs).Pairwise (fun _ _ => True) := List.pairwise_of_forall (by simp)
  apply any.imp_of_mem
  intro a b ha hb _
  have := good a ha
  have := good b hb
  unfold Bound
  omega

theorem main_clean (xs : List Int) : Clean (mainWeights xs) := by
  have p := List.pairwise_map.mp (safe (xs.map pos))
  have n := List.pairwise_map.mp (safe (xs.map neg))
  unfold mainWeights Clean
  apply List.pairwise_map.mpr
  have both := List.pairwise_and_iff.mpr ⟨p,n⟩
  apply both.imp
  intro a b h
  simp only [Bound, clip, limits]
  omega

/-- L1 distance between two aligned columns. Use only with equal lengths. -/
def distance (xs ys : List Int) : Nat :=
  ((xs.zip ys).map (fun ab => (ab.1 - ab.2).natAbs)).sum

def mass (xs : List Int) : Nat := ((correction xs).map Int.natAbs).sum

private theorem sum_two {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map f).sum + (xs.map g).sum = (xs.map fun a => f a + g a).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons] at *; omega

/-- Truncating a competing primary coefficient to the original sign and
magnitude cannot increase either the positive or negative paired magnitude. -/
private def keep (s : Int → Nat) (e : Int × Int) := min (s e.1) (s e.2)

private theorem kept_le (p : List (Int × Int)) (h : Bytes (p.map Prod.fst))
    (c : Clean (p.map Prod.snd)) (s : Int → Nat)
    (sign : s = pos ∨ s = neg) :
    (p.map (keep s)).sum ≤
      (p.map (fun e => min (s e.1) (cap ((p.map Prod.fst).map s)))).sum := by
  let d : Int × Int → Nat := fun e => s e.1
  have bound : ∀ e ∈ p, S8 e.1 := fun e he => h e.1 (List.mem_map_of_mem he)
  have width : ∀ e ∈ p, d e ≤ 128 := by
    intro e he
    have := bound e he
    rcases sign with rfl|rfl <;> simp only [d, S8, pos, neg] at * <;> omega
  have safeT : p.Pairwise (fun a b => keep s a + keep s b ≤ 128) := by
    apply (List.pairwise_map.mp c).imp_of_mem
    intro a b ha hb r
    have := bound a ha
    have := bound b hb
    rcases sign with rfl|rfl <;> simp only [keep, Bound, S8, pos, neg] at * <;> omega
  rw [List.map_map]
  exact max_kept p d _ width (fun _ _ => Nat.min_le_left ..) safeT

private theorem opt_zip (p : List (Int × Int)) (h : Bytes (p.map Prod.fst))
    (c : Clean (p.map Prod.snd)) :
    mass (p.map Prod.fst) ≤ (p.map fun e => (e.1 - e.2).natAbs).sum := by
  let xs := p.map Prod.fst
  let reduced := fun e : Int × Int => (e.1 - clip (limits xs) e.1).natAbs
  let original := fun e : Int × Int => e.1.natAbs
  let gap := fun e : Int × Int => (e.1 - e.2).natAbs
  have eq : (p.map reduced).sum +
      (p.map (fun e => min (pos e.1) (limits xs).upper)).sum +
      (p.map (fun e => min (neg e.1) (limits xs).lower)).sum = (p.map original).sum := by
    rw [sum_two, sum_two]
    congr 1
    apply List.map_congr_left
    intro e _
    simp only [reduced, original, clip, pos, neg]
    omega
  have le : (p.map original).sum ≤
      (p.map gap).sum + (p.map (keep pos)).sum + (p.map (keep neg)).sum := by
    rw [sum_two, sum_two]
    apply sum_le
    intro e _
    simp only [original, gap, keep, pos, neg]
    omega
  have p₁ := kept_le p h c pos (.inl rfl)
  have n₁ := kept_le p h c neg (.inr rfl)
  have objective : mass xs = (p.map reduced).sum := by
    simp only [mass, correction, xs, List.map_map, Function.comp_def, reduced]
  change mass xs ≤ (p.map gap).sum
  rw [objective]
  simp only [limits, xs] at eq
  omega

/-- The sum of absolute residual coefficients is minimal, even against
competitors with arbitrary integer primary weights satisfying the pair bound. -/
theorem optimal {xs ys : List Int} (h : Bytes xs) (ok : Clean ys)
    (hl : xs.length = ys.length) : mass xs ≤ distance xs ys := by
  have equ := List.map_fst_zip (Nat.le_of_eq hl)
  have eqv := List.map_snd_zip (Nat.le_of_eq hl.symm)
  have res := opt_zip (xs.zip ys) (by rwa [equ]) (by rwa [eqv])
  rwa [equ] at res

theorem distance_self (xs : List Int) : distance xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [distance] at ih ⊢; exact ih

theorem attained (xs : List Int) : distance xs (mainWeights xs) = mass xs := by
  have helper (ys : List Int) (f : Int → Int) :
      distance ys (ys.map f) =
        (ys.map fun x => (x - f x).natAbs).sum := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp [distance] at ih ⊢; exact ih
  rw [mainWeights, helper]
  simp [mass, correction, Function.comp_def]

theorem zero_distance {xs ys : List Int} (hl : xs.length = ys.length)
    (hz : distance xs ys = 0) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      change (a-b).natAbs + distance xs ys = 0 at hz
      rw [show a = b by omega, ih hl (by omega)]

theorem unchanged_iff {xs : List Int} (h : Bytes xs) :
    mainWeights xs = xs ↔ Clean xs := by
  constructor
  · intro he
    simpa only [he] using main_clean xs
  · intro c
    have hm := optimal h c rfl
    rw [distance_self] at hm
    exact (zero_distance (by simp [mainWeights]) ((attained xs).trans (by omega))).symm

end DeploymentAudit
