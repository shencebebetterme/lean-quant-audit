import DeploymentAudit.Kernel

/-!
The narrow instruction can change a pair before its contribution reaches
the accumulator. The addition and compensation words themselves are exact
under the extent guard, including any prefix of a widened reduction.
-/
namespace DeploymentAudit

def Fits (v : Int) := -2147483648 ≤ v ∧ v < 2147483648

abbrev Word := BitVec 32

def run32 (z : Int) (xs : List Lane) : Word :=
  ((terms xs).map (BitVec.ofInt 32)).sum +
    BitVec.ofInt 32 (-z) * ((xs.map Prod.snd).map (BitVec.ofInt 32)).sum

theorem word_sum (xs : List Int) :
    (xs.map (BitVec.ofInt 32)).sum = BitVec.ofInt 32 xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, BitVec.ofInt_add, ih]

theorem word_run (z : Int) (xs : List Lane) : run32 z xs = BitVec.ofInt 32 (run z xs) := by
  rw [run32, word_sum, word_sum, run, compensation, BitVec.ofInt_add, BitVec.ofInt_mul]

theorem product_bound {a : Lane} (ha : U8 a.1 ∧ S8 a.2) :
    (product a).natAbs ≤ 32640 := by
  unfold product
  rw [Int.natAbs_mul]
  unfold U8 S8 at ha
  exact Nat.mul_le_mul (show a.1.natAbs ≤ 255 by omega) (show a.2.natAbs ≤ 128 by omega)

theorem narrow_bound {xs : List Lane} (v : Valid xs) :
    (terms xs).length ≤ xs.length ∧ ∀ t ∈ terms xs, -32768 ≤ t ∧ t ≤ 32767 := by
  induction xs using terms.induct with
  | case1 => simp [terms]
  | case2 a =>
    have := product_bound (v a (by simp))
    simp only [terms, List.mem_singleton]
    refine ⟨by simp, ?_⟩
    intro t ht
    omega
  | case3 a b xs ih =>
    obtain ⟨len, bound⟩ := ih fun t ht => v t (by simp [ht])
    rw [terms]
    constructor
    · simp only [List.length_cons]
      omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · unfold sat
        omega
      · exact bound t ht

private theorem sum_limit {xs : List Int} (m : Nat) (h : ∀ x ∈ xs, x.natAbs ≤ m) :
    xs.sum.natAbs ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := Int.natAbs_add_le x xs.sum
    have hx := h x (by simp)
    have hxs := ih fun t ht => h t (by simp [ht])
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem partial_fits {xs : List Lane} {z : Int} (v : Valid xs) (k : xs.length ≤ 16384)
    (hz : U8 z) {pre rest : List Int} (p : (pre ++ rest).Perm (terms xs)) :
    Fits pre.sum ∧ Fits (compensation z xs) ∧ Fits (pre.sum + compensation z xs) := by
  obtain ⟨tl, bound⟩ := narrow_bound v
  have pl := p.length_eq
  rw [List.length_append] at pl
  have pres := sum_limit (xs := pre) 32768 fun x hx => by
    have := bound x (p.mem_iff.mp (List.mem_append.mpr (.inl hx)))
    omega
  have ws := sum_limit (xs := xs.map Prod.snd) 128 fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have := (v x hx).2
    unfold S8 at this
    omega
  rw [List.length_map] at ws
  have off : (compensation z xs).natAbs ≤ 534773760 := by
    rw [compensation, Int.natAbs_mul, Int.natAbs_neg]
    exact Nat.mul_le_mul (show z.natAbs ≤ 255 by unfold U8 at hz; omega)
      (show (xs.map Prod.snd).sum.natAbs ≤ 2097152 by omega)
  unfold Fits
  omega

theorem run32_exact {xs : List Lane} {z : Int} (v : Valid xs) (k : xs.length ≤ 16384)
    (hz : U8 z) : (run32 z xs).toInt = run z xs := by
  have h := (partial_fits v k hz (pre := terms xs) (rest := []) (by simp)).2.2
  rw [word_run]
  exact BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

theorem exact_fits {xs : List Lane} {z : Int} (v : Valid xs) (k : xs.length ≤ 16384)
    (hz : U8 z) : Fits (exactDot z xs) := by
  have bound := sum_limit (xs := xs.map fun a => (a.1 - z) * a.2) 32640 fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h := v a ha
    unfold U8 S8 at h
    unfold U8 at hz
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (show (a.1 - z).natAbs ≤ 255 by omega)
      (show a.2.natAbs ≤ 128 by omega)
  rw [List.length_map] at bound
  unfold Fits exactDot
  omega

end DeploymentAudit
