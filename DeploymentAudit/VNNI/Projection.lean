import DeploymentAudit.VNNI.Registers

/-!
The logical order is indexed before padding. Each operand has its own
zero point. The cross term must count the lanes used for the two physical
sums. In particular, using logical K can bias *every* input row.
-/

namespace DeploymentAudit.VNNI

def blocks (k : Nat) := (k + 15) / 16
def padded (k : Nat) := 16 * blocks k

/-- Physical lane i loads logical row order[i]. -/
def pack (k : Nat) (order : List Nat) (z : Int) (x : List Int) :=
  order.map (fun i => x[i]?.getD 0) ++ List.replicate (padded k - k) z

theorem padding (k : Nat) : k ≤ padded k ∧ padded k < k + 16 := by
  unfold padded blocks
  omega

theorem pack_length {k : Nat} {order : List Nat} (hp : order.Perm (List.range k))
    (z : Int) (x : List Int) : (pack k order z x).length = padded k := by
  have len := hp.length_eq
  rw [List.length_range] at len
  have := padding k
  simp only [pack, List.length_append, List.length_map, List.length_replicate]
  omega

theorem joint {x w : List Int} {order : List Nat}
    (hp : order.Perm (List.range w.length)) (len : x.length = w.length) (a b : Int) :
    ((pack w.length order a x).zip (pack w.length order b w)).Perm
      (x.zip w ++ List.replicate (padded w.length - w.length) (a,b)) := by
  have identity : (List.range w.length).map (fun i => (x[i]?.getD 0, w[i]?.getD 0)) =
      x.zip w := by
    apply List.ext_getElem (by simp [len])
    intro i _ hi
    simp only [List.length_zip, len, Nat.min_self] at hi
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < x.length by omega)]
  unfold pack
  rw [List.zip_append (by simp), List.zip_replicate', List.zip_map']
  apply List.Perm.append_right
  rw [← identity]
  exact hp.map _

/-- The reference takes differences before multiplication. -/
def centered (a b : Int) (xs : List Lane) :=
  (xs.map fun p => (p.1 - a) * (p.2 - b)).sum

theorem centered_perm {xs ys : List Lane} (p : xs.Perm ys) (a b : Int) :
    centered a b xs = centered a b ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [centered] at *; exact ih
  | swap => simp only [centered, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem centered_tail (xs : List Lane) (a b : Int) (n : Nat) :
    centered a b (xs ++ List.replicate n (a,b)) = centered a b xs := by
  simp [centered]

theorem centered_expand (xs : List Lane) (a b : Int) :
    centered a b xs =
      raw xs + (-a) * (xs.map Prod.snd).sum + (-b) * (xs.map Prod.fst).sum +
        xs.length * a * b := by
  induction xs with
  | nil => simp [centered, raw]
  | cons x xs ih =>
    simp only [centered, raw, product, List.map_cons, List.sum_cons,
      List.length_cons, Int.natCast_succ] at *
    rw [ih]
    grind

def bias (a b : Int) (count width : Nat) : Int :=
  ((count : Int) - width) * a * b

def finish (acc : Word) (a b sx sw : Int) (count : Nat) : Word :=
  acc + BitVec.ofInt 32 (-a) * BitVec.ofInt 32 sw +
    BitVec.ofInt 32 (-b) * BitVec.ofInt 32 sx +
    BitVec.ofInt 32 count * BitVec.ofInt 32 a * BitVec.ofInt 32 b

theorem finish_raw {x w : List Int} {n : Nat} (lx : x.length = 16*n)
    (lw : w.length = 16*n) (a b : Int) (count : Nat) :
    finish (scan n false empty (x.zip w)).2.merge.sum a b x.sum w.sum count =
      BitVec.ofInt 32 (centered a b (x.zip w) + bias a b count (16*n)) := by
  have length : (x.zip w).length = 16*n := by simp [lx, lw]
  have zero : empty.merge.sum = 0#32 := rfl
  rw [scan_sum, zero, BitVec.zero_add, List.take_of_length_le (Nat.le_of_eq length), centered_expand,
      List.map_snd_zip (by omega), List.map_fst_zip (by omega), length]
  unfold finish
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  congr 1
  unfold bias
  grind

private theorem centered_bound {a b : Int} (ha : U8 a) (hb : S8 b)
    {xs : List Lane} (v : Valid xs) :
    (centered a b xs).natAbs ≤ xs.length * 65025 := by
  induction xs with
  | nil => simp [centered]
  | cons x xs ih =>
    have hx := v x (by simp)
    have rest := ih fun y hy => v y (by simp [hy])
    simp only [U8, S8] at ha hb hx
    have point : ((x.1 - a) * (x.2 - b)).natAbs ≤ 65025 := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (show (x.1 - a).natAbs ≤ 255 by omega)
        (show (x.2 - b).natAbs ≤ 255 by omega)
    rw [centered, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (xs.length * 65025)]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add point rest)

/-- The signed result is exact even with the wrong cross-term count,
    provided the count lies within the physical buffer. -/
theorem signed_bound {a b : Int} (ha : U8 a) (hb : S8 b)
    {xs : List Lane} (v : Valid xs) (size : xs.length ≤ 16384)
    {count : Nat} (limit : count ≤ padded xs.length) :
    Fits (centered a b xs + bias a b count (padded xs.length)) := by
  have hc := centered_bound ha hb v
  have h := padding xs.length
  have hz : (bias a b count (padded xs.length)).natAbs ≤ 16400 * 255 * 128 := by
    rw [bias, Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega)
      (by unfold U8 at ha; omega)) (by unfold S8 at hb; omega)
  unfold Fits
  omega

/-- Full dword reduction for any joint permutation, either zero point
    and any in-range compensation count. The final signed error is explicit. -/
theorem projection {x w : List Int} {order : List Nat} {a b : Int}
    (hp : order.Perm (List.range w.length)) (len : x.length = w.length)
    (hx : ∀ y ∈ x, U8 y) (hw : Bytes w) (ha : U8 a) (hb : S8 b)
    (size : w.length ≤ 16384) {count : Nat} (limit : count ≤ padded w.length) :
    let px := pack w.length order a x
    let pw := pack w.length order b w
    (finish (scan (blocks w.length) false empty (px.zip pw)).2.merge.sum
      a b px.sum pw.sum count).toInt =
        centered a b (x.zip w) + bias a b count (padded w.length) := by
  dsimp only
  rw [finish_raw (pack_length hp a x) (pack_length hp b w),
      centered_perm (joint hp len a b), centered_tail]
  have valid : Valid (x.zip w) := fun (u,v) h =>
    ⟨hx u (List.of_mem_zip h).1, hw v (List.of_mem_zip h).2⟩
  have length : (x.zip w).length = w.length := by simp [len]
  have fits := signed_bound ha hb valid (by omega) (count := count) (by rwa [length])
  rw [length] at fits
  exact BitVec.toInt_ofInt_eq_self (by decide) fits.1 fits.2

end DeploymentAudit.VNNI
