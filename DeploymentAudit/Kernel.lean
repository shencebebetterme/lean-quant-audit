import DeploymentAudit.Split

/-!
A schedule is any permutation of complete (activation, weight) lanes.
Pack the permuted lanes two at a time, with a possible unpaired tail.
The signed 16-bit saturation precedes activation zero-point compensation.
-/

namespace DeploymentAudit

abbrev Lane := Int × Int
abbrev Valid (lanes : List Lane) := ∀ l ∈ lanes, U8 l.1 ∧ S8 l.2

def sat (p : Int) := max (-32768) (min 32767 p)
def product (l : Lane) := l.1 * l.2

def terms : List Lane → List Int
  | [] => []
  | [a] => [product a]
  | a :: b :: rest => sat (product a + product b) :: terms rest

def exactDot (z : Int) (xs : List Lane) : Int :=
  (xs.map (fun l => (l.1-z) * l.2)).sum

def compensation (z : Int) (xs : List Lane) := -z * (xs.map Prod.snd).sum

def run (z : Int) (xs : List Lane) : Int :=
  (terms xs).sum + compensation z xs

private theorem upper {x y a b : Int} (hx : U8 x) (hy : U8 y)
    (ha : a ≤ 128) (hb : b ≤ 128) (hs : a + b ≤ 128) :
    x * a + y * b ≤ 32640 := by
  have left := Int.mul_le_mul_of_nonneg_left (Int.le_max_left a 0) hx.1
  have right := Int.mul_le_mul_of_nonneg_left (Int.le_max_left b 0) hy.1
  have l := Int.mul_le_mul_of_nonneg_right hx.2 (Int.le_max_right a 0)
  have r := Int.mul_le_mul_of_nonneg_right hy.2 (Int.le_max_right b 0)
  omega

theorem pair_ok {a b : Lane} (ha : U8 a.1 ∧ S8 a.2) (hb : U8 b.1 ∧ S8 b.2)
    (h : Bound a.2 b.2) :
    sat (product a + product b) = product a + product b := by
  have pos := upper (a := a.2) (b := b.2) ha.1 hb.1
    (by have := ha.2; unfold S8 at this; omega)
    (by have := hb.2; unfold S8 at this; omega) h.2
  have neg := upper (a := -a.2) (b := -b.2) ha.1 hb.1
    (by have := ha.2; unfold S8 at this; omega)
    (by have := hb.2; unfold S8 at this; omega) (by have := h.1; omega)
  simp only [Int.mul_neg] at neg
  unfold sat product
  omega

theorem test_pair (a b : Int) :
    sat (255*a + 255*b) = 255*a + 255*b ↔ Bound a b := by
  unfold sat Bound
  omega

theorem exact_unfold (z : Int) (xs : List Lane) :
    exactDot z xs = (xs.map product).sum + compensation z xs := by
  induction xs with
  | nil => simp [exactDot, compensation]
  | cons a xs ih =>
    simp only [exactDot, List.map_cons, List.sum_cons, compensation,
      Int.sub_mul, Int.mul_add, Int.neg_mul, product] at *
    omega

theorem exact_perm (z : Int) {xs ys : List Lane} (p : xs.Perm ys) :
    exactDot z xs = exactDot z ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [exactDot] at *; exact ih
  | swap => simp only [exactDot, List.map_cons, List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem terms_sum (xs : List Lane) (h : Valid xs) (clean : Clean (xs.map Prod.snd)) :
    (terms xs).sum = (xs.map product).sum := by
  induction xs using terms.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b xs ih =>
    have hc := List.pairwise_cons.mp clean
    have tail := (List.pairwise_cons.mp hc.2).2
    have ab := pair_ok (h a (by simp)) (h b (by simp)) (hc.1 b.2 (by simp))
    have vt : Valid xs := by
      intro l hl
      exact h l (by simp [hl])
    simp only [terms, List.sum_cons, List.map_cons, ab, ih vt tail, Int.add_assoc]

/-- Permuting a row can never change a clean column under this kernel. -/
theorem scheduled {xs ys : List Lane} (v : Valid xs) (c : Clean (xs.map Prod.snd))
    (p : ys.Perm xs) (z : Int) : run z ys = exactDot z xs := by
  have vy : Valid ys := fun a ha => v a (p.mem_iff.mp ha)
  have cy : Clean (ys.map Prod.snd) :=
    (p.symm.map Prod.snd).pairwise c (by intros; unfold Bound at *; omega)
  rw [← exact_perm z p, exact_unfold, run, terms_sum ys vy cy]

/-- Represent a witness by moving a failing pair to the first two lanes. -/
theorem expose {xs : List Int} (h : ¬ Clean xs) :
    ∃ a b rest, (a :: b :: rest).Perm xs ∧ ¬ Bound a b := by
  induction xs with
  | nil => exact False.elim (h .nil)
  | cons x xs ih =>
    by_cases first : ∀ b ∈ xs, Bound x b
    · obtain ⟨a, b, t, pt, bad⟩ := ih (fun clean => h (.cons first clean))
      exact ⟨a,b,x::t, ((List.Perm.cons a (.swap x b t)).trans
        (.swap x a (b::t))).trans (.cons x pt), bad⟩
    · apply Classical.byContradiction
      intro contra
      exact first fun b hb => Classical.byContradiction fun bad =>
        contra ⟨x, b, xs.erase b, .cons x (List.perm_cons_erase hb).symm, bad⟩

def spike (a b : Int) (tail : List Int) : List Lane :=
  (255,a) :: (255,b) :: tail.map (fun w => (0,w))

theorem zero_terms (xs : List Int) :
    (terms (xs.map (fun w => (0,w)))).sum = 0 := by
  match xs with
  | [] => rfl
  | [_] => simp [terms, product]
  | _::_::tl =>
    rw [List.map_cons, List.map_cons, terms, List.sum_cons, zero_terms tl]
    simp [product, sat]; decide

/-- This two-hot input works even with a nonzero activation zero point. -/
theorem spike_iff (a b z : Int) (tail : List Int) :
    run z (spike a b tail) = exactDot z (spike a b tail) ↔ Bound a b := by
  rw [run, exact_unfold]
  simp only [spike, terms, List.map_cons, List.sum_cons, zero_terms, product,
    List.map_map, Function.comp_def, Int.zero_mul, Int.add_zero, Int.add_left_inj]
  have zero : (tail.map fun _ => (0:Int)).sum = 0 := by
    induction tail <;> simp [*]
  simpa only [zero, Int.add_zero, Int.add_left_inj] using test_pair a b

theorem clean_iff {xs : List Int} (h : Bytes xs) (z : Int) :
    Clean xs ↔ ∀ l : List Lane, Valid l → (l.map Prod.snd).Perm xs →
      run z l = exactDot z l := by
  constructor
  · exact fun c l v p => scheduled v (p.symm.pairwise c
      (by intros; unfold Bound at *; omega)) (.refl _) z
  · intro correct
    apply Classical.byContradiction
    intro dirty
    obtain ⟨a,b,rest,p,bad⟩ := expose dirty
    have order : ((spike a b rest).map Prod.snd).Perm xs := by
      simpa [spike, Function.comp_def] using p
    have v : Valid (spike a b rest) := by
      intro l hl
      refine ⟨?_, h _ (order.mem_iff.mp (List.mem_map_of_mem hl))⟩
      simp only [spike, List.mem_cons, List.mem_map] at hl
      rcases hl with rfl|rfl|⟨w,_,rfl⟩ <;> simp [U8]
    exact bad ((spike_iff _ _ z _).mp (correct _ v order))

end DeploymentAudit
