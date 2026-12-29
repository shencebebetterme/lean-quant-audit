import DeploymentAudit.Word

/-!
A physical second projection uses a Gather on the K axis. A bit in the
shared mask keeps the activation and that row of every residual column.
The verifier checks the compressed operands, including their exact length.
-/

namespace DeploymentAudit

def gather : List Bool → List Int → List Int
  | true :: bs, a :: xs => a :: gather bs xs
  | false :: bs, _ :: xs => gather bs xs
  | _, _ => []

def expand : List Bool → List Int → Option (List Int)
  | [], [] => some []
  | false :: bs, ys => (expand bs ys).map (0 :: ·)
  | true :: bs, a :: ys => (expand bs ys).map (a :: ·)
  | _, _ => none

/-- Mask entries must align with the original rows. A skipped entry must
have zero residual. Masks may keep redundant zero rows. -/
def covers : List Bool → List Int → Bool
  | [], [] => true
  | b :: bs, x :: xs => (b || x == 0) && covers bs xs
  | _, _ => false

theorem expand_gather {mask : List Bool} {ys : List Int} (h : covers mask ys = true) :
    expand mask (gather mask ys) = some ys := by
  induction mask generalizing ys with
  | nil => cases ys <;> simp_all [covers, gather, expand]
  | cons b bs ih =>
    cases ys with
    | nil => simp [covers] at h
    | cons y ys =>
      cases b <;> simp [covers] at h
      · rw [h.1, gather, expand, ih h.2]
        rfl
      · rw [gather, expand, ih h]
        rfl

theorem expand_info {mask : List Bool} {short full : List Int}
    (h : expand mask short = some full) :
    mask.length = full.length ∧ short.Sublist full := by
  induction mask generalizing short full with
  | nil =>
    cases short <;> simp [expand] at h
    subst full
    simp
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [expand, Option.map_eq_some_iff] at h
      obtain ⟨xs, hxs, rfl⟩ := h
      exact ⟨congrArg Nat.succ (ih hxs).1, .cons 0 (ih hxs).2⟩
    | true =>
      cases short with
      | nil => simp [expand] at h
      | cons y ys =>
        simp only [expand, Option.map_eq_some_iff] at h
        obtain ⟨xs, hxs, rfl⟩ := h
        exact ⟨congrArg Nat.succ (ih hxs).1, .cons_cons y (ih hxs).2⟩

theorem gather_sub (mask : List Bool) (xs : List Int) : (gather mask xs).Sublist xs := by
  induction mask generalizing xs with
  | nil => simp [gather]
  | cons b bs ih =>
    cases xs with
    | nil => simp [gather]
    | cons x xs =>
      cases b
      · exact .cons _ (ih _)
      · exact .cons_cons _ (ih _)

theorem sparse_dot {mask : List Bool} {short full : List Int}
    (h : expand mask short = some full) (z : Int)
    (x : List Int) (len : x.length = full.length) :
    (gather mask x).length = short.length ∧
    exactDot z ((gather mask x).zip short) = exactDot z (x.zip full) := by
  induction mask generalizing short full x with
  | nil =>
    cases short <;> simp [expand] at h
    subst full
    simp [gather]
  | cons b bs ih =>
    cases x with
    | nil => have := (expand_info h).1; simp at len this; omega
    | cons a x =>
      cases b with
      | false =>
        simp only [expand, Option.map_eq_some_iff] at h
        obtain ⟨ys, hys, rfl⟩ := h
        have ih' := ih hys x (by simpa using len)
        simpa [gather, exactDot] using ih'
      | true =>
        cases short with
        | nil => simp [expand] at h
        | cons y ys =>
          simp only [expand, Option.map_eq_some_iff] at h
          obtain ⟨rest, hs, rfl⟩ := h
          have ih' := ih hs x (by simpa using len)
          simpa [gather, exactDot] using ih'

theorem split_dot (xs ws : List Int) (z : Int) :
    exactDot z (xs.zip (mainWeights ws)) + exactDot z (xs.zip (correction ws)) =
      exactDot z (xs.zip ws) := by
  have aux (ls : List Lane) (f : Int → Int) :
      exactDot z (ls.map (Prod.map id f)) +
        exactDot z (ls.map (Prod.map id (fun w => w - f w))) = exactDot z ls := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [exactDot, List.map_cons, List.sum_cons, Prod.map, id, Int.mul_sub] at *
      omega
  rw [mainWeights, correction, List.zip_map_right, List.zip_map_right]
  exact aux _ _

/-- One ordered site-column with the original and both stored operands.
    The mask is shared across columns by the file adapter. -/
structure Column where
  source : List Int
  primary : List Int
  mask : List Bool
  residual : List Int
  deriving Repr, DecidableEq

def admissible (xs : List Int) : Bool :=
  decide (0 < xs.length ∧ xs.length ≤ 16384) && xs.all fun x => decide (S8 x)

theorem admissible_iff {xs : List Int} :
    admissible xs = true ↔ (0 < xs.length ∧ xs.length ≤ 16384) ∧ Bytes xs := by
  simp [admissible, Bytes, List.all_eq_true]

namespace Column

def check (c : Column) : Bool :=
  admissible c.source && c.primary == mainWeights c.source &&
    expand c.mask c.residual == some (correction c.source)

def repair (ws : List Int) (mask : List Bool) : Column :=
  ⟨ws, mainWeights ws, mask, gather mask (correction ws)⟩

theorem repair_accepted {ws : List Int} {mask : List Bool} (hw : admissible ws = true)
    (hm : covers mask (correction ws) = true) : (repair ws mask).check = true := by
  simp [check, repair, hw, expand_gather hm]

variable {c : Column}

theorem accepted (ok : c.check = true) :
    admissible c.source = true ∧ c.primary = mainWeights c.source ∧
      expand c.mask c.residual = some (correction c.source) := by
  simpa only [check, Bool.and_eq_true, beq_iff_eq, and_assoc] using ok

theorem clean_passes (ok : c.check = true) :
    Bytes c.primary ∧ Clean c.primary ∧ Bytes c.residual ∧ Clean c.residual := by
  obtain ⟨src, p, r⟩ := accepted ok
  have bytes := (admissible_iff.mp src).2
  rw [p]
  have sub := (expand_info r).2
  exact ⟨main_bytes bytes, main_clean _, fun y hy => correction_bytes bytes y (sub.subset hy),
    List.Pairwise.sublist sub (correction_clean bytes)⟩

theorem minimum (ok : c.check = true) {other : List Int} (length : c.source.length = other.length)
    (clean : Clean other) :
    distance c.source c.primary = mass c.source ∧
    distance c.source c.primary ≤ distance c.source other := by
  obtain ⟨src, p, _⟩ := accepted ok
  rw [p, attained]
  exact ⟨rfl, optimal (admissible_iff.mp src).2 clean length⟩

theorem valid_zip {xs ws : List Int} (h : ∀ a ∈ xs, U8 a) (hw : Bytes ws) :
    Valid (xs.zip ws) := by
  rintro ⟨a,w⟩ ha
  have := List.of_mem_zip ha
  exact ⟨h a this.1, hw w this.2⟩

/-- Both passes may choose unrelated pairings. The result includes the
    final Int32 add and matches the mathematical centered dot product. -/
theorem correct (ok : c.check = true) {x : List Int} (bytes : ∀ a ∈ x, U8 a)
    (len : x.length = c.source.length) {z : Int} (hz : U8 z)
    {p q : List Lane} (hp : p.Perm (x.zip c.primary))
    (hq : q.Perm ((gather c.mask x).zip c.residual)) :
    (run32 z p + run32 z q).toInt = exactDot z (x.zip c.source) := by
  obtain ⟨src, primary, residual⟩ := accepted ok
  obtain ⟨bw, cw, br, cr⟩ := clean_passes ok
  obtain ⟨⟨_, k⟩, h⟩ := admissible_iff.mp src
  have wp := valid_zip bytes bw
  have wq := valid_zip (fun a ha => bytes a ((gather_sub c.mask x).subset ha)) br
  have lp : x.length = c.primary.length := by simp [primary, mainWeights, len]
  obtain ⟨lq, eq⟩ := sparse_dot residual z x (by simp [len, correction])
  have e₁ := scheduled wp (by rwa [List.map_snd_zip (Nat.le_of_eq lp.symm)]) hp z
  have e₂ := scheduled wq (by rwa [List.map_snd_zip (Nat.le_of_eq lq.symm)]) hq z
  have fit := exact_fits (valid_zip bytes h) (by rw [List.length_zip, len]; omega) hz
  rw [word_run, word_run, ← BitVec.ofInt_add, e₁, e₂, eq, primary, split_dot]
  exact BitVec.toInt_ofInt_eq_self (by decide) fit.1 fit.2

end Column

end DeploymentAudit
