import DeploymentAudit.Certificate

/-!
The union of all nonzero residual row indices is the shortest common mask
for the chosen primary matrix. Other optimal primaries can have different masks.
-/

namespace DeploymentAudit

def unionMask (k : Nat) (columns : List (List Int)) : List Bool :=
  columns.foldr (fun col bits => List.zipWith (fun x b => x != 0 || b) col bits)
    (List.replicate k false)

variable {k : Nat} {cols : List (List Int)}

theorem mask_length (h : ∀ c ∈ cols, c.length = k) : (unionMask k cols).length = k := by
  induction cols with
  | nil => simp [unionMask]
  | cons c cols ih =>
    have tail := ih (by grind)
    simp only [unionMask, List.foldr_cons, List.length_zipWith] at *
    rw [tail, h c (by simp), Nat.min_self]

theorem mask_iff (h : ∀ c ∈ cols, c.length = k) {i : Nat} (hi : i < k) :
    (unionMask k cols)[i]? = some true ↔ ∃ c ∈ cols, ∃ a : Int, c[i]? = some a ∧ a ≠ 0 := by
  induction cols with
  | nil => simp [unionMask, hi]
  | cons c cols ih =>
    have htail : ∀ d ∈ cols, d.length = k := by grind
    have t := ih htail
    have ci : i < c.length := by rw [h c (by simp)]; exact hi
    have ti : i < (unionMask k cols).length := by rw [mask_length htail]; exact hi
    change (List.zipWith (fun x b => x != 0 || b) c (unionMask k cols))[i]? = some true ↔ _
    rw [List.getElem?_zipWith, List.getElem?_eq_getElem ci, List.getElem?_eq_getElem ti]
    rw [List.getElem?_eq_getElem ti] at t
    simp only [Option.some.injEq, Bool.or_eq_true, bne_iff_ne, List.mem_cons] at t ⊢
    constructor
    · rintro (hc | hc)
      · exact ⟨c, .inl rfl, c[i], List.getElem?_eq_getElem ci, hc⟩
      · obtain ⟨d, hd, a, ha⟩ := t.mp hc
        exact ⟨d, .inr hd, a, ha⟩
    · rintro ⟨d, hd, a, ha, han⟩
      rcases hd with rfl | hd
      · rw [List.getElem?_eq_getElem ci] at ha
        exact .inl (by rwa [Option.some.inj ha])
      · exact .inr (t.mpr ⟨d,hd,a,ha,han⟩)

theorem covers_of_get {bits : List Bool} {xs : List Int}
    (len : bits.length = xs.length)
    (incl : ∀ (i : Nat) (a : Int), xs[i]? = some a → a ≠ 0 → bits[i]? = some true) :
    covers bits xs = true := by
  induction bits generalizing xs with
  | nil => cases xs <;> simp_all [covers]
  | cons b bits ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      rw [covers, Bool.and_eq_true]
      constructor
      · by_cases hz : x = 0
        · simp [hz]
        · have := incl 0 x rfl hz
          simpa [hz] using this
      · exact ih (by simpa using len) fun i a hi hn => incl (i+1) a hi hn

theorem covered (h : ∀ c ∈ cols, c.length = k) {c : List Int} (hc : c ∈ cols) :
    covers (unionMask k cols) c = true := by
  apply covers_of_get ((mask_length h).trans (h c hc).symm)
  intro i a hi ha
  have ik : i < k := by
    rw [← h c hc]
    exact (List.getElem?_eq_some_iff.mp hi).choose
  exact (mask_iff h ik).mpr ⟨c, hc, a, hi, ha⟩

theorem expanded_keep {mask : List Bool} {short full : List Int}
    (h : expand mask short = some full) {i : Nat} {a : Int}
    (hi : full[i]? = some a) (ha : a ≠ 0) : mask[i]? = some true := by
  induction mask generalizing full short i with
  | nil => cases short <;> simp_all [expand]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [expand, Option.map_eq_some_iff] at h
      obtain ⟨xs, hx, rfl⟩ := h
      cases i with
      | zero => simp at hi; exact False.elim (ha hi.symm)
      | succ i => exact ih hx (i := i) hi
    | true =>
      cases short with
      | nil => simp [expand] at h
      | cons y ys =>
        simp only [expand, Option.map_eq_some_iff] at h
        obtain ⟨xs, hx, rfl⟩ := h
        cases i with
        | zero => rfl
        | succ i => exact ih hx (i := i) hi

theorem mask_minimal (h : ∀ c ∈ cols, c.length = k) {other : List Bool}
    (sufficient : ∀ c ∈ cols, ∃ short, expand other short = some c)
    {i : Nat} (inMask : (unionMask k cols)[i]? = some true) : other[i]? = some true := by
  have ik : i < k := by
    rw [← mask_length h]
    exact (List.getElem?_eq_some_iff.mp inMask).choose
  obtain ⟨c,hc,a,hi,ha⟩ := (mask_iff h ik).mp inMask
  obtain ⟨s,hs⟩ := sufficient c hc
  exact expanded_keep hs hi ha

end DeploymentAudit
