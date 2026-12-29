import DeploymentAudit.Mask

/-!
An independent projection fan-out. Projection names are output wires.
The file adapter transposes a K×N matrix into N columns of K signed bytes.
All equalities here are on the normalized operands, including wire names.
-/
namespace DeploymentAudit

structure Source where
  name : String
  input : String
  zero : Int
  k : Nat
  columns : List (List Int)
  deriving Repr, DecidableEq

structure Passes where
  primary : List Int
  residual : List Int
  deriving Repr, DecidableEq

structure Target where
  name : String
  input : String
  zero : Int
  mask : List Bool
  passes : List Passes
  deriving Repr, DecidableEq

namespace Source

def valid (s : Source) : Bool :=
  decide (s.name ≠ "" ∧ s.input ≠ "" ∧ U8 s.zero ∧ s.columns ≠ []) &&
    s.columns.all (fun c => c.length == s.k && admissible c)

def mask (s : Source) : List Bool := unionMask s.k (s.columns.map correction)

def repair (s : Source) : Target :=
  let delta := s.columns.map correction
  let keep := unionMask s.k delta
  ⟨s.name, s.input, s.zero, keep,
   (s.columns.zip delta).map fun (x,r) => ⟨mainWeights x, gather keep r⟩⟩

def cost (s : Source) : Nat := (s.columns.map mass).sum

def single (s : Source) : Bool := s.columns.all fun c => mainWeights c == c

theorem valid_col {s : Source} (h : s.valid = true) (c : List Int) (hc : c ∈ s.columns) :
    c.length = s.k ∧ admissible c = true := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2 c hc

theorem zero_ok {s : Source} (h : s.valid = true) : U8 s.zero := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.2.1

theorem width {s : Source} (h : s.valid = true) :
    ∀ c ∈ s.columns.map correction, c.length = s.k := by
  intro c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  simpa only [correction, List.length_map] using (valid_col h x hx).1

theorem repair_cols (s : Source) :
    s.repair.passes = s.columns.map (fun x => ⟨mainWeights x, gather s.mask (correction x)⟩) := by
  simp only [repair, mask, List.zip_map_right, List.map_map, Function.comp_def, Prod.map, id]
  have same (xs : List (List Int)) : xs.zip xs = xs.map fun x => (x,x) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [same, List.map_map]
  rfl

/-- The column-only risk verdict is exact for all possible schedules, even
if the input file contains no calibration data. -/
theorem single_iff {s : Source} (h : s.valid = true) :
    s.single = true ↔ ∀ c ∈ s.columns, ∀ l : List Lane,
      Valid l → (l.map Prod.snd).Perm c → run s.zero l = exactDot s.zero l := by
  simp only [single, List.all_eq_true, beq_iff_eq]
  have iff (c : List Int) (hc : c ∈ s.columns) :=
    let b := (admissible_iff.mp (valid_col h c hc).2).2
    (unchanged_iff b).trans (clean_iff b s.zero)
  exact ⟨fun ok c hc => (iff c hc).mp (ok c hc), fun ok c hc => (iff c hc).mpr (ok c hc)⟩

end Source

/-- The producer may run outside Lean. The verifier recomputes the entire
canonical target, closing over every stored coefficient and every input wire. -/
def planOK (sources : List Source) : Bool :=
  decide (sources ≠ [] ∧ (sources.map Source.name).Nodup) &&
    sources.all (fun s => s.valid && !((sources.map Source.name).contains s.input) &&
      sources.all (fun t => s.input != t.input || s.k == t.k))

theorem plan_valid {ss : List Source} (ok : planOK ss = true)
    {s : Source} (hs : s ∈ ss) : s.valid = true := by
  simp only [planOK, Bool.and_eq_true, List.all_eq_true] at ok
  exact (ok.2 s hs).1.1

theorem input_width {ss : List Source} (ok : planOK ss = true)
    {s t : Source} (hs : s ∈ ss) (ht : t ∈ ss) (wire : s.input = t.input) : s.k = t.k := by
  simp only [planOK, Bool.and_eq_true, List.all_eq_true] at ok
  simpa [wire] using (ok.2 s hs).2 t ht

def planCost (sources : List Source) : Nat := (sources.map Source.cost).sum

def verify (sources : List Source) (targets : List Target) (cost : Nat) : Bool :=
  planOK sources && decide (targets = sources.map Source.repair) && cost == planCost sources

theorem verify_repair {sources : List Source} (ok : planOK sources = true) :
    verify sources (sources.map Source.repair) (planCost sources) = true := by
  simp [verify, ok]

def exactColumn (w : List Int) (t : Target) (p : Passes) : Prop :=
  let c : Column := ⟨w, p.primary, t.mask, p.residual⟩
  c.check = true ∧
  (∀ x : List Int, (∀ a ∈ x, U8 a) → x.length = w.length →
    ∀ a b : List Lane, a.Perm (x.zip p.primary) →
      b.Perm ((gather t.mask x).zip p.residual) →
      (run32 t.zero a + run32 t.zero b).toInt = exactDot t.zero (x.zip w)) ∧
  distance w p.primary = mass w ∧
  (∀ y : List Int, w.length = y.length → Clean y → mass w ≤ distance w y)

def compliant (s : Source) (t : Target) : Prop :=
  s.valid = true ∧ s.name = t.name ∧ s.input = t.input ∧ s.zero = t.zero ∧
  t.mask.length = s.k ∧ t.passes.length = s.columns.length ∧
  (∀ (j : Nat) (w : List Int), s.columns[j]? = some w →
    ∃ p, t.passes[j]? = some p ∧ exactColumn w t p) ∧
  (∀ other : List Bool, (∀ d ∈ s.columns.map correction, ∃ r, expand other r = some d) →
    ∀ i : Nat, t.mask[i]? = some true → other[i]? = some true)

theorem repair_compliant {s : Source} (h : s.valid = true) : compliant s s.repair := by
  refine ⟨h,rfl,rfl,rfl,mask_length (s.width h),?_,?_,?_⟩
  · rw [s.repair_cols, List.length_map]
  · intro j w hw
    have mem := List.mem_of_getElem? hw
    have col := (s.valid_col h w mem).2
    have cov : covers s.mask (correction w) = true :=
      covered (s.width h) (List.mem_map_of_mem mem)
    have checked := Column.repair_accepted col cov
    rw [s.repair_cols, List.getElem?_map, hw]
    refine ⟨_,rfl,checked,?_,attained _,?_⟩
    · intro x hx len a b pa pb
      exact Column.correct checked hx len (s.zero_ok h) pa pb
    · exact fun _ hl cy => optimal (admissible_iff.mp col).2 cy hl
  · intro mask enough i keep
    exact mask_minimal (s.width h) enough keep

/-- L1 norm of the signed residual bytes physically present in the target.
The Gather indices have no assigned cost. -/
def storedCost (ts : List Target) : Nat :=
  (ts.map fun t => (t.passes.map fun p => (p.residual.map Int.natAbs).sum).sum).sum

theorem expand_norm {mask : List Bool} {short full : List Int}
    (h : expand mask short = some full) :
    (short.map Int.natAbs).sum = (full.map Int.natAbs).sum := by
  induction mask generalizing full short with
  | nil => cases short <;> simp_all [expand]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [expand, Option.map_eq_some_iff] at h
      obtain ⟨xs, hx, rfl⟩ := h
      simpa using ih hx
    | true =>
      cases short with
      | nil => simp [expand] at h
      | cons y ys =>
        simp only [expand, Option.map_eq_some_iff] at h
        obtain ⟨xs, hx, rfl⟩ := h
        simp only [List.map_cons, List.sum_cons, ih hx]

theorem realized {ss : List Source} (ok : planOK ss = true) :
    storedCost (ss.map Source.repair) = planCost ss := by
  simp only [storedCost, planCost, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [s.repair_cols, Source.cost, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  have cov : covers s.mask (correction x) = true :=
    covered (s.width (plan_valid ok hs)) (List.mem_map_of_mem hx)
  exact expand_norm (expand_gather cov)

/-- A competitor supplies one primary per column in the original site
and output order, with arbitrary integer entries satisfying the pair bound. -/
def eligible (original proposed : List (List Int)) : Prop :=
  original.length = proposed.length ∧
  ∀ p ∈ original.zip proposed, p.1.length = p.2.length ∧ Clean p.2

theorem columns_min {a b : List (List Int)} (bytes : ∀ w ∈ a, Bytes w)
    (alt : eligible a b) :
    (a.map mass).sum ≤ (List.zipWith distance a b).sum := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hl,he⟩ := alt
    cases b with
    | nil => simp at hl
    | cons y ys =>
      rw [List.map_cons, List.sum_cons, List.zipWith_cons_cons, List.sum_cons]
      rw [List.zip_cons_cons] at he
      have col := he (x,y) (List.mem_cons_self ..)
      exact Nat.add_le_add (optimal (bytes x (by simp)) col.2 col.1)
        (ih (fun w hw => bytes w (List.mem_cons_of_mem _ hw))
          ⟨by simpa using hl, fun p hp => he p (List.mem_cons_of_mem _ hp)⟩)

def Minimum (ss : List Source) (cost : Nat) : Prop :=
  ∀ proposal, eligible (ss.flatMap Source.columns) proposal →
    cost ≤ (List.zipWith distance (ss.flatMap Source.columns) proposal).sum

theorem plan_min {ss : List Source} (ok : planOK ss = true) :
    Minimum ss (planCost ss) := by
  intro proposal admissibleProposal
  have flat (s : List Source) : planCost s = ((s.flatMap Source.columns).map mass).sum := by
    induction s with
    | nil => rfl
    | cons x xs ih =>
      simp only [planCost, Source.cost, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.map_append, List.sum_append] at ih ⊢
      rw [ih]
  rw [flat]
  apply columns_min _ admissibleProposal
  intro w hw
  obtain ⟨s, hs, hcol⟩ := List.mem_flatMap.mp hw
  exact (admissible_iff.mp (Source.valid_col (plan_valid ok hs) w hcol).2).2

def Certified (sources : List Source) (targets : List Target) (cost : Nat) : Prop :=
  planOK sources = true ∧ cost = planCost sources ∧ storedCost targets = cost ∧
  Minimum sources cost ∧ sources.length = targets.length ∧
  ∀ (i : Nat) (s : Source), sources[i]? = some s →
    ∃ t, targets[i]? = some t ∧ compliant s t

/-- Main theorem instantiated by exported Lean evidence. -/
theorem verify_sound {sources : List Source} {targets : List Target} {cost : Nat}
    (h : verify sources targets cost = true) : Certified sources targets cost := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨ok, rfl⟩, rfl⟩ := h
  refine ⟨ok,rfl,realized ok,plan_min ok,(List.length_map _).symm,?_⟩
  intro i s hs
  rw [List.getElem?_map, hs]
  exact ⟨s.repair, rfl, repair_compliant (plan_valid ok (List.mem_of_getElem? hs))⟩

end DeploymentAudit
