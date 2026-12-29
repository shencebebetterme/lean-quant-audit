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
    sources.all (fun s => s.valid && !((sources.map Source.name).contains s.input))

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

def Certified (sources : List Source) (targets : List Target) (cost : Nat) : Prop :=
  planOK sources = true ∧ cost = planCost sources ∧ sources.length = targets.length ∧
  ∀ (i : Nat) (s : Source), sources[i]? = some s →
    ∃ t, targets[i]? = some t ∧ compliant s t

/-- Main theorem instantiated by exported Lean evidence. -/
theorem verify_sound {sources : List Source} {targets : List Target} {cost : Nat}
    (h : verify sources targets cost = true) : Certified sources targets cost := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨ok, rfl⟩, rfl⟩ := h
  refine ⟨ok,rfl, (List.length_map _).symm, ?_⟩
  intro i s hs
  rw [List.getElem?_map, hs]
  simp only [planOK, Bool.and_eq_true, List.all_eq_true] at ok
  exact ⟨s.repair, rfl, repair_compliant (ok.2 s (List.mem_of_getElem? hs)).1⟩

end DeploymentAudit
