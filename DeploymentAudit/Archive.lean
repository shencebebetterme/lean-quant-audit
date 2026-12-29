import DeploymentAudit.Evidence

/-!
The file adapter supplies K × N row-major matrices, the actual ordered
Gather indices, and (for ONNX) the public interface. Check these records
in the kernel before applying the column-based plan theorems.
-/
namespace DeploymentAudit

abbrev Matrix := List (List Int)

def width (rows : Matrix) : Nat := (rows.head?.getD []).length

def column (rows : Matrix) (j : Nat) : List Int := rows.map fun row => row[j]?.getD 0

def columns (rows : Matrix) := (List.range (width rows)).map (column rows)

theorem column_cell {rows : Matrix} {row : List Int} {i j : Nat} {v : Int}
    (hr : rows[i]? = some row) (hc : row[j]? = some v) :
    (column rows j)[i]? = some v := by
  simp [column, hr, hc]

/-- Enumerate the true positions of a mask in increasing order. -/
def positions : List Bool → List Nat
  | [] => []
  | true :: bs => 0 :: (positions bs).map Nat.succ
  | false :: bs => (positions bs).map Nat.succ

/-- Gather as it appears in the file, using an explicit index vector. -/
def selectRows (indices : List Nat) (xs : List Int) : List Int :=
  indices.map fun i => xs[i]?.getD 0

theorem select_positions {bs : List Bool} {xs : List Int} (h : bs.length = xs.length) :
    selectRows (positions bs) xs = gather bs xs := by
  induction bs generalizing xs with
  | nil => simp [positions, selectRows, gather]
  | cons b bs ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have e := ih (xs := xs) (by simpa using h)
      cases b <;> simp [positions, selectRows, gather, Function.comp_def] at e ⊢ <;> exact e

structure Stored where
  name : String
  input : String
  zero : Int
  weights : Matrix
  indices : List Nat
  residual : Matrix
  deriving Repr, DecidableEq

namespace Stored

def source (s : Stored) : Source :=
  ⟨s.name, s.input, s.zero, s.weights.length, columns s.weights⟩

def mask (s : Stored) := (List.range s.weights.length).map s.indices.contains

def passes (s : Stored) (j : Nat) : Passes := ⟨column s.weights j, column s.residual j⟩

def target (s : Stored) : Target :=
  ⟨s.name, s.input, s.zero, s.mask, (List.range (width s.weights)).map s.passes⟩

/-- Checking the round trip rejects duplicate, out-of-range and reordered
indices that a membership mask alone would silently identify. -/
def layout (s : Stored) : Bool :=
  decide (positions s.mask = s.indices) && s.residual.length == s.indices.length &&
    (s.weights ++ s.residual).all fun row =>
      row.length == width s.weights && row.all (fun x => decide (S8 x))

theorem gather_eq {s : Stored} (h : s.layout = true) {xs : List Int}
    (len : xs.length = s.mask.length) : selectRows s.indices xs = gather s.mask xs := by
  simp only [layout, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← h.1.1]
  exact select_positions len.symm

def physical (s : Stored) := columns s.weights ++ columns s.residual

def report (s : Stored) : Bool × Nat × Nat :=
  (s.physical.all cleanCheck, (s.physical.filter (!cleanCheck ·)).length,
   (s.physical.map mass).sum)

end Stored

inductive Batch
  | anonymous
  | fixed (size : Nat)
  | symbolic (name : String)
  deriving DecidableEq, Repr

structure Port where
  name : String
  batch : Batch
  size : Nat
  deriving DecidableEq, Repr

/-- The adapter fixes rank two, U8 graph inputs and INT32 graph outputs. -/
structure Interface where
  inputs : List Port
  outputs : List Port
  ir : Nat
  opset : Nat
  deriving DecidableEq, Repr

def Interface.describes (p : Interface) (sites : List Stored) : Bool :=
  p.ir ≥ 7 && p.opset ≥ 13 &&
  p.inputs.all (fun a => match a.batch with | .fixed n => n > 0 | _ => true) &&
  decide ((p.inputs.map Port.name).Nodup) && p.outputs.length == sites.length &&
  p.inputs.all (fun a => sites.any (·.input == a.name)) &&
  (p.outputs.zip sites).all fun (out, s) =>
    out.name == s.name && out.size == width s.weights &&
    decide (Port.mk s.input out.batch s.weights.length ∈ p.inputs)

/-- JSON imports allocate one dynamic batch symbol per distinct input. -/
def Interface.defaults (sites : List Stored) : Interface :=
  let names := (sites.map Stored.input).eraseDups
  let batch := fun name => Batch.symbolic ("batch_" ++ toString (names.idxOf name))
  let inputs := names.map fun name =>
    let size := ((sites.find? (·.input == name)).map (·.weights.length)).getD 0
    Port.mk name (batch name) size
  let outputs := sites.map fun s => Port.mk s.name (batch s.input) (width s.weights)
  ⟨inputs, outputs, 9, 18⟩

structure Archive where
  sites : List Stored
  ports : Option Interface
  deriving Repr, DecidableEq

namespace Archive

def sources (a : Archive) := a.sites.map Stored.source
def targets (a : Archive) := a.sites.map Stored.target

def valid (a : Archive) : Bool :=
  planOK a.sources && a.sites.all Stored.layout &&
  a.ports.all (fun p => p.describes a.sites)

def safe (a : Archive) : Bool := a.sites.all fun s => s.physical.all cleanCheck

def operand (a : Archive) (site : Nat) (residual : Bool) (j : Nat) : Option (Int × List Int) := do
  let s ← a.sites[site]?
  let c ← (columns (if residual then s.residual else s.weights))[j]?
  return (s.zero, c)

theorem all_safe {a : Archive} (h : a.safe = true) :
    ∀ s ∈ a.sites, AllSchedules s.physical := by
  intro s hs
  exact allSchedules (List.all_eq_true.mp h s hs)

/-- An ONNX repair preserves the original interface exactly. JSON to
ONNX must use the default interface derived from the stored source. -/
def compatible (a b : Archive) : Bool :=
  match a.ports, b.ports with
  | none, none => true
  | none, some out => decide (out = Interface.defaults a.sites)
  | some src, some out => decide (src = out)
  | some _, none => false

def check (a b : Archive) (cost : Nat) : Bool :=
  a.valid && b.valid && a.sites.all (·.indices.isEmpty) && compatible a b &&
    verify a.sources b.targets cost

theorem certified {a b : Archive} {cost : Nat} (h : check a b cost = true) :
    Certified a.sources b.targets cost := by
  simp only [check, Bool.and_eq_true] at h
  exact verify_sound h.2

theorem ports_preserved {a b : Archive} {cost : Nat} {p : Interface}
    (h : check a b cost = true) (hp : a.ports = some p) : b.ports = some p := by
  simp only [check, Bool.and_eq_true] at h
  have e := h.1.2
  cases out : b.ports <;> simp [compatible, hp, out] at e ⊢
  exact e.symm

/-- Each output is evaluated using the actual K × N rows and the explicit
Gather indices from its stored replacement. The passes may pack lanes
independently. No premise supplies the replacement or its output. -/
def Equivalent (a b : Archive) : Prop :=
  ∀ (i : Nat) (s : Stored), a.sites[i]? = some s →
    ∃ t : Stored, b.sites[i]? = some t ∧ s.name = t.name ∧ s.input = t.input ∧ s.zero = t.zero ∧
      width s.weights = width t.weights ∧
      ∀ j, j < width s.weights →
        ∀ x : List Int, (∀ v ∈ x, U8 v) → x.length = s.weights.length →
          ∀ p q : List Lane, p.Perm (x.zip (column t.weights j)) →
            q.Perm ((selectRows t.indices x).zip (column t.residual j)) →
            (run32 t.zero p + run32 t.zero q).toInt =
              exactDot s.zero (x.zip (column s.weights j))

theorem equivalent {a b : Archive} {cost : Nat} (h : check a b cost = true) :
    Equivalent a b := by
  intro i s hs
  obtain ⟨tgt, ht, good⟩ := (certified h).2.2.2.2.2 i s.source (by simp [sources, hs])
  simp only [targets, List.getElem?_map, Option.map_eq_some_iff] at ht
  obtain ⟨t, ht, rfl⟩ := ht
  obtain ⟨_, name, input, zero, len, count, cols, _⟩ := good
  have same : width s.weights = width t.weights := by
    simpa [Stored.source, Stored.target, columns] using count.symm
  refine ⟨t, ht, name, input, zero, same, ?_⟩
  intro j hj x hx length p q hp hq
  obtain ⟨pass, hpass, correct⟩ := cols j (column s.weights j)
    (by simp [Stored.source, columns, hj])
  have bound : j < width t.weights := same ▸ hj
  simp [Stored.target, bound] at hpass
  subst pass
  have layout : t.layout = true := by
    simp only [check, valid, Bool.and_eq_true, List.all_eq_true] at h
    exact h.1.1.1.2.1.2 _ (List.mem_of_getElem? ht)
  rw [Stored.gather_eq layout (length.trans len.symm)] at hq
  change s.zero = t.zero at zero
  rw [zero]
  exact correct.2.1 x hx (by simpa [column] using length) p q hp hq

end Archive
end DeploymentAudit
