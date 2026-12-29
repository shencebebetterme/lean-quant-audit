import DeploymentAudit.Archive

/-! Finite backend observations. Compare complete output batches to the
unsplit wide reference, then transport that result to the stored passes. -/

namespace DeploymentAudit

abbrev NamedRows := List (String × Matrix)

structure Capture where
  inputs : NamedRows
  outputs : NamedRows
  deriving Repr

namespace Capture

def rows (tables : NamedRows) (name : String) : Matrix :=
  ((tables.find? (·.1 == name)).map Prod.snd).getD []

def extent (c : Capture) (p : Interface) : Bool :=
  p.inputs.all fun a =>
    let n := (rows c.inputs a.name).length
    match a.batch with
    | .anonymous => true
    | .fixed k => n == k
    | .symbolic tag => p.inputs.all fun b =>
      decide (b.batch ≠ Batch.symbolic tag) || n == (rows c.inputs b.name).length

def reference (s : Stored) (x : List Int) :=
  (columns s.weights).map fun w => exactDot s.zero (x.zip w)

def siteOK (c : Capture) (s : Stored) : Bool :=
  let xs := rows c.inputs s.input
  !xs.isEmpty && xs.all (fun x =>
    x.length == s.weights.length && x.all fun v => decide (U8 v)) &&
  decide (rows c.outputs s.name = xs.map (reference s))

def fits (c : Capture) (a : Archive) : Bool :=
  decide ((c.inputs.map Prod.fst).Nodup ∧ (c.outputs.map Prod.fst).Nodup) &&
  c.inputs.all (fun x => a.sites.any (·.input == x.1)) &&
  c.outputs.all (fun y => a.sites.any (·.name == y.1)) &&
  a.ports.all c.extent && a.sites.all c.siteOK

/-- Cover every captured row and every output column. The observed cells
would agree with *any* allowed packing of the deployed passes. -/
def Agrees (c : Capture) (a b : Archive) : Prop :=
  ∀ (i : Nat) (s : Stored), a.sites[i]? = some s →
    ∃ t : Stored, b.sites[i]? = some t ∧
      let xs := rows c.inputs t.input
      let ys := rows c.outputs t.name
      xs ≠ [] ∧ ys.length = xs.length ∧
      ∀ (r : Nat) (x : List Int), xs[r]? = some x →
        ∀ j, j < width t.weights →
          ∀ p q : List Lane, p.Perm (x.zip (column t.weights j)) →
            q.Perm ((selectRows t.indices x).zip (column t.residual j)) →
            (ys[r]?.bind (·[j]?)) = some (run32 t.zero p + run32 t.zero q).toInt

theorem agrees {c : Capture} {a b : Archive} {cost : Nat}
    (h : a.check b cost = true) (observed : c.fits a = true) : c.Agrees a b := by
  intro i s hs
  obtain ⟨t, ht, name, input, _, size, correct⟩ := Archive.equivalent h i s hs
  simp only [fits, Bool.and_eq_true] at observed
  have read := List.all_eq_true.mp observed.2 _ (List.mem_of_getElem? hs)
  simp only [siteOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at read
  refine ⟨t, ht, ?_⟩
  simp only [← name, ← input, read.2, List.length_map, ← size]
  refine ⟨read.1.1, trivial, ?_⟩
  intro r x hr j hj p q hp hq
  obtain ⟨length, bytes⟩ := read.1.2 x (List.mem_of_getElem? hr)
  rw [correct j hj x bytes length p q hp hq]
  simp [reference, columns, hr, hj]

end Capture
end DeploymentAudit
