import DeploymentAudit.VNNI.Projection

/-!
A single captured row and one weight column. The check compares *two*
implementations with a dword execution, once at the recorded cross-term
count, once at the padded count for the ONNX reference. It never compares
against the logical centered dot. That equality follows below.
-/

namespace DeploymentAudit.VNNI

structure Observation where
  states : List (Banks Int)
  merged : Quad Int
  raw : Int
  sumX : Int
  sumW : Int
  output : Int
  onnx : Int
  deriving DecidableEq, Repr

structure Trace where
  za : Int
  zw : Int
  x : List Int
  w : List Int
  order : List Nat
  packedX : List Int
  packedW : List Int
  crossK : Nat
  seen : Observation
  deriving DecidableEq, Repr

/-- Execute from physical bytes. ONNX supplies only a scalar result. It
    need not use either the same registers or the same packing. -/
def simulate (n count : Nat) (a b : Int) (px pw : List Int) : Observation :=
  let run := scan n false empty (px.zip pw)
  let merged := run.2.merge
  let post := finish merged.sum a b px.sum pw.sum
  ⟨run.1, merged.signed, merged.sum.toInt, px.sum, pw.sum,
    (post count).toInt, (post (16*n)).toInt⟩

namespace Trace

def ideal (t : Trace) (row : List Int) := centered t.za t.zw (row.zip t.w)

/-- New rows are packed with the recorded permutation. Reuse the stored
    weight bytes, including the physical tail. -/
def deploy (t : Trace) (row : List Int) : Observation :=
  simulate (blocks t.w.length) t.crossK t.za t.zw
    (pack t.w.length t.order t.za row) t.packedW

def offset (t : Trace) := bias t.za t.zw t.crossK (padded t.w.length)

def layout (t : Trace) : Bool :=
  decide (0 < t.w.length ∧ t.w.length ≤ 16384 ∧ t.x.length = t.w.length ∧
    U8 t.za ∧ S8 t.zw ∧ (∀ y ∈ t.x, U8 y) ∧ Bytes t.w ∧
    t.order.Perm (List.range t.w.length) ∧
    t.packedX = pack t.w.length t.order t.za t.x ∧
    t.packedW = pack t.w.length t.order t.zw t.w ∧
    t.crossK ≤ padded t.w.length)

def replay (t : Trace) : Bool :=
  decide (t.seen = simulate (blocks t.w.length) t.crossK t.za t.zw t.packedX t.packedW)

def recorded (t : Trace) : Bool := t.layout && t.replay

/-- Require the physical count even when one zero point masks the error. -/
def check (t : Trace) : Bool := t.recorded && decide (t.crossK = padded t.w.length)

theorem journal {t : Trace} (h : t.recorded = true) :
    t.seen = t.deploy t.x := by
  simp only [recorded, Bool.and_eq_true, replay, layout, decide_eq_true_eq] at h
  obtain ⟨⟨_, _, _, _, _, _, _, _, px, _, _⟩, replay⟩ := h
  rw [replay, px]
  rfl

/-- The general error law also applies before repairing the count. -/
theorem response {t : Trace} (h : t.layout = true) (row : List Int)
    (len : row.length = t.w.length) (bytes : ∀ v ∈ row, U8 v) :
    (t.deploy row).output = t.ideal row + t.offset ∧
    (t.deploy row).onnx = t.ideal row := by
  simp only [layout, decide_eq_true_eq] at h
  obtain ⟨_, size, _, ha, hb, _, hw, p, _, pw, limit⟩ := h
  simp only [deploy, simulate, ideal, offset, pw]
  refine ⟨projection p len bytes hw ha hb size limit, ?_⟩
  have full := projection p len bytes hw ha hb size (Nat.le_refl _)
  simpa [bias, padded] using full

theorem observed {t : Trace} (h : t.recorded = true) :
    t.seen.output = t.ideal t.x + t.offset ∧ t.seen.onnx = t.ideal t.x := by
  rw [journal h]
  have ok := (Bool.and_eq_true ..).mp h |>.1
  have data := ok
  simp only [layout, decide_eq_true_eq] at data
  obtain ⟨_, _, len, _, _, hx, _⟩ := data
  exact response ok t.x len hx

theorem discrepancy {t : Trace} (h : t.recorded = true) :
    t.seen.output - t.seen.onnx = t.offset := by
  obtain ⟨value, reference⟩ := observed h
  rw [value, reference]
  omega

end Trace

structure Agreement (t : Trace) : Prop where
  captured : t.seen.output = t.ideal t.x
  reference : t.seen.onnx = t.ideal t.x
  every : ∀ row : List Int, row.length = t.w.length → (∀ v ∈ row, U8 v) →
    (t.deploy row).output = t.ideal row
  complete : t.seen.states.length = blocks t.w.length
  prefixes : ∀ (i : Nat) (m : Banks Int), t.seen.states[i]? = some m →
    m.words.merge.sum =
      BitVec.ofInt 32 (raw ((t.packedX.zip t.packedW).take (16*(i+1))))
  slots : ∀ (i : Nat) (m : Banks Int), t.seen.states[i]? = some m →
    ∀ (bank : Bool) (lane : Fin 4), m.words.read bank lane =
      BitVec.ofInt 32 (laneDot false bank lane (i+1) (t.packedX.zip t.packedW))

/-- The sampled agreement and every-prefix law are finite claims. The
    separate deployment guarantee quantifies over *all* legal U8 rows. -/
theorem sound {t : Trace} (checked : t.check = true) : Agreement t := by
  simp only [Trace.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  have zero : t.offset = 0 := by simp [Trace.offset, bias, checked.2]
  obtain ⟨value, ref⟩ := Trace.observed checked.1
  obtain ⟨layout, replay⟩ := (Bool.and_eq_true ..).mp checked.1
  simp only [Trace.replay, decide_eq_true_eq] at replay
  refine ⟨by simpa [zero] using value, ref, ?_, ?_, ?_, ?_⟩
  · intro row len bytes
    simpa [zero] using (Trace.response layout row len bytes).1
  · rw [replay]
    exact scan_length ..
  · intro i m hi
    rw [replay] at hi
    have h := scan_prefix (n := blocks t.w.length) (odd := false) (s := empty)
      (xs := t.packedX.zip t.packedW) (i := i) (m := m) hi
    rwa [show empty.merge.sum = 0#32 from rfl, BitVec.zero_add] at h
  · intro i m hi bank lane
    rw [replay] at hi
    have h := scan_lane (n := blocks t.w.length) (first := false) (s := empty)
      (xs := t.packedX.zip t.packedW) (i := i) (m := m) hi bank lane
    rwa [empty_read, BitVec.zero_add] at h

namespace Trace

/-- A noncanonical count can hide exactly when a zero point vanishes.
    The assumption only binds the journal, not the count to the width. -/
theorem output_eq_iff {t : Trace} (h : t.recorded = true) :
    t.seen.output = t.seen.onnx ↔
      t.crossK = padded t.w.length ∨ t.za = 0 ∨ t.zw = 0 := by
  rw [← Int.sub_eq_zero, discrepancy h, offset, bias, Int.mul_eq_zero,
    Int.mul_eq_zero, Int.sub_eq_zero, Int.natCast_inj, or_assoc]

/-- A hypothetical repaired record. Correct the scalar using the measured
    output and the known bias. No oracle value is copied into the output. -/
def repair (t : Trace) : Trace :=
  { t with crossK := padded t.w.length, seen := { t.seen with output := t.seen.output - t.offset } }

/-- Repair only applies after layout and all register readbacks agree.
    The byte streams, all snapshots and the independent CPU result are untouched. -/
theorem repair_checked {t : Trace} (h : t.recorded = true) : t.repair.check = true := by
  have fixed : t.seen.output - t.offset = t.seen.onnx := by
    have := discrepancy h
    omega
  obtain ⟨layoutOK, seen⟩ := (Bool.and_eq_true ..).mp h
  simp only [check, recorded, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · simp [repair, layout] at layoutOK ⊢
    grind
  · simp only [replay, decide_eq_true_eq] at seen ⊢
    simp only [repair, fixed]
    rw [seen]
    rfl

theorem repair_agrees {t : Trace} (h : t.recorded = true) : Agreement t.repair :=
  sound (repair_checked h)

end Trace

end DeploymentAudit.VNNI
