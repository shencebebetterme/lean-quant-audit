import DeploymentAudit.Word

/-!
A non-saturating 128-bit VPDPBUSD step adds four groups of four byte
products to four dwords. Two such accumulator registers alternate across K.
Model each dword and the horizontal merge modulo 2^32. The journal stores
signed readbacks, including the *inactive* register after every step.
-/

namespace DeploymentAudit.VNNI

structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq, Repr

structure Banks (α : Type) where
  even : Quad α
  odd : Quad α
  deriving DecidableEq, Repr

def Quad.add (p q : Quad Word) : Quad Word :=
  ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩

def Quad.sum (p : Quad Word) : Word := p.a + p.b + p.c + p.d

def Quad.signed (p : Quad Word) : Quad Int :=
  ⟨p.a.toInt, p.b.toInt, p.c.toInt, p.d.toInt⟩

def Quad.words (p : Quad Int) : Quad Word :=
  ⟨BitVec.ofInt 32 p.a, BitVec.ofInt 32 p.b, BitVec.ofInt 32 p.c, BitVec.ofInt 32 p.d⟩

def Banks.signed (s : Banks Word) : Banks Int := ⟨s.even.signed, s.odd.signed⟩
def Banks.words (s : Banks Int) : Banks Word := ⟨s.even.words, s.odd.words⟩
def Banks.merge (s : Banks Word) : Quad Word := s.even.add s.odd

def empty : Banks Word := ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

def raw (xs : List Lane) := (xs.map product).sum

/-- Read the next sixteen lanes. The layout theorem supplies complete
    blocks, including physical tail bytes. -/
def increment (xs : List Lane) : Quad Word :=
  ⟨BitVec.ofInt 32 (raw (xs.take 4)),
   BitVec.ofInt 32 (raw ((xs.drop 4).take 4)),
   BitVec.ofInt 32 (raw ((xs.drop 8).take 4)),
   BitVec.ofInt 32 (raw ((xs.drop 12).take 4))⟩

def step (odd : Bool) (s : Banks Word) (xs : List Lane) : Banks Word :=
  if odd then { s with odd := s.odd.add (increment xs) }
  else { s with even := s.even.add (increment xs) }

def scan : Nat → Bool → Banks Word → List Lane → List (Banks Int) × Banks Word
  | 0, _, s, _ => ([], s)
  | n + 1, odd, s, xs =>
    let t := step odd s xs
    let rest := scan n (!odd) t (xs.drop 16)
    (t.signed :: rest.1, rest.2)

theorem Quad.sum_add (p q : Quad Word) : (p.add q).sum = p.sum + q.sum := by
  unfold Quad.add Quad.sum
  dsimp
  ac_rfl

theorem Banks.readback (s : Banks Word) : s.signed.words = s := by
  simp [Banks.signed, Banks.words, Quad.signed, Quad.words]

theorem raw_append (xs ys : List Lane) : raw (xs ++ ys) = raw xs + raw ys := by
  simp [raw]

theorem increment_sum (xs : List Lane) :
    (increment xs).sum = BitVec.ofInt 32 (raw (xs.take 16)) := by
  rw [show (16 : Nat) = 12 + 4 from rfl, List.take_add,
      show (12 : Nat) = 8 + 4 from rfl, List.take_add (i := 8),
      show (8 : Nat) = 4 + 4 from rfl, List.take_add (i := 4)]
  simp only [raw_append, BitVec.ofInt_add]
  rfl

theorem step_sum (odd : Bool) (s : Banks Word) (xs : List Lane) :
    (step odd s xs).merge.sum = s.merge.sum + BitVec.ofInt 32 (raw (xs.take 16)) := by
  cases odd <;> simp only [step, Bool.false_eq_true, ite_false, ite_true,
    Banks.merge, Quad.sum_add, increment_sum] <;> ac_rfl

private theorem extend (s : Banks Word) (odd : Bool) (xs : List Lane) (n : Nat) :
    (step odd s xs).merge.sum + BitVec.ofInt 32 (raw ((xs.drop 16).take (16*n))) =
      s.merge.sum + BitVec.ofInt 32 (raw (xs.take (16*(n+1)))) := by
  rw [step_sum, Nat.mul_succ, Nat.add_comm (16*n), List.take_add, raw_append,
      BitVec.ofInt_add, BitVec.add_assoc]

theorem scan_sum (n : Nat) (odd : Bool) (s : Banks Word) (xs : List Lane) :
    (scan n odd s xs).2.merge.sum =
      s.merge.sum + BitVec.ofInt 32 (raw (xs.take (16*n))) := by
  induction n generalizing odd s xs with
  | zero => simp [scan, raw]
  | succ n ih =>
    simp only [scan]
    rw [ih, extend]

/-- A matching final result alone cannot certify the intermediate banks.
    Every sampled prefix also reduces to the corresponding raw products. -/
theorem scan_prefix {n i : Nat} {odd : Bool} {s : Banks Word} {xs : List Lane}
    {m : Banks Int} (h : (scan n odd s xs).1[i]? = some m) :
    m.words.merge.sum = s.merge.sum + BitVec.ofInt 32 (raw (xs.take (16*(i+1)))) := by
  induction n generalizing i odd s xs with
  | zero => simp [scan] at h
  | succ n ih =>
    cases i with
    | zero =>
      simp only [scan, List.getElem?_cons_zero, Option.some.injEq] at h
      rw [← h, Banks.readback, step_sum]
    | succ i =>
      simp only [scan, List.getElem?_cons_succ] at h
      exact (ih h).trans (extend s odd xs (i+1))

theorem scan_length (n : Nat) (odd : Bool) (s : Banks Word) (xs : List Lane) :
    (scan n odd s xs).1.length = n := by
  induction n generalizing odd s xs with
  | zero => rfl
  | succ n ih => simp only [scan, List.length_cons, ih]

def Quad.read (q : Quad Word) (lane : Fin 4) : Word :=
  match lane.val with
  | 0 => q.a
  | 1 => q.b
  | 2 => q.c
  | _ => q.d

def Banks.read (s : Banks Word) (bank : Bool) (lane : Fin 4) : Word :=
  (if bank then s.odd else s.even).read lane

def destination (first : Bool) (block : Nat) : Bool :=
  if block % 2 = 0 then first else !first

/-- Independent index specification. Each dword receives the four bytes
    at 16·block + 4·lane for exactly one parity of block numbers. -/
def laneDot (first bank : Bool) (lane : Fin 4) (n : Nat) (xs : List Lane) : Int :=
  ((List.range n).map fun i =>
    if destination first i = bank then raw ((xs.drop (16*i + 4*lane.val)).take 4)
    else 0).sum

theorem destination_succ (first : Bool) (i : Nat) :
    destination first (i+1) = destination (!first) i := by
  unfold destination
  split <;> split <;> first | omega | simp

theorem laneDot_succ (first bank : Bool) (lane : Fin 4) (n : Nat) (xs : List Lane) :
    laneDot first bank lane (n+1) xs =
      (if first = bank then raw ((xs.drop (4*lane.val)).take 4) else 0) +
      laneDot (!first) bank lane n (xs.drop 16) := by
  have shift (i : Nat) : 16*(i+1) + 4*lane.val = 16 + (16*i + 4*lane.val) := by omega
  unfold laneDot
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons]
  simp only [show destination first 0 = first from rfl, Nat.mul_zero, Nat.zero_add,
    List.map_map, Function.comp_def, destination_succ, shift, List.drop_drop]

theorem step_lane (first bank : Bool) (lane : Fin 4) (s : Banks Word) (xs : List Lane) :
    (step first s xs).read bank lane = s.read bank lane +
      BitVec.ofInt 32 (if first = bank then raw ((xs.drop (4*lane.val)).take 4) else 0) := by
  have add (p : Quad Word) : (p.add (increment xs)).read lane =
      p.read lane + BitVec.ofInt 32 (raw ((xs.drop (4*lane.val)).take 4)) := by
    obtain ⟨i, hi⟩ := lane
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  cases first <;> cases bank <;> simp [Banks.read, step, add]

/-- A per-dword invariant for every captured prefix. Compensating errors
    in distinct banks or lanes cannot hide behind a correct total. -/
theorem scan_lane {n i : Nat} {first : Bool} {s : Banks Word} {xs : List Lane}
    {m : Banks Int} (h : (scan n first s xs).1[i]? = some m) (bank : Bool) (lane : Fin 4) :
    m.words.read bank lane =
      s.read bank lane + BitVec.ofInt 32 (laneDot first bank lane (i+1) xs) := by
  induction n generalizing i first s xs with
  | zero => simp [scan] at h
  | succ n ih =>
    cases i with
    | zero =>
      simp only [scan, List.getElem?_cons_zero, Option.some.injEq] at h
      rw [← h, Banks.readback, step_lane, laneDot_succ]
      simp [laneDot]
    | succ i =>
      simp only [scan, List.getElem?_cons_succ] at h
      rw [ih h, step_lane, laneDot_succ first, BitVec.ofInt_add, BitVec.add_assoc]

theorem empty_read (bank : Bool) (lane : Fin 4) : empty.read bank lane = 0#32 := by
  unfold Banks.read Quad.read
  split <;> cases bank <;> rfl

end DeploymentAudit.VNNI
