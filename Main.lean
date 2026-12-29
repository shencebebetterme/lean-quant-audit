import Lean
import DeploymentAudit

/-! Internal JSON transport for the command-line adapter. -/
open Lean DeploymentAudit

deriving instance ToJson, FromJson for Source
deriving instance ToJson, FromJson for Passes
deriving instance ToJson, FromJson for Target
deriving instance FromJson for Witness

structure Candidate where
  sources : List Source
  targets : List Target
  cost : Nat
  deriving FromJson

structure Observation where
  source : List Int
  pair : Witness
  deriving FromJson

structure Sample where
  inputs : List (List Int)
  weights : List (List Int)
  zero : Int
  deriving FromJson

def scores (wide : Bool) (s : Sample) : Except String (List (List Int)) := do
  unless decide (U8 s.zero) && s.weights.all admissible do throw "invalid projection"
  s.inputs.mapM fun xs => do
    unless xs.all (fun x => decide (U8 x)) do throw "invalid row"
    s.weights.mapM fun col => do
      unless col.length == xs.length do throw "unequal K"
      let lanes := xs.zip col
      return if wide then exactDot s.zero lanes else (run32 s.zero lanes).toInt

def dispatch (cmd : String) (j : Json) : Except String Json := do
  match cmd with
  | "propose" | "inspect" =>
    let ss ← fromJson? (α := List Source) j
    unless planOK ss do throw "unsupported source"
    let status := [("costs", toJson (ss.map Source.cost)),
                   ("safe", toJson (ss.map Source.single))]
    if cmd == "inspect" then return Json.mkObj status
    return Json.mkObj (("targets", toJson (ss.map Source.repair)) :: status)
  | "verify" =>
    let r ← fromJson? (α := Candidate) j
    return toJson (verify r.sources r.targets r.cost)
  | "witness" =>
    let obs ← fromJson? (α := List Observation) j
    return toJson (obs.all fun w => w.pair.check w.source)
  | "wide" | "pair" =>
    let samples ← fromJson? (α := List Sample) j
    return toJson (← samples.mapM (scores (cmd == "wide")))
  | _ => throw "expected propose, inspect, verify, witness, pair or wide"

def main (args : List String) : IO UInt32 := do
  let raw ← (← IO.getStdin).readToEnd
  match Json.parse raw >>= dispatch (args.headD "") with
  | .ok answer => IO.println answer.compress; return 0
  | .error reason => IO.eprintln reason; return 2
