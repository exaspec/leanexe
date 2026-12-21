import TestSupport.ATC.Ground
import Demos.ATC.Findings
import Demos.ATC.Readback
import Demos.ATC.SampleAge
import Demos.ATC.Shared
import Demos.ATC.IssuedStop

open Demos.ATC

namespace TestSupport.ATC

private class Apply (α : Type) where
  run : α → List UInt64 → Option (List UInt64)

private instance : Apply UInt64 where
  run x
    | [] => some [x]
    | _ => none

private instance [Apply α] : Apply (UInt64 × α) where
  run x args := (Apply.run x.2 args).map (x.1 :: ·)

private instance [Apply α] : Apply (UInt64 → α) where
  run f
    | a :: rest => Apply.run (f a) rest
    | [] => none

private instance [Apply α] : Apply (Stream.Fields → α) where
  run f
    | a :: b :: c :: d :: e :: g :: h :: i :: j :: k :: rest =>
      Apply.run (f ⟨a,b,c,d,e,g,h,i,j,k⟩) rest
    | _ => none

private instance [Apply α] : Apply (Shared.Slot → α) where
  run f
    | a :: b :: c :: d :: rest => Apply.run (f ⟨a,b,c,d⟩) rest
    | _ => none

private instance : Apply Shared.Slot where
  run s
    | [] => some [s.tag, s.episode, s.aircraft, s.operation]
    | _ => none

private def dispatch (program name : String) : List UInt64 → Option (List UInt64) :=
  match program, name with
  | "Shared", "shared" => Apply.run Shared.shared
  | "Control", "criteria" => Apply.run Transfer.criteria
  | "Control", "handoff" => Apply.run Transfer.handoff
  | "Control", "readback" => Apply.run Readback.readback
  | "Findings", "deadline" => Apply.run Findings.deadline
  | "Findings", "combine" => Apply.run Findings.combine
  | "Findings", "requireRow" => Apply.run Findings.requireRow
  | "Footprint", "sampleAge" => Apply.run Footprint.sampleAge
  | "Footprint", "footprint" => Apply.run Footprint.footprint
  | "Issued", "observe" => Apply.run Issued.observe
  | "Issued", "unresolved" => Apply.run Issued.unresolved
  | "Issued", "strip" => Apply.run Issued.strip
  | "Issued", "closeStop" => Apply.run Issued.closeStop
  | _, _ => fun _ => none

private def parseWords (s : String) : IO (List UInt64) :=
  (s.splitOn " ").mapM fun arg => do
    let some n := arg.toNat? | throw <| IO.userError s!"Invalid word {arg}"
    unless n < 2^64 do throw <| IO.userError s!"Word out of range {arg}"
    return n.toUInt64

def compareLine (line : String) : IO Unit := do
  let [program, name, inputs, outputs] := line.splitOn "|"
    | throw <| IO.userError s!"Invalid case line {line}"
  let args ← parseWords inputs
  let some result := dispatch program name args
    | throw <| IO.userError s!"Unknown program, export or arity in {line}"
  verifyWords ("atc" ++ program) name args (← parseWords outputs) result

end TestSupport.ATC

def main : IO Unit := do
  let source ← IO.getStdin
  repeat
    let line ← source.getLine
    if line.isEmpty then break
    TestSupport.ATC.compareLine line.trimAscii.toString
