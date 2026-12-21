module

public import Demos.ATC.Cases

@[expose] public section

/-! Wasmtime and native Lean must agree on all Boolean vectors and on
noncanonical words at each position.  The scenario queries compare the
word result with the decision before and after the designated passage. -/

namespace TestSupport.ATC.Cases

open Demos.ATC Demos.ATC.Words Demos.ATC.Cases

/-- `crossing` on a list of nine words. -/
def answer : List UInt64 → Option UInt64
  | [valid, gap, same, conditional, approved, passed, due, issued, reserved] =>
    some (crossing valid gap same conditional approved passed due issued reserved)
  | _ => none

/-- The vector of the nine bits of `n`, the most significant first. -/
def bits (n : Nat) : List UInt64 :=
  (List.range 9).map fun i => ((n >>> (8 - i)) % 2).toUInt64

def canonical : List (List UInt64) := (List.range 512).map bits

def malformedWords : List UInt64 :=
  [2, 3, 4, 2 ^ 31, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 33 + 1, 2 ^ 62,
    2 ^ 63, 2 ^ 63 + 1, 18446744073709551614, 18446744073709551615]

/-- At positions `i < j`, 3 and `2 ^ 64 - 2`, whose wrapping sum is 1, and `2 ^ 32 + 1` twice,
whose exclusive or is 0. -/
def malformedPairs : List (List UInt64) :=
  (List.range 9).flatMap fun i => ((List.range 9).filter (i < ·)).flatMap fun j =>
    [(accepting.set i 3).set j 18446744073709551614,
      (accepting.set i 4294967297).set j 4294967297]

def malformed : List (List UInt64) :=
  ((List.range 9).flatMap fun i => malformedWords.map fun w => accepting.set i w) ++
    malformedPairs ++ [List.replicate 9 18446744073709551615]

/-- The words of the proposal `request`, the crossing of DAL29 at H, after `inputs`. -/
def proposal (inputs : List Input) : List UInt64 :=
  let s := run fixture plan inputs
  [word (decide (plan.Valid fixture)), word s.gap, word (decide (dal29 = plan.crossing)),
    word false, word s.approved, word s.passed, word s.readbackDue, word s.issued, word s.reserved]

/-- The scenario's crossing proposals after DAL550 and after SWR17K passes H, with the typed
checker's decisions that `scenario_answers` states. -/
def scenarioQueries : List (List Input × Decision) :=
  [([approval, wrong], .missingPassage), ([approval, wrong, request, right], .accept)]

def line (ws : List UInt64) (result : UInt64) : String :=
  let args := " ".intercalate (ws.map fun w => s!"i64:{w}")
  s!"atc|crossing|i64|{args}|{result}|0|0"

def emit (ws : List UInt64) : IO Unit := do
  let some result := answer ws | throw <| IO.userError s!"not nine words: {ws}"
  IO.println (line ws result)

def cases : IO Unit := do
  for ws in canonical ++ malformed do
    emit ws
  for (inputs, expected) in scenarioQueries do
    let decision := check fixture plan (run fixture plan inputs) (.cross dal29 false)
    let some result := answer (proposal inputs) | throw <| IO.userError "not nine words"
    unless decision == expected && (result == 1) == (decision == .accept) do
      throw <| IO.userError s!"scenario query {repr expected}: checker {repr decision}, word {result}"
    emit (proposal inputs)

end TestSupport.ATC.Cases
