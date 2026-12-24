module

public import Demos.ATC.Cases

@[expose] public section

/-! Wasmtime and native Lean must agree on all Boolean vectors and on
noncanonical words at each position.  The scenario queries compare the
crossing result with the decision before and after the designated passage.
The wake cases test each deadline and both neighboring seconds and every pair. -/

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

def line (name : String) (ws : List UInt64) (result : UInt64) : String :=
  let args := " ".intercalate (ws.map fun w => s!"i64:{w}")
  s!"atc|{name}|i64|{args}|{result}|0|0"

def emit (ws : List UInt64) : IO Unit := do
  let some result := answer ws | throw <| IO.userError s!"not nine words: {ws}"
  IO.println (line "crossing" ws result)

/-- `wake` on a list of eleven words. -/
def wakeAnswer : List UInt64 → Option UInt64
  | [sameRunway, distinctOps, distinctAircraft, full, timeMethod, lead, following, startLo,
      startHi, nowLo, nowHi] =>
    some (wake sameRunway distinctOps distinctAircraft full timeMethod lead following startLo
      startHi nowLo nowHi)
  | _ => none

def classes : List WakeClass := [.A, .B, .C, .D, .E, .F, .G, .H, .I]

/-- The five flags of the supported procedure, then the category and clock words. -/
def supported (lead following startLo startHi nowLo nowHi : UInt64) : List UInt64 :=
  [1, 1, 1, 1, 1, lead, following, startLo, startHi, nowLo, nowHi]

/-- Every ordered pair with the roll start in [99, 101] and the current time a point or a
window of two seconds that starts 119, 120, 121, 179, 180, or 181 seconds after the latest
start. -/
def pairs : List (List UInt64) :=
  classes.flatMap fun l => classes.flatMap fun f =>
    [119, 120, 121, 179, 180, 181].flatMap fun d =>
      [supported (classWord l) (classWord f) 99 101 (101 + d) (101 + d),
        supported (classWord l) (classWord f) 99 101 (101 + d) (103 + d)]

/-- A positive vector, leader A and follower B with 180 seconds met, with each flag replaced
by 0 or a noncanonical word. -/
def flags : List (List UInt64) :=
  (List.range 5).flatMap fun i =>
    (0 :: malformedWords).map fun w => (supported 0 1 99 101 281 282).set i w

/-- Category words above 8 at either position, with every other word positive. -/
def categories : List (List UInt64) :=
  let bad : List UInt64 := [9, 10, 255, 4294967296, 9223372036854775808, endOfClock]
  bad.flatMap fun w =>
    [supported w 1 99 101 281 282, supported 0 w 99 101 281 282, supported w w 99 101 281 282,
      supported w 8 0 0 endOfClock endOfClock]

/-- Start and current windows that overlap the deadline, that straddle it, and that end or
start at the largest word, for the pairs A and B (180 s) and D and B (120 s). -/
def uncertain : List (List UInt64) :=
  [supported 0 1 99 101 280 282, supported 0 1 99 101 281 282, supported 0 1 101 101 280 400,
    supported 0 1 0 101 281 endOfClock, supported 0 1 0 0 179 181, supported 0 1 0 0 180 181,
    supported 3 1 99 101 220 222, supported 3 1 99 101 221 222, supported 3 1 0 101 220 400,
    supported 0 1 0 (endOfClock - 180) endOfClock endOfClock,
    supported 0 1 0 (endOfClock - 179) endOfClock endOfClock]

/-- Windows out of order: the start window, the start after the current time, the current
window, and a start after the current time whose difference wraps to more than 180. -/
def reversed : List (List UInt64) :=
  [supported 0 1 102 101 400 400, supported 0 1 99 300 281 400, supported 0 1 99 101 400 399,
    supported 0 1 (endOfClock - 999) (endOfClock - 999) 100 100,
    supported 0 1 endOfClock endOfClock 179 179, supported 0 1 1 0 endOfClock endOfClock]

/-- Exact boundaries far from zero: across `2 ^ 32`, at `2 ^ 63`, and at the largest word. -/
def large : List (List UInt64) :=
  [supported 0 1 4294967295 4294967295 4294967475 4294967475,
    supported 0 1 4294967295 4294967295 4294967474 4294967474,
    supported 0 1 9223372036854775808 9223372036854775808 9223372036854775988
      9223372036854775988,
    supported 0 1 9223372036854775808 9223372036854775808 9223372036854775987
      9223372036854775987,
    supported 0 1 (endOfClock - 180) (endOfClock - 180) endOfClock endOfClock,
    supported 0 1 (endOfClock - 179) (endOfClock - 179) endOfClock endOfClock,
    supported 4 8 (endOfClock - 120) (endOfClock - 120) endOfClock endOfClock,
    supported 4 8 (endOfClock - 119) (endOfClock - 119) endOfClock endOfClock,
    supported 0 1 0 0 endOfClock endOfClock, supported 5 8 0 0 endOfClock endOfClock,
    supported 2 3 0 0 endOfClock endOfClock, supported 0 0 0 0 endOfClock endOfClock]

/-- Procedures outside the profile: each of the five conditions false alone, and all five. -/
def procedures : List (List UInt64) :=
  ((List.range 5).map fun i => (supported 0 1 99 101 281 282).set i 0) ++
    [[0, 0, 0, 0, 0, 0, 1, 99, 101, 281, 282]]

/-- A typed query: departures, procedure flags, categories, and the four clock bounds. -/
structure WakeQuery where
  leader : Departure
  follower : Departure
  full : Bool
  timeMethod : Bool
  lead : WakeClass
  following : WakeClass
  startLo : UInt64
  startHi : UInt64
  nowLo : UInt64
  nowHi : UInt64

/-- The words of the typed encoding of `q`. -/
def WakeQuery.words (q : WakeQuery) : List UInt64 :=
  [word (decide (q.leader.runway = q.follower.runway)),
    word (decide (q.leader.operation ≠ q.follower.operation)),
    word (decide (q.leader.aircraft ≠ q.follower.aircraft)), word q.full, word q.timeMethod,
    classWord q.lead, classWord q.following, q.startLo, q.startHi, q.nowLo, q.nowHi]

def WakeQuery.assess (q : WakeQuery) : Wake.Result :=
  Wake.assess (Words.pair q.leader q.follower q.full q.timeMethod q.lead q.following q.startLo
    q.startHi q.nowLo q.nowHi)

/-- The queries of the wake guards of `Demos.ATC.Cases`, with the typed assessments that
those guards state, and the same aircraft or operation on both departures. -/
def wakeQueries : List (WakeQuery × Wake.Result) :=
  let base : WakeQuery := ⟨swiss, next, true, true, .A, .B, 99, 101, 280, 282⟩
  [(base, .holdUntil 281), ({base with nowLo := 281}, .intervalMet),
    ({base with lead := .B, nowLo := 220, nowHi := 220}, .holdUntil 221),
    ({base with lead := .D, nowLo := 221, nowHi := 221}, .intervalMet),
    ({base with lead := .C, following := .D}, .refer),
    ({base with lead := .C, following := .E}, .intervalMet),
    ({base with lead := .E, following := .I}, .intervalMet),
    ({base with timeMethod := false}, .refer), ({base with full := false}, .refer),
    ({base with follower := {next with runway := r4R}}, .refer),
    ({base with startLo := 101, startHi := 100}, .refer),
    ({base with nowLo := 100, nowHi := 102}, .refer),
    ({base with follower := {next with aircraft := swiss.aircraft}, nowLo := 281},
      .refer),
    ({base with follower := {next with operation := swiss.operation}, nowLo := 281},
      .refer)]

def emitWake (ws : List UInt64) : IO Unit := do
  let some result := wakeAnswer ws | throw <| IO.userError s!"not eleven words: {ws}"
  IO.println (line "wake" ws result)

def cases : IO Unit := do
  for ws in canonical ++ malformed do
    emit ws
  for (inputs, expected) in scenarioQueries do
    let decision := check fixture plan (run fixture plan inputs) (.cross dal29 false)
    let some result := answer (proposal inputs) | throw <| IO.userError "not nine words"
    unless decision == expected && (result == 1) == (decision == .accept) do
      throw <| IO.userError s!"scenario query {repr expected}: checker {repr decision}, word {result}"
    emit (proposal inputs)
  for ws in pairs ++ flags ++ categories ++ uncertain ++ reversed ++ large ++ procedures do
    emitWake ws
  for (q, expected) in wakeQueries do
    let some result := wakeAnswer q.words | throw <| IO.userError "not eleven words"
    unless q.assess == expected && (result == 1) == (expected == .intervalMet) do
      throw <| IO.userError
        s!"wake query {repr expected}: assessment {repr q.assess}, word {result}"
    emitWake q.words

end TestSupport.ATC.Cases
