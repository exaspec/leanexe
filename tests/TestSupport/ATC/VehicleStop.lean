module

public import Demos.ATC.VehicleStop
public import Demos.ATC.VehicleStopWords

@[expose] public section

/-! Cases of the post-stop export.  A reference host keeps the history of all events and, for each
listed visit, its words and state word.  It decodes each event's words by its own table
(`eventOf`), and takes the expected state word from `layout`, which sets bit `j` for each record
that the visit's evidence may stand for, with `j` the sum of 1 for the record of the previous
crossing, 2 for `Barred`, and 4 for `Violation` of that record, and the expected outcome words
from `judged` of `Barred` and `Violation`.  None of these reads `next`, `image`, `advance`, or a
mask.  Each scenario also states the words that it intends.

The raw cases call `observe` on state words that no listed history need reach.  The expected
state word there comes from `rawNext`, which maps each state of the mask through a record that
the specification gives that state (`representative`) and the item, and the expected outcome words
from the states of the expected mask.  They send every tag with exact, missing, and other names,
and refused binding words, previous-runway words, state words, tags, and runway words. -/

namespace TestSupport.ATC.VehicleStop

open Demos.ATC
open Demos.ATC.Convoy (Fact Binding)
open Demos.ATC.VehicleStop

def runwayW (a s : UInt64) : Runway := ⟨⟨a.toNat⟩, ⟨s.toNat⟩⟩

/-- The fact of each convoy tag, independently of the proofs' decoding. -/
def factOf (t a s : UInt64) : Fact :=
  match t.toNat with
  | 1 => .cross (runwayW a s) | 2 => .readback | 3 => .cancel | 4 => .acknowledge
  | 5 => .stopCall | 6 => .emergencyCall | 7 => .work (runwayW a s)
  | 8 => .workEnd (runwayW a s) | 9 => .cover (runwayW a s) | 10 => .restrict
  | 11 => .closed (runwayW a s) | 12 => .reopened (runwayW a s) | 13 => .loa (runwayW a s)
  | 14 => .rsaLoa (runwayW a s) | 15 => .radio | 16 => .radioLost | 17 => .prior
  | 18 => .proposed | 19 => .entered | 20 => .clear | 21 => .stopShort | 22 => .rsaEnter
  | 23 => .rsaExit | 24 => .siteActive | 25 => .siteClosed | 26 => .completionReport
  | _ => .stopReport

/-- The tags whose items name a runway. -/
def namesRunway (t : UInt64) : Bool := [1, 7, 8, 9, 11, 12, 13, 14, 28].contains t

/-- The event of the words of an unrefused call. -/
def eventOf (tag ep ek a s : UInt64) : Event UInt64 :=
  ⟨if ep = 0 then none else some ⟨ep.toNat⟩, if ek = 0 then none else some ek,
    if tag = 28 then .fresh (runwayW a s) else .fact (factOf tag a s)⟩

/-- A listed visit: its words, its binding, and its state word. -/
structure Visit where
  participant : UInt64
  key : UInt64
  airport : UInt64
  strip : UInt64
  previous : UInt64
  state : UInt64

def Visit.binding (v : Visit) : Binding UInt64 :=
  ⟨⟨v.key, ⟨⟨runwayW v.airport v.strip, ⟨1⟩⟩, ⟨v.participant.toNat⟩, ⟨1⟩⟩⟩, v.previous == 1⟩

def visit (participant key airport strip previous : UInt64) : Visit :=
  ⟨participant, key, airport, strip, previous, 1⟩

def codeOf : Outcome → UInt64
  | .met => 1
  | .failed => 2
  | .unknown => 3

/-- The index of the state of a record, from the specification's predicates. -/
def indexOf (b : Binding UInt64) (fs : List Item) : UInt64 :=
  (if Item.fact .prior ∈ fs then 1 else 0) + (if Barred b.runway b.predecessor fs then 2 else 0) +
    (if Violation b.runway b.predecessor fs then 4 else 0)

def layout (b : Binding UInt64) (es : List Evidence) : UInt64 :=
  (completions es).foldl (fun m fs => m ||| ((1 : UInt64) <<< indexOf b fs)) 0

def line (v : Visit) (tag ep ek a s : UInt64) (out : UInt64 × UInt64 × UInt64) : String :=
  let words := [v.participant, v.key, v.airport, v.strip, v.previous, v.state, tag, ep, ek, a, s]
  let args := " ".intercalate (words.map fun w => s!"i64:{w}")
  s!"atcVehicleStop|observe|list:i64,i64,i64|{args}|{out.1} {out.2.1} {out.2.2}|0|0"

def call (v : Visit) (tag ep ek a s : UInt64) (expected : UInt64 × UInt64 × UInt64) :
    IO Unit := do
  let result := Words.observe v.participant v.key v.airport v.strip v.previous v.state tag ep ek
    a s
  unless result == expected do
    throw <| IO.userError (s!"visit {v.key} state {v.state} tag {tag} names {ep} {ek} {a} {s}: " ++
      s!"expected {repr expected}, got {repr result}")
  IO.println (line v tag ep ek a s expected)

/-! ## Scenarios over a history of all participants -/

/-- The reference host: the history of all events and the listed visits. -/
structure Host where
  history : List (Event UInt64)
  visits : List Visit

/-- One event, sent to every listed visit, with the words that the scenario intends for the visit
with key `focus`. -/
def send (h : Host) (tag ep ek a s : UInt64) (focus : UInt64)
    (intended : UInt64 × UInt64 × UInt64) : IO Host := do
  let e := eventOf tag ep ek a s
  let history := h.history ++ [e]
  let mut visits := []
  for v in h.visits do
    let b := v.binding
    let es := evidence b history
    let expected := (layout b es, codeOf (judged (Barred b.runway b.predecessor) es),
      codeOf (judged (Violation b.runway b.predecessor) es))
    call v tag ep ek a s expected
    if v.key == focus && expected != intended then
      throw <| IO.userError
        s!"visit {v.key} tag {tag}: the specification gives {repr expected}, not {repr intended}"
    visits := visits ++ [{ v with state := expected.1 }]
  return ⟨history, visits⟩

def host (vs : List Visit) : Host := ⟨[], vs⟩

/-- The vehicle 7 on its visits 70 and 72 on runway A (1, 4), the vehicle 9 on visit 90 on A, and
the vehicle 8 on visit 80 on A after another runway. -/
def fleet : List Visit :=
  [visit 7 70 1 4 0, visit 7 72 1 4 0, visit 9 90 1 4 0, visit 8 80 1 4 1]

/-- Stopped work with an intervening reply, a fresh direction, an entry against the restriction,
and a permitted entry; the stop and the instructions to the vehicle 7 on visit 70 leave the other
visits unchanged. -/
def stoppedWork : IO Unit := do
  let mut h := host fleet
  h ← send h 7 7 70 1 4 70 (1, 1, 1)
  h ← send h 18 7 70 0 0 70 (1, 1, 1)
  h ← send h 5 7 70 0 0 70 (4, 2, 1)
  h ← send h 2 7 70 0 0 70 (4, 2, 1)
  h ← send h 18 7 70 0 0 70 (4, 2, 1)
  h ← send h 19 7 70 0 0 70 (64, 2, 2)
  h ← send h 28 7 70 1 4 70 (16, 1, 2)
  discard <| send h 19 7 70 0 0 70 (16, 1, 2)

/-- Coverage by work on C (2, 9), a stop, a fresh instruction to an unrelated vehicle, to the same
vehicle on another visit, and for runway B (1, 13), each without effect, an entry against the
restriction, a fresh instruction, and a permitted entry. -/
def coverage : IO Unit := do
  let mut h := host fleet
  h ← send h 9 7 70 2 9 70 (1, 1, 1)
  h ← send h 5 7 70 0 0 70 (4, 2, 1)
  h ← send h 28 9 90 1 4 70 (4, 2, 1)
  h ← send h 28 7 72 1 4 70 (4, 2, 1)
  h ← send h 28 7 70 1 13 70 (4, 2, 1)
  h ← send h 19 7 70 0 0 70 (64, 2, 2)
  h ← send h 28 7 70 1 4 70 (16, 1, 2)
  discard <| send h 19 7 70 0 0 70 (16, 1, 2)

/-- Repeated stops around a closure with its agreement, items that lift nothing, and a crossing
instruction that lifts the bar. -/
def repeated : IO Unit := do
  let mut h := host fleet
  h ← send h 11 7 70 1 4 70 (1, 1, 1)
  h ← send h 13 7 70 1 4 70 (1, 1, 1)
  h ← send h 5 7 70 0 0 70 (4, 2, 1)
  h ← send h 28 7 70 1 4 70 (1, 1, 1)
  h ← send h 5 7 70 0 0 70 (4, 2, 1)
  for t in [7, 9, 10, 3, 13, 11, 14, 8, 12, 6, 2, 4, 21, 26, 27, 15, 16, 20, 22, 23, 24, 25] do
    let a := if namesRunway t then 1 else 0
    let s := if namesRunway t then 4 else 0
    h ← send h t 7 70 a s 70 (4, 2, 1)
  h ← send h 1 7 70 1 4 70 (1, 1, 1)
  discard <| send h 19 7 70 0 0 70 (1, 1, 1)

/-- An incomplete record: instructions with a missing visit, participant, airport, or strip word
leave the rule unknown, and the entry is possibly a violation. -/
def incomplete : IO Unit := do
  let mut h := host fleet
  h ← send h 7 7 70 1 4 70 (1, 1, 1)
  h ← send h 5 7 70 0 0 70 (4, 2, 1)
  h ← send h 28 7 0 1 4 70 (5, 3, 1)
  h ← send h 28 0 70 1 4 70 (5, 3, 1)
  h ← send h 28 7 70 0 4 70 (5, 3, 1)
  h ← send h 1 7 70 1 0 70 (5, 3, 1)
  h ← send h 28 9 70 1 4 70 (5, 3, 1)
  h ← send h 19 7 70 0 0 70 (65, 3, 3)
  h ← send h 28 7 70 1 4 70 (17, 1, 3)
  h ← send h 5 0 0 0 0 70 (85, 3, 3)
  discard <| send h 19 0 70 0 0 70 (85, 3, 3)

/-- The vehicle 8 crossed another runway first: a premature crossing instruction lifts nothing,
and after the record of the previous crossing a crossing instruction lifts the bar. -/
def premature : IO Unit := do
  let mut h := host fleet
  h ← send h 5 8 80 0 0 80 (4, 2, 1)
  h ← send h 1 8 80 1 4 80 (4, 2, 1)
  h ← send h 17 8 80 0 0 80 (8, 2, 1)
  h ← send h 1 8 80 1 0 80 (10, 3, 1)
  h ← send h 1 8 80 1 4 80 (2, 1, 1)
  h ← send h 19 8 80 0 0 80 (2, 1, 1)
  discard <| send h 28 8 80 1 4 80 (2, 1, 1)

/-- Stops to the vehicle 9 and to the vehicle 7 on its visit 72, and a readback by the vehicle 9,
leave the visit 70 unbarred; then a group instruction, recorded once for each addressed visit,
lifts each bar through its own event. -/
def group : IO Unit := do
  let mut h := host fleet
  h ← send h 5 9 90 0 0 70 (1, 1, 1)
  h ← send h 5 7 72 0 0 70 (1, 1, 1)
  h ← send h 2 9 90 0 0 70 (1, 1, 1)
  h ← send h 5 7 70 0 0 70 (4, 2, 1)
  h ← send h 28 9 90 1 4 90 (1, 1, 1)
  h ← send h 28 7 70 1 4 70 (1, 1, 1)
  discard <| send h 19 7 70 0 0 70 (1, 1, 1)

/-- A route that the host cannot tell: the visit 80 under both bindings, whose outcomes differ
after the first crossing instruction. -/
def route : IO Unit := do
  let mut h := host [visit 8 80 1 4 1, visit 8 80 1 4 0]
  for (t, a, s) in [(5, 0, 0), (1, 1, 4), (17, 0, 0), (1, 1, 0), (1, 1, 4), (19, 0, 0)] do
    h ← send h t 8 80 a s 0 (0, 0, 0)

/-- Attribution: another participant with no visit and the same participant on another visit
change nothing, and another participant with the visit's key leaves the rule unknown. -/
def attribution : IO Unit := do
  let mut h := host fleet
  h ← send h 5 7 70 0 0 70 (4, 2, 1)
  h ← send h 28 9 0 1 4 70 (4, 2, 1)
  h ← send h 28 7 72 1 4 70 (4, 2, 1)
  h ← send h 28 9 70 1 4 70 (5, 3, 1)
  discard <| send h 19 7 70 0 0 70 (65, 3, 3)

/-- Missing and contradictory names, each from a state that it changes. -/
def missing : IO Unit := do
  let mut h := host fleet
  h ← send h 28 7 70 1 4 70 (1, 1, 1)
  h ← send h 5 9 70 0 0 70 (5, 3, 1)
  h ← send h 28 7 70 1 4 70 (1, 1, 1)
  h ← send h 5 7 70 0 0 70 (4, 2, 1)
  h ← send h 28 0 70 1 4 70 (5, 3, 1)
  discard <| send h 19 0 70 0 0 70 (69, 3, 3)

def scenarios : IO Unit := do
  stoppedWork
  coverage
  repeated
  attribution
  missing
  incomplete
  premature
  group
  route

/-! ## Raw words -/

def top : UInt64 := 18446744073709551615

/-- A record that the specification gives the state `j`: an entry while barred for bit 4, a stop
for bit 2, and the record of the previous crossing for bit 1. -/
def representative (r0 : Runway) (j : UInt64) : List Item :=
  (if j &&& 4 != 0 then [.fact .stopCall, .fact .entered] else []) ++
    (if j &&& 4 != 0 && j &&& 2 == 0 then [.fresh r0] else []) ++
    (if j &&& 2 != 0 then [.fact .stopCall] else []) ++
    (if j &&& 1 != 0 then [.fact .prior] else [])

/-- The expected mask after a call, from the states of the mask `m`. -/
def rawNext (b : Binding UInt64) (m : UInt64) (e : Option Evidence) : UInt64 :=
  (List.range 8).foldl (fun acc j =>
    let j := j.toUInt64
    if (m >>> j) &&& 1 == 0 then acc
    else
      let fs := representative b.runway j
      match e with
      | none => acc ||| ((1 : UInt64) <<< indexOf b fs)
      | some (.known i) => acc ||| ((1 : UInt64) <<< indexOf b (fs ++ [i]))
      | some (.unclear i) =>
        acc ||| ((1 : UInt64) <<< indexOf b fs) ||| ((1 : UInt64) <<< indexOf b (fs ++ [i])))
    0

/-- The outcome code of the mask's states with bit `bit`. -/
def rawOutcome (m bit : UInt64) : UInt64 :=
  let states := (List.range 8).filter fun j => (m >>> j.toUInt64) &&& 1 == 1
  if states.all (fun j => j.toUInt64 &&& bit == 0) then 1
  else if states.all (fun j => j.toUInt64 &&& bit != 0) then 2 else 3

def raw (v : Visit) (tag ep ek a s : UInt64) : IO Unit := do
  let b := v.binding
  let e := (eventOf tag ep ek a s).evidence b
  let n := rawNext b v.state e
  call v tag ep ek a s (n, rawOutcome n 2, rawOutcome n 4)

def refused (v : Visit) (tag ep ek a s : UInt64) : IO Unit :=
  call v tag ep ek a s (v.state, 0, 0)

/-- Every tag with exact, missing, and other names, from several masks, and every refusal. -/
def rawWords : IO Unit := do
  let base := visit 7 70 1 4 0
  for m in [1, 2, 4, 5, 8, 10, 16, 64, 85, 170, 255] do
    for previous in [0, 1] do
      let v := { base with state := m, previous := previous }
      for t in (List.range 28).map (·.toUInt64 + 1) do
        let runways : List (UInt64 × UInt64) :=
          if namesRunway t then [(1, 4), (0, 4), (1, 0), (0, 0), (1, 13), (2, 4), (top, top)]
          else [(0, 0)]
        for (a, s) in runways do
          for (ep, ek) in [(7, 70), (0, 70), (7, 0), (0, 0), (9, 70), (7, 72), (9, 0), (0, 72),
              (9, 72), (top, top)] do
            raw v t ep ek a s
  -- Refused binding words, previous-runway words, state words, tags, and runway words.
  refused (visit 0 70 1 4 0) 5 7 70 0 0
  refused (visit 7 0 1 4 0) 5 7 70 0 0
  refused (visit 7 70 0 4 0) 5 7 70 0 0
  refused (visit 7 70 1 0 0) 5 7 70 0 0
  refused (visit 7 70 1 4 2) 5 7 70 0 0
  refused (visit 7 70 1 4 top) 5 7 70 0 0
  refused { base with state := 0 } 5 7 70 0 0
  refused { base with state := 256 } 5 7 70 0 0
  refused { base with state := top } 5 7 70 0 0
  refused base 0 7 70 0 0
  refused base 29 7 70 0 0
  refused base top 7 70 0 0
  for t in [2, 3, 4, 5, 6, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] do
    refused base t 7 70 1 0
    refused base t 7 70 0 4
    refused { base with state := 255 } t 7 70 top top

def cases : IO Unit := do
  scenarios
  rawWords

end TestSupport.ATC.VehicleStop
