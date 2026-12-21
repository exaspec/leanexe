module

public import Demos.ATC.LaneExport

@[expose] public section

/-! Cases of the lane module.  A reference host keeps the source state beside the state words and
makes the calls of `Demos.ATC.Lane.Calls` for each event, with a `currentBlocker` call before each
proposal: for a proposal, one `pickStep` per listed request from the neutral choice and `grant`
with the last choice; for any other event, `event`.  A request's reply is compared with the first
failed field of `Eligible`, and a proposal's final choice with the first entry of its list for
which every field of `Eligible` holds, both computed here from the specification's fields.  The
state words, the blocker codes, and the grant and event replies are compared with the source
`step` and `blocker`, whose agreement with the specification `Demos.ATC.Lane.series` proves.
Malformed raw words take their expected results from the word-level rules: the words as received
and code 12, 13, 14, or 15.  Each scenario also states the reply that it intends. -/

namespace TestSupport.ATC.Lane

open Demos.ATC.Lane Demos.ATC.Lane.Cases

def top : UInt64 := 18446744073709551615

instance (c : Clock) (x : Request) : Decidable (x.Fresh c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The first failed field of `Eligible`, in the order of its fields, as a code, and 0 when every
field holds. -/
def expectedCode (c : Clock) (x : Request) : UInt64 :=
  if x.id = 0 then 4
  else if x.clearance ≠ .entry then 5
  else if x.located ≠ true then 6
  else if x.vehicle ≠ true then 7
  else if x.ranked ≠ true then 8
  else if x.exit ≠ .free then 9
  else if ¬ x.Fresh c then 10
  else 0

/-- The first entry of the list for which every field of `Eligible` holds. -/
def firstEligible (c : Clock) (q : List Request) : Option Request :=
  q.find? fun x => expectedCode c x == 0

def kinds (n : Nat) : String :=
  if n = 1 then "i64" else "list:" ++ ",".intercalate (List.replicate n "i64")

def line (name : String) (args results : List UInt64) : String :=
  let a := " ".intercalate (args.map fun v => s!"i64:{v}")
  let r := " ".intercalate (results.map toString)
  s!"atcLane|{name}|{kinds results.length}|{a}|{r}|0|0"

def check {α : Type} [BEq α] [Repr α] (what : String) (expected result : α) : IO Unit := do
  unless result == expected do
    throw <| IO.userError s!"{what}: expected {repr expected}, got {repr result}"

def pickCase (c : Clock) (ch : ChoiceWords) (x : RequestWords) (expected : ChoiceWords × UInt64) :
    IO Unit := do
  check s!"pickStep {repr x}" expected (pickStep c ch x)
  IO.println (line "pickStep" (c.list ++ ch.list ++ x.list) (expected.1.list ++ [expected.2]))

def blockerCase (s : StateWords) (expected : UInt64) : IO Unit := do
  check s!"currentBlocker {repr s}" expected (currentBlocker s)
  IO.println (line "currentBlocker" s.list [expected])

def grantCase (s : StateWords) (ch : ChoiceWords) (expected : StateWords × UInt64) : IO Unit := do
  check s!"grant {repr s} {repr ch}" expected (grant s ch)
  IO.println (line "grant" (s.list ++ ch.list) (expected.1.list ++ [expected.2]))

def eventCase (s : StateWords) (e : EventWords) (expected : StateWords × UInt64) : IO Unit := do
  check s!"event {repr s} {repr e}" expected (event s e)
  IO.println (line "event" (s.list ++ e.list) (expected.1.list ++ [expected.2]))

structure Host where
  state : State
  words : StateWords

def start : Host := ⟨initial, neutralState⟩

/-- A proposal through the reference host: the blocker call, one pick call per listed request,
and the grant call.  `reply` is the grant reply that the scenario intends. -/
def propose (h : Host) (c : Clock) (q : List Request) (reply : UInt64) : IO Host := do
  check "state words" (encodeState h.state) h.words
  blockerCase h.words (blocker h.state).code
  let mut ch := neutralChoice
  for x in q do
    let code := expectedCode c x
    let next : ChoiceWords := if ch.id == 0 && code == 0 then ⟨x.id, endWord x.side⟩ else ch
    pickCase c ch x.words (next, code)
    ch := next
  let first : ChoiceWords := match firstEligible c q with
    | some x => ⟨x.id, endWord x.side⟩
    | none => neutralChoice
  check "final choice" first ch
  let next := step h.state (.propose c q)
  let expected := (encodeState next,
    if blocker h.state = .ok then (if ch.id = 0 then (11 : UInt64) else 0)
    else (blocker h.state).code)
  grantCase h.words ch expected
  check "intended grant reply" reply expected.2
  return ⟨next, expected.1⟩

/-- An event other than a proposal through the reference host.  `reply` is the reply that the
scenario intends. -/
def apply (h : Host) (e : Event) (reply : UInt64) : IO Host := do
  check "state words" (encodeState h.state) h.words
  let some w := e.words | throw <| IO.userError "a proposal has no event words"
  let next := step h.state e
  let code : UInt64 := match e with
    | .exit _ _ => if h.state.holder ≠ 0 ∧ next.holder = 0 then 0 else 16
    | _ => 0
  eventCase h.words w (encodeState next, code)
  check "intended event reply" reply code
  return ⟨next, encodeState next⟩

/-- Both exits blocked, the passing place, both directions, and a repeated old exit: the example
of `Demos.ATC.Lane.Cases.passing_words`. -/
def passing : IO Unit := do
  let mut h := start
  h ← apply h .reopen 0
  h ← propose h clock [tugBlocked, vanBlocked] 11
  h ← propose h clock [vanBlocked, tug] 0
  h ← apply h (.exit 7 .b) 0
  h ← propose h clock [van] 0
  h ← apply h (.exit 7 .b) 16
  discard <| apply h (.exit 9 .a) 0

/-- A segment entering service is closed; each direction is served; the opposite direction is
refused while the segment is held. -/
def directions : IO Unit := do
  let mut h := start
  h ← propose h clock [tug, van] 1
  h ← apply h .reopen 0
  h ← propose h clock [van, tug] 0
  h ← propose h clock [tug] 3
  h ← apply h (.exit 9 .a) 0
  h ← propose h clock [tug] 0
  h ← propose h clock [van] 3
  h ← apply h (.exit 7 .b) 0
  discard <| propose h clock [van] 0

/-- Closing and reopening keep the holder; only its exit frees the segment. -/
def closing : IO Unit := do
  let mut h := start
  h ← apply h .reopen 0
  h ← propose h clock [tug] 0
  h ← apply h .close 0
  h ← propose h clock [van] 1
  h ← apply h (.exit 7 .a) 16
  h ← apply h .reopen 0
  h ← propose h clock [van] 3
  h ← apply h .close 0
  h ← apply h (.exit 7 .b) 0
  h ← propose h clock [van] 1
  h ← apply h .reopen 0
  discard <| propose h clock [van] 0

/-- Exits that name an earlier movement, another identity, or the holder's entry end leave the
holder; a second exit of the same movement finds no holder. -/
def releases : IO Unit := do
  let mut h := start
  h ← apply h .reopen 0
  h ← propose h clock [tug] 0
  h ← apply h (.exit 7 .b) 0
  h ← propose h clock [van] 0
  h ← apply h (.exit 7 .b) 16
  h ← apply h (.exit 11 .a) 16
  h ← apply h (.exit 9 .b) 16
  h ← apply h (.exit 0 .a) 16
  h ← apply h (.exit 9 .a) 0
  discard <| apply h (.exit 9 .a) 16

/-- Each missing fact gives its code, qualification, priority, and timing included; a list of
such requests grants nothing, and an eligible request after them is selected. -/
def missing : IO Unit := do
  let bad : List Request :=
    [{ tug with clearance := .pushback }, { tug with clearance := .none },
      { tug with located := false }, { tug with vehicle := false }, { tug with ranked := false },
      { tug with exit := .unknown }, tugBlocked, { tug with asOf := 60 },
      { tug with asOf := 101 }, { tug with id := 0 }]
  let mut h := start
  h ← apply h .reopen 0
  h ← propose h clock bad 11
  h ← propose h clock (bad ++ [van]) 0
  h ← apply h (.exit 9 .a) 0
  discard <| propose h clock [] 11

/-- Freshness at the bounds of the word range. -/
def timing : IO Unit := do
  let cases : List (Clock × UInt64) :=
    [(⟨100, 30⟩, 100), (⟨100, 30⟩, 70), (⟨100, 30⟩, 69), (⟨100, 30⟩, 101), (⟨100, 0⟩, 100),
      (⟨100, 0⟩, 99), (⟨top, top⟩, 0), (⟨top, 0⟩, top), (⟨top - 1, top⟩, top), (⟨0, top⟩, 0),
      (⟨0, 0⟩, 1)]
  for (c, asOf) in cases do
    let x := { tug with asOf := asOf }
    let mut h := start
    h ← apply h .reopen 0
    discard <| propose h c [x] (if expectedCode c x == 0 then 0 else 11)

/-- A sighting withholds the segment, keeps the holder, and survives the holder's exit until a
clear. -/
def incursion : IO Unit := do
  let mut h := start
  h ← apply h .reopen 0
  h ← apply h .sight 0
  h ← propose h clock [tug] 2
  h ← apply h .clear 0
  h ← propose h clock [tug] 0
  h ← apply h .sight 0
  h ← apply h (.exit 7 .b) 0
  h ← propose h clock [van] 2
  h ← apply h .clear 0
  discard <| propose h clock [van] 0

/-- The first eligible entry wins, and a later eligible entry does not replace it; large
identities. -/
def order : IO Unit := do
  let big : Request := { van with id := top }
  let mut h := start
  h ← apply h .reopen 0
  h ← propose h clock [vanBlocked, tug₂, tug, big] 0
  h ← apply h (.exit 11 .b) 0
  h ← propose h clock [big, tug] 0
  h ← apply h (.exit top .b) 16
  h ← apply h (.exit top .a) 0
  discard <| propose h clock [tugBlocked, tugBlocked, tug₃] 0

/-- Every canonical state with each event and with grants of an empty and a nonempty choice. -/
def states : IO Unit := do
  for closed in [false, true] do
    for intruded in [false, true] do
      for side in [End.a, End.b] do
        for holder in [0, 7, top] do
          let t : State := ⟨closed, holder, side, intruded⟩
          let s := encodeState t
          blockerCase s (blocker t).code
          for ch in [Choice.none, ⟨9, .b⟩, ⟨top, .a⟩] do
            grantCase s (encodeChoice ch) (encodeState (admit t ch),
              if blocker t = .ok then (if ch.id = 0 then 11 else 0) else (blocker t).code)
          for e in [Event.close, .reopen, .sight, .clear, .exit holder side.other,
              .exit holder side, .exit 9 side.other] do
            discard <| apply ⟨t, s⟩ e (match e with
              | .exit _ _ => if t.holder ≠ 0 ∧ (step t e).holder = 0 then 0 else 16
              | _ => 0)

/-- Malformed words return the words as received with code 12, 13, 14, or 15. -/
def malformed : IO Unit := do
  let x := tug.words
  let badRequests : List RequestWords :=
    [{ x with side := 2 }, { x with clearance := 3 }, { x with located := 2 },
      { x with vehicle := top }, { x with ranked := 2 }, { x with exit := 3 },
      { x with side := top, exit := top }]
  for r in badRequests do
    pickCase clock neutralChoice r (neutralChoice, 12)
    pickCase clock ⟨7, 0⟩ r (⟨7, 0⟩, 12)
  for ch in [(⟨0, 2⟩ : ChoiceWords), ⟨7, top⟩] do
    pickCase clock ch x (ch, 13)
    pickCase clock ch { x with side := 2 } (ch, 13)
    grantCase ⟨0, 0, 0, 0⟩ ch (⟨0, 0, 0, 0⟩, 13)
  let badStates : List StateWords :=
    [⟨2, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 7, 0, top⟩, ⟨top, top, top, top⟩]
  for s in badStates do
    blockerCase s 14
    grantCase s ⟨7, 0⟩ (s, 14)
    grantCase s ⟨0, 2⟩ (s, 14)
    eventCase s ⟨0, 0, 0⟩ (s, 14)
    eventCase s ⟨9, 9, 9⟩ (s, 14)
  let badEvents : List EventWords :=
    [⟨5, 0, 0⟩, ⟨top, 0, 0⟩, ⟨2, 7, 2⟩, ⟨0, 1, 0⟩, ⟨1, 0, 1⟩, ⟨3, 7, 0⟩, ⟨4, 0, top⟩]
  for e in badEvents do
    eventCase ⟨0, 7, 0, 0⟩ e (⟨0, 7, 0, 0⟩, 15)

def cases : IO Unit := do
  passing
  directions
  closing
  releases
  missing
  timing
  incursion
  order
  states
  malformed

end TestSupport.ATC.Lane
