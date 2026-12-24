module

public import Demos.ATC.Rescue
public import Demos.ATC.RescueWords

@[expose] public section

/-! Cases of the rescue coverage export.  A reference host keeps each record, derives the words of
each call from it by its own tables (`itemWords`, `lapseWords`, `drillWords`), and takes the
expected outcome words from the specification's predicates, `Ready`, `Operation`, `Emergency`,
`Response`, `Restoration`, `Restriction`, and `Demo`, through `codeWhere`, which requires exactly
one outcome.  The expected state words come from the record too: the conditions word from
`status`, the loss words from the kinds of events and the outcomes, and each view's words from
the demonstration in progress, which the host finds itself (`lastAlarm`).  None of these reads
the export functions' internal steps.  A quantifier over a roster of words is decided with
`List.any` and `List.all`: `decide` on `∃ k ∈ roster, P k` with `k : UInt64` finds the instance
`UInt64.instDecidableExists`, which enumerates every word.  Each scenario also states the outcome
words that it intends.  The raw cases send refused words and conditions words that no scenario
reaches. -/

namespace TestSupport.ATC.Rescue

open Demos.ATC.Rescue

def outcomes : List Outcome := [.met, .failed, .pending, .unknown, .inconsistent]

def codeOf : Outcome → UInt64
  | .met => 1 | .failed => 2 | .pending => 3 | .unknown => 4 | .inconsistent => 5

/-- The code of the one outcome that `P` gives, and 0 when it gives none or several. -/
def codeWhere (P : Outcome → Prop) [DecidablePred P] : UInt64 :=
  match outcomes.filter fun o => decide (P o) with
  | [o] => codeOf o
  | _ => 0

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def results (ws : List UInt64) : String := " ".intercalate (ws.map toString)

def check (what : String) (expected result : List UInt64) : IO Unit := do
  unless expected == result do
    throw <| IO.userError s!"{what}: expected {expected}, got {result}"

/-! ## The operational record -/

def conditionIndex : Condition → UInt64
  | .procedures => 0 | .recall => 1 | .published => 2 | .informed => 3

def evidenceCode : Evidence → UInt64
  | .unknown => 0 | .established => 1 | .absent => 2

def indexCode : Option Nat → UInt64
  | none => 0 | some n => n.toUInt64

def provisionCode : Option Nat → UInt64
  | none => 0 | some 0 => 6 | some n => n.toUInt64

def truthCode : Option Bool → UInt64
  | none => 0 | some true => 1 | some false => 2

/-- The words of an item: tag, x, y, z. -/
def itemWords : Change → List UInt64
  | .condition c e => [conditionIndex c + 1, evidenceCode e, 0, 0]
  | .operation r l p => [5, indexCode r, indexCode l, provisionCode p]
  | .emergency a b c => [6, truthCode a, truthCode b, truthCode c]

/-- The conditions word of a record: each condition's evidence in force in its two bits. -/
def conditionsWord (rs : List Change) : UInt64 :=
  [Condition.procedures, .recall, .published, .informed].foldl
    (fun w c => w + (evidenceCode (status c rs) <<< (2 * conditionIndex c))) 0

def replyOf (pre : List Change) : Change → UInt64
  | x@(.condition _ _) => codeWhere (Ready (pre ++ [x]))
  | .operation r l p => codeWhere (Operation r l p (ready pre))
  | .emergency a b c => codeWhere (Emergency a b c)

def capabilityCall (s : UInt64) (item : List UInt64) (expected : List UInt64) : IO Unit := do
  let result := match item with
    | [tag, x, y, z] => Words.capability s tag x y z
    | _ => (0, 0)
  check s!"capability {s} {item}" expected [result.1, result.2]
  IO.println s!"atcRescue|capability|list:i64,i64|{args (s :: item)}|{results expected}|0|0"

/-- One item of the operational record, with the reply that the scenario intends. -/
def operate (pre : List Change) (x : Change) (intended : UInt64) : IO (List Change) := do
  let expected := [conditionsWord (pre ++ [x]), replyOf pre x]
  unless expected[1]! == intended do
    throw <| IO.userError s!"{repr x}: the specification replies {expected[1]!}, not {intended}"
  capabilityCall (conditionsWord pre) (itemWords x) expected
  return pre ++ [x]

def allFour (e : Evidence) : List (Change × UInt64) :=
  [(.condition .procedures .established, 4), (.condition .recall .established, 4),
    (.condition .published .established, 4),
    (.condition .informed e, if e == .established then 1 else if e == .absent then 2 else 4)]

def operations : IO Unit := do
  -- A reduction to the group of the longest aircraft needs every condition of (d), and each
  -- operation is judged on its own evidence.
  for (e, reduced) in [(Evidence.established, (1 : UInt64)), (.absent, 2), (.unknown, 4)] do
    let mut pre := []
    for (x, r) in allFour e do
      pre ← operate pre x r
    pre ← operate pre (.operation (some 4) (some 2) (some 2)) reduced
    pre ← operate pre (.operation (some 4) (some 3) (some 2)) 2
    pre ← operate pre (.operation (some 4) (some 4) (some 4)) 1
    pre ← operate pre (.operation (some 1) (some 1) none) 4
    pre ← operate pre (.operation (some 1) (some 1) (some 0)) 2
    pre ← operate pre (.operation (some 3) (some 1) (some 0)) 2
    pre ← operate pre (.operation none (some 2) (some 5)) 1
    pre ← operate pre (.operation none (some 2) (some 3)) (if e == .established then 1 else 4)
    discard <| operate pre (.operation (some 2) none (some 1)) (if e == .absent then 2 else 4)
  -- The latest evidence of a condition is in force.
  let mut pre := []
  for (x, r) in allFour .established do
    pre ← operate pre x r
  pre ← operate pre (.condition .recall .absent) 2
  pre ← operate pre (.operation (some 4) (some 2) (some 2)) 2
  pre ← operate pre (.condition .recall .established) 1
  discard <| operate pre (.operation (some 4) (some 2) (some 2)) 1
  -- Emergencies.
  for (a, b, c, r) in [(some true, some true, some true, (1 : UInt64)),
      (some true, some true, none, 4), (some true, some false, some true, 2),
      (some true, none, some false, 2), (some false, some false, some false, 1),
      (none, some true, some true, 1), (none, some false, some true, 4), (none, none, none, 4)] do
    discard <| operate [] (.emergency a b c) r

/-! ## The record of one loss -/

def lapseWords : Lapse → UInt64 × UInt64
  | .lost => (1, 0) | .restored => (2, 0) | .available => (3, 0) | .unavailable => (4, 0)
  | .regional => (5, 0) | .carriers each => (6, if each then 1 else 0) | .due => (7, 0)
  | .authorized => (8, 0) | .operation c => (9, truthCode c) | .clock => (10, 0)

def bitOf (b : Bool) (n : UInt64) : UInt64 := if b then n else 0

/-- The findings of a record. -/
def findingsOf (rs : List (Lapse × UInt64)) : List UInt64 :=
  [codeWhere (Response rs), codeWhere (Restoration rs), codeWhere (Restriction rs)]

/-- The state words of a record that is not broken: the times, a bit for each kind of evidence,
and the phases of the three outcomes.  The response's phase comes from the predicates that
`Response` reads, since `Response` itself is inconsistent for contradictory availability. -/
def lossState (rs : List (Lapse × UInt64)) : List UInt64 :=
  let has (k : Lapse) := decide (k ∈ rs.map (·.1))
  let flags := bitOf (!rs.isEmpty) 1 + bitOf (has .restored) 2 + bitOf (has .available) 4 +
    bitOf (has .unavailable) 8 + bitOf (has .regional) 16 +
    bitOf (has (.carriers true) || has (.carriers false)) 32 + bitOf (has (.carriers true)) 64 +
    bitOf (has .authorized) 128
  let response : UInt64 :=
    if Answered (beforeDue rs) then 1
    else if Passed rs then (if MayAnswer (beforeDue rs) then 3 else 2) else 0
  let restoration := match codeWhere (Restoration rs) with
    | 1 => 1 | 2 => 2 | _ => 0
  let restriction := match codeWhere (Restriction rs) with
    | 2 => 1 | 4 => 2 | _ => 0
  [(rs.head?.map (·.2)).getD 0, (rs.getLast?.map (·.2)).getD 0, flags,
    response + restoration * 4 + restriction * 16]

def lossCall (state : List UInt64) (tag t v : UInt64) (expected : List UInt64) : IO Unit := do
  let result := match state with
    | [st, la, fl, ph] => Words.loss st la fl ph tag t v
    | _ => (0, 0, 0, 0, 0, 0, 0)
  check s!"loss {state} {tag} {t} {v}" expected [result.1, result.2.1, result.2.2.1,
    result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2.1, result.2.2.2.2.2.2]
  IO.println s!"atcRescue|loss|list:i64,i64,i64,i64,i64,i64,i64|{args (state ++ [tag, t, v])}|{
    results expected}|0|0"

/-- The events of one record in order, with the findings that the scenario intends after each.
A broken record keeps the state words of its first break, with the conflict bit, and its findings
are 5. -/
def lossRecord (events : List (Lapse × UInt64 × List UInt64)) : IO Unit := do
  let mut rs : List (Lapse × UInt64) := []
  let mut state : List UInt64 := [0, 0, 0, 0]
  for (k, t, intended) in events do
    let next := rs ++ [(k, t)]
    let f := findingsOf next
    unless f == intended do
      throw <| IO.userError s!"{repr next}: the specification gives {f}, not {intended}"
    let (tag, v) := lapseWords k
    if decide (Broken next) then
      let result := match state with
        | [st, la, fl, ph] => Words.loss st la fl ph tag t v
        | _ => (0, 0, 0, 0, 0, 0, 0)
      let words := [result.1, result.2.1, result.2.2.1, result.2.2.2.1]
      unless words[2]! &&& 256 != 0 do
        throw <| IO.userError s!"{repr next}: no conflict bit in {words}"
      if decide (Broken rs) then
        check s!"{repr next}: a contradictory record's words" state words
      lossCall state tag t v (words ++ f)
      state := words
    else
      let expected := lossState next ++ f
      lossCall state tag t v expected
      state := lossState next
    rs := next

def losses : IO Unit := do
  -- The notices of (g)(3), each alone, both, and with a replacement immediately available.
  lossRecord [(.lost, 1000, [3, 3, 3]), (.unavailable, 1100, [3, 3, 3]),
    (.regional, 1200, [3, 3, 3]), (.due, 1800, [2, 3, 3])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.unavailable, 1100, [3, 3, 3]),
    (.carriers true, 1200, [3, 3, 3]), (.due, 1800, [2, 3, 3])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.unavailable, 1100, [3, 3, 3]),
    (.regional, 1200, [3, 3, 3]), (.carriers false, 1300, [3, 3, 3]), (.due, 1800, [4, 3, 3]),
    (.carriers true, 1900, [4, 3, 3])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.available, 1100, [3, 3, 3]),
    (.regional, 1200, [3, 3, 3]), (.carriers true, 1300, [3, 3, 3]), (.due, 1800, [2, 3, 3])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.regional, 1200, [3, 3, 3]),
    (.carriers true, 1300, [3, 3, 3]), (.unavailable, 1400, [1, 3, 3]),
    (.due, 1800, [1, 3, 3])]
  -- A later restoration repairs no failed duty, and restoration counts at 48 hours exactly.
  lossRecord [(.lost, 1000, [3, 3, 3]), (.due, 1600, [2, 3, 3]), (.restored, 5000, [2, 1, 1])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.restored, 173800, [1, 1, 1])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.restored, 173801, [2, 2, 1])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.clock, 173800, [3, 3, 3]),
    (.clock, 173801, [2, 2, 3]), (.restored, 173900, [2, 2, 1])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.regional, 1200, [3, 3, 3]),
    (.carriers false, 1300, [3, 3, 3]), (.clock, 173801, [4, 2, 3]),
    (.unavailable, 173900, [4, 2, 3]), (.carriers true, 174000, [4, 2, 3])]
  -- The restriction after the window, and an authorization.
  lossRecord [(.lost, 1000, [3, 3, 3]), (.unavailable, 1100, [3, 3, 3]),
    (.regional, 1200, [3, 3, 3]), (.carriers true, 1300, [1, 3, 3]),
    (.operation (some false), 2000, [1, 3, 3]), (.operation (some true), 180000, [1, 2, 3]),
    (.operation none, 180100, [1, 2, 4]), (.operation (some false), 180200, [1, 2, 2]),
    (.operation none, 180300, [1, 2, 2]), (.restored, 190000, [1, 2, 2])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.authorized, 100000, [3, 3, 1]),
    (.operation (some false), 180000, [2, 2, 1])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.operation (some false), 180000, [2, 2, 2]),
    (.restored, 190000, [2, 2, 2]), (.authorized, 190100, [2, 2, 2])]
  -- Contradictions: a second loss, a decreasing time, both availability findings, and an event
  -- before the loss.
  lossRecord [(.lost, 1000, [3, 3, 3]), (.lost, 1100, [5, 5, 5]), (.restored, 1200, [5, 5, 5])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.regional, 900, [5, 5, 5]), (.restored, 1200, [5, 5, 5])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.available, 1100, [3, 3, 3]),
    (.unavailable, 1200, [5, 3, 3]), (.restored, 1300, [5, 1, 1])]
  lossRecord [(.lost, 1000, [3, 3, 3]), (.operation (some false), 180000, [2, 2, 2]),
    (.available, 180100, [2, 2, 2]), (.unavailable, 180200, [5, 2, 2])]
  lossRecord [(.regional, 900, [5, 5, 5]), (.lost, 1000, [5, 5, 5])]

/-! ## Demonstrations -/

def drillWords : Drill UInt64 → UInt64 × UInt64
  | .alarm => (1, 0) | .arrive v => (2, v.getD 0) | .apply v => (3, v.getD 0) | .clock => (4, 0)

/-- The demonstration in progress: the event before the last alarm, the alarm's time, and the
events after it. -/
def lastAlarm (rs : List (Drill UInt64 × UInt64)) :
    Option (List (Drill UInt64 × UInt64) × UInt64 × List (Drill UInt64 × UInt64)) :=
  match (rs.zipIdx.filter fun p => p.1.1 == .alarm).getLast? with
  | none => none
  | some (x, i) => some ((rs.take i).getLast?.toList, x.2, rs.drop (i + 1))

/-- The view words of the listed vehicle `k` after a record. -/
def viewOf (rs : List (Drill UInt64 × UInt64)) (k : UInt64) : List UInt64 :=
  let last := (rs.getLast?.map (·.2)).getD 0
  match lastAlarm rs with
  | none => [0, last, bitOf (decide (Stray rs [k])) 2]
  | some (prev, a, seg) =>
    [a, last, 1 + bitOf (decide (¬Ordered (prev ++ (.alarm, a) :: seg) ∨ Unmatched seg k)) 2 +
      bitOf (decide (Unidentified seg a 180)) 4 + bitOf (decide (Unidentified seg a 240)) 8 +
      bitOf (decide (.arrive (some k) ∈ seg.map (·.1))) 16 +
      bitOf (decide (Applies seg k fun _ => True)) 32 + bitOf (decide (Within seg a k 180)) 64 +
      bitOf (decide (Within seg a k 240)) 128 + bitOf (decide (Covers seg a 180)) 256 +
      bitOf (decide (Covers seg a 240)) 512]

/-- The tally words of a roster after a record. -/
def tallyOf (rs : List (Drill UInt64 × UInt64)) (roster : List UInt64) : List UInt64 :=
  let last := (rs.getLast?.map (·.2)).getD 0
  if roster.isEmpty then [0, 0, 0]
  else match lastAlarm rs with
    | none => [0, last, 1 + bitOf (decide (Stray rs roster)) 4]
    | some (prev, a, seg) =>
      [a, last, 1 + 2 +
        bitOf (!decide (Ordered (prev ++ (.alarm, a) :: seg)) ||
          roster.any fun k => decide (Unmatched seg k)) 4 +
        bitOf (decide (Unidentified seg a 180)) 8 + bitOf (decide (Unidentified seg a 240)) 16 +
        bitOf (decide (Covers seg a 180)) 32 + bitOf (decide (Covers seg a 240)) 64 +
        bitOf (roster.any fun k => decide (Within seg a k 180)) 128 +
        bitOf (roster.all fun k => decide (Within seg a k 240)) 256]

def drillCall (k : UInt64) (view : List UInt64) (tag v t : UInt64) (expected : List UInt64) :
    IO Unit := do
  let result := match view with
    | [a, l, f] => Words.drill k a l f tag v t
    | _ => (0, 0, 0, 0)
  check s!"drill {k} {view} {tag} {v} {t}" expected
    [result.1, result.2.1, result.2.2.1, result.2.2.2]
  IO.println s!"atcRescue|drill|list:i64,i64,i64,i64|{args ([k] ++ view ++ [tag, v, t])}|{
    results expected}|0|0"

def tallyCall (acc view : List UInt64) (expected : List UInt64) : IO Unit := do
  let result := match acc ++ view with
    | [ta, tl, tf, a, l, f] => Words.tally ta tl tf a l f
    | _ => (0, 0, 0)
  check s!"tally {acc} {view}" expected [result.1, result.2.1, result.2.2]
  IO.println s!"atcRescue|tally|list:i64,i64,i64|{args (acc ++ view)}|{results expected}|0|0"

def verdictCall (acc : List UInt64) (c : UInt64) (expected : UInt64) : IO Unit := do
  let result := match acc with
    | [ta, tl, tf] => Words.verdict ta tl tf c
    | _ => 0
  check s!"verdict {acc} {c}" [expected] [result]
  IO.println s!"atcRescue|verdict|i64|{args (acc ++ [c])}|{expected}|0|0"

/-- A record sent to the listed vehicles `keys`, then a query for each roster and completeness,
with the outcome that the scenario intends. -/
def drill (keys : List UInt64) (events : List (Drill UInt64 × UInt64))
    (queries : List (List UInt64 × Bool × UInt64)) : IO Unit := do
  let mut rs : List (Drill UInt64 × UInt64) := []
  let mut views : List (UInt64 × List UInt64) := keys.map fun k => (k, [0, 0, 0])
  for x in events do
    let next := rs ++ [x]
    let (tag, v) := drillWords x.1
    let mut updated := []
    for (k, view) in views do
      let expected := viewOf next k
      drillCall k view tag v x.2 (expected ++ [1])
      updated := updated ++ [(k, expected)]
    views := updated
    rs := next
  for (roster, complete, intended) in queries do
    let code := codeWhere (Demo rs roster complete)
    unless code == intended do
      throw <| IO.userError s!"{roster} {complete}: the specification gives {code}, not {intended}"
    let mut acc : List UInt64 := [0, 0, 0]
    let mut done : List UInt64 := []
    for k in roster do
      let view := (views.lookup k).getD (viewOf rs k)
      done := done ++ [k]
      let expected := tallyOf rs done
      tallyCall acc view expected
      acc := expected
    verdictCall acc (if complete then 1 else 0) code

def arrive (k t : UInt64) : Drill UInt64 × UInt64 := (.arrive (some k), t)
def apply (k t : UInt64) : Drill UInt64 × UInt64 := (.apply (some k), t)

def drills : IO Unit := do
  let both := [11, 12]
  let keys := [11, 12, 13]
  -- Late application after a timely arrival, and the same with an incomplete roster.
  drill keys [(.alarm, 0), arrive 11 60, arrive 12 70, apply 11 200, apply 12 230, (.clock, 300)]
    [(both, true, 2), (both, false, 4), ([11], true, 2), ([], true, 4)]
  -- A duplicate application and a duplicate arrival.
  drill keys [(.alarm, 0), arrive 11 60, arrive 12 100, apply 11 170, apply 12 230, apply 11 250,
    (.clock, 300)] [(both, true, 1), (both, false, 4), ([12, 11], true, 1)]
  drill keys [(.alarm, 0), arrive 11 30, arrive 12 60, apply 12 100, arrive 11 150, apply 11 200,
    (.clock, 300)] [(both, true, 1), ([11], true, 2)]
  -- An extra vehicle, a missing vehicle, and a substitution.
  drill keys [(.alarm, 0), arrive 13 20, apply 13 50, arrive 11 100, arrive 12 110, apply 11 200,
    apply 12 230, (.clock, 300)] [(both, true, 2), ([11, 12, 13], true, 1), ([13], true, 1)]
  drill keys [(.alarm, 0), arrive 11 60, apply 11 100, (.clock, 200)]
    [(both, true, 3), (both, false, 3)]
  drill keys [(.alarm, 0), arrive 11 60, apply 11 100, (.clock, 241)]
    [(both, true, 2), (both, false, 2), ([11], true, 1)]
  drill keys [(.alarm, 0), arrive 11 60, apply 12 100, apply 11 120, (.clock, 300)]
    [(both, true, 5), ([11], true, 1), ([12], false, 5)]
  -- The bounds, inclusive.
  drill keys [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 180, apply 12 240, (.clock, 300)]
    [(both, true, 1)]
  drill keys [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 181, apply 12 240, (.clock, 300)]
    [(both, true, 2)]
  drill keys [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 180, apply 12 241, (.clock, 300)]
    [(both, true, 2)]
  drill keys [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 180, (.clock, 240)]
    [(both, true, 3)]
  -- A following alarm, unidentified vehicles, and contradictions.
  drill keys [(.alarm, 0), arrive 11 60, apply 11 200, (.clock, 300), (.alarm, 1000),
    arrive 11 1060, arrive 12 1070, apply 11 1100, apply 12 1200, (.clock, 1300)]
    [(both, true, 1)]
  drill keys [(.alarm, 0), arrive 11 60, apply 11 100, (.arrive none, 150), (.apply none, 200),
    (.clock, 300)] [(both, true, 4), ([11], true, 1)]
  drill keys [(.alarm, 0), arrive 11 60, apply 11 100, (.clock, 300), (.arrive none, 400)]
    [(both, true, 2), ([11], true, 1)]
  drill keys [(.alarm, 0), arrive 11 60, apply 11 100, (.arrive none, 200), (.clock, 300)]
    [(both, true, 4), (both, false, 4)]
  drill keys [(.alarm, 0), arrive 12 60, (.clock, 300), (.alarm, 1000), arrive 11 1060,
    apply 11 1100, apply 12 1200, (.clock, 1300)] [(both, true, 5), ([11], true, 1)]
  drill keys [(.alarm, 0), arrive 11 30, arrive 12 60, apply 11 100, arrive 11 200, apply 12 220,
    apply 11 260, (.clock, 300)] [(both, true, 1)]
  drill keys [(.alarm, 0), arrive 11 60, apply 11 50] [(both, true, 5)]
  drill keys [arrive 11 60, (.alarm, 100), arrive 11 120, arrive 12 130, apply 11 150,
    apply 12 200, (.clock, 400)] [(both, true, 1)]
  drill keys [arrive 13 60] [(both, true, 3), ([13], true, 5)]
  drill keys [(.arrive none, 60)] [(both, true, 5)]

/-! ## Raw words -/

def top : UInt64 := 18446744073709551615

/-- A record whose conditions word is `s`, for `s` whose fields are at most 2. -/
def representative (s : UInt64) : List Change :=
  [Condition.procedures, .recall, .published, .informed].filterMap fun c =>
    match (s >>> (2 * conditionIndex c)) &&& 3 with
    | 1 => some (.condition c .established)
    | 2 => some (.condition c .absent)
    | _ => none

def rawWords : IO Unit := do
  -- Every item on conditions words that no scenario need reach.
  for s in [0, 5, 21, 64, 85, 86, 105, 136, 149, 170, 165, 255 - 85] do
    let pre := representative s
    unless conditionsWord pre == s do
      throw <| IO.userError s!"{s}: the representative record gives {conditionsWord pre}"
    for c in [Condition.procedures, .recall, .published, .informed] do
      for e in [Evidence.established, .absent, .unknown] do
        let x := Change.condition c e
        capabilityCall s (itemWords x) [conditionsWord (pre ++ [x]), replyOf pre x]
    for r in [0, 1, 3, 5] do
      for l in [0, 2, 4, 5] do
        for p in [0, 1, 3, 4, 5, 6] do
          let ix := fun n => if n = 0 then none else some n
          let px := fun n => if n = 0 then none else if n = 6 then some 0 else some n
          let x := Change.operation (ix r) (ix l) (px p)
          capabilityCall s (itemWords x) [s, replyOf pre x]
    for a in [none, some true, some false] do
      for b in [none, some true, some false] do
        for c in [none, some true, some false] do
          let x := Change.emergency a b c
          capabilityCall s (itemWords x) [s, replyOf pre x]
  -- Refused conditions words, tags, and values.
  for s in [3, 12, 48, 192, 255, 256, top] do
    capabilityCall s [1, 1, 0, 0] [s, 0]
  for item in [[0, 0, 0, 0], [7, 0, 0, 0], [top, 1, 0, 0], [1, 3, 0, 0], [2, 1, 1, 0],
      [4, 1, 0, 1], [5, 6, 1, 1], [5, 1, 6, 1], [5, 1, 1, 7], [5, 1, 1, top], [6, 3, 1, 1],
      [6, 1, 1, 3]] do
    capabilityCall 85 item [85, 0]
  -- Refused loss words: flags, phases, tags, and values.
  for (fl, ph) in [((512 : UInt64), (0 : UInt64)), (top, 0), (1, 64), (1, 12), (1, 48), (1, top)] do
    lossCall [1000, 1000, fl, ph] 5 1100 0 [1000, 1000, fl, ph, 0, 0, 0]
  for (tag, v) in [((0 : UInt64), (0 : UInt64)), (11, 0), (top, 0), (6, 2), (9, 3), (2, 1),
      (7, top)] do
    lossCall [1000, 1000, 1, 0] tag 1100 v [1000, 1000, 1, 0, 0, 0, 0]
  -- Refused view words, and tally and verdict words out of range.
  for (k, f, tag, v) in [((0 : UInt64), (0 : UInt64), (2 : UInt64), (11 : UInt64)),
      (11, 1024, 2, 11), (11, top, 2, 11), (11, 0, 0, 0), (11, 0, 5, 0), (11, 0, 1, 1),
      (11, 0, 4, 7)] do
    drillCall k [100, 150, f] tag v 160 [100, 150, f, 0]
  tallyCall [7, 8, 512] [0, 0, 0] [7, 8, 512]
  tallyCall [7, 8, top] [0, 0, 0] [7, 8, top]
  tallyCall [0, 0, 0] [100, 200, 1024] [0, 0, 5]
  tallyCall [100, 200, 3] [100, 200, top] [100, 200, 7]
  verdictCall [0, 0, 512] 1 0
  verdictCall [100, 200, 3] 2 0
  verdictCall [100, 200, 3] top 0

def cases : IO Unit := do
  operations
  losses
  drills
  rawWords

end TestSupport.ATC.Rescue
