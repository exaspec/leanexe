module

public import Demos.ATC.DepartWords

@[expose] public section

/-! Cases of the departure export.  A reference host keeps the history of the well-formed records
and takes the expected results from the independent specification, deciding each predicate of
`Demos/ATC/DepartSpec.lean` on that history.  Each scenario call also states the reply code that
the scenario intends.  The remaining cases cover every state word below 128, invalid modes, acts,
and masks, and keys at the top of the word range. -/

namespace TestSupport.ATC.Depart

open Demos.ATC
open Demos.ATC.Depart

/-- The flags that the specification gives the history, each decided from its predicate. -/
def specFlags (v : Visit) (h : List Record) : Flags :=
  ⟨decide (ClearanceActive h v), decide (Instructed h v), decide (InPosition h v),
    decide (Occupied h v), decide (Started h v), decide (Spent h v), decide (Conflict h v)⟩

def specGrade (h : List Record) (v : Visit) (j : Judgment) (a : Act) (t : Test) : UInt64 :=
  if decide (Applies a t) then (if decide (Meets h v j a t) then 1 else 2) else 0

def specGrades (h : List Record) (v : Visit) (j : Judgment) (a : Act) : Grades :=
  ⟨specGrade h v j a .fresh, specGrade h v j a .separation, specGrade h v j a .outstanding,
    specGrade h v j a .reason, specGrade h v j a .need, specGrade h v j a .safety,
    specGrade h v j a .entry, specGrade h v j a .authority, specGrade h v j a .conflict⟩

/-- The results that the specification gives one call on the state word of the history `h`. -/
def expected (k : Key) (h : List Record) (c : Call) : UInt64 × UInt64 × Grades :=
  let state := pack (specFlags k.visit h)
  match c.record? with
  | none => (state, 0, Grades.none)
  | some r =>
    if r.visit = k.visit then
      let code := (if r.mode = .observe then 2 else 0) +
        (if decide (Permitted h k.visit r.act r.judgment) then 1 else 2)
      (pack (specFlags k.visit (h ++ [r])), code, specGrades h k.visit r.judgment r.act)
    else (state, if c.key.operation = k.operation then 6 else 5, Grades.none)

def words (k : Key) (state : UInt64) (c : Call) : List UInt64 :=
  [k.airport, k.strip, k.aircraft, k.operation, state, c.key.airport, c.key.strip,
    c.key.aircraft, c.key.operation, c.mode, c.act, c.mask]

def results (out : UInt64 × UInt64 × Grades) : List UInt64 :=
  [out.1, out.2.1, out.2.2.fresh, out.2.2.separation, out.2.2.outstanding, out.2.2.reason,
    out.2.2.need, out.2.2.safety, out.2.2.entry, out.2.2.authority, out.2.2.conflict]

def line (k : Key) (state : UInt64) (c : Call) (out : UInt64 × UInt64 × Grades) : String :=
  let args := " ".intercalate ((words k state c).map fun v => s!"i64:{v}")
  let kind := "list:" ++ ",".intercalate (List.replicate 11 "i64")
  s!"atcDepart|depart|{kind}|{args}|{" ".intercalate ((results out).map toString)}|0|0"

/-- One call on a state word, against the expected results. -/
def check (k : Key) (state : UInt64) (c : Call) (want : UInt64 × UInt64 × Grades) : IO Unit := do
  let got := depart k state c.key c.mode c.act c.mask
  unless got == want do
    throw <| IO.userError s!"{words k state c}: expected {results want}, got {results got}"
  IO.println (line k state c want)

/-- A series of calls for the visit `k` from the state word 0.  Each entry gives the call and
the code that the scenario intends. -/
def series (k : Key) (cs : List (Call × UInt64)) : IO Unit := do
  let mut h : List Record := []
  let mut state : UInt64 := 0
  for (c, intended) in cs do
    unless state == pack (specFlags k.visit h) do
      throw <| IO.userError s!"state word {state} differs from the specification"
    let want := expected k h c
    unless want.2.1 == intended do
      throw <| IO.userError
        s!"{words k state c}: the specification replies {want.2.1}, not {intended}"
    check k state c want
    state := want.1
    h := h ++ c.record?.toList

def top : UInt64 := 18446744073709551615

def jfkKey : Key := ⟨1, 4, 7, 1⟩

/-- Another attempt of the same aircraft on the same runway. -/
def nextKey : Key := ⟨1, 4, 7, 2⟩

/-- Another aircraft on the same runway. -/
def otherKey : Key := ⟨1, 4, 9, 3⟩

/-- Acts. -/
def lineUp : UInt64 := 0
def clear : UInt64 := 1
def cancel : UInt64 := 2
def enter : UInt64 := 3
def roll : UInt64 := 4
def reject : UInt64 := 5
def exit : UInt64 := 6

/-- Masks: separated 1, assured 2, reason 4, need 8, safety 16. -/
def separated : UInt64 := 1
def assured : UInt64 := 2
def forTraffic : UInt64 := 12
def forSafety : UInt64 := 28

def ask (k : Key) (act : UInt64) (mask : UInt64 := 0) : Call := ⟨k, 0, act, mask⟩
def obs (k : Key) (act : UInt64) (mask : UInt64 := 0) : Call := ⟨k, 1, act, mask⟩

/-- The April 17, 2024 departure at John F. Kennedy International Airport with abstract keys:
the refused proposal and the transmitted clearance at 16:45:50 EDT, the roll at 16:46:10, and
the report of the rejected takeoff at 16:46:15.  Later calls show that the runway stays occupied
and that the visit cannot restart. -/
def jfk : IO Unit :=
  series jfkKey [(ask jfkKey clear, 2), (obs jfkKey clear, 4), (obs jfkKey roll, 4),
    (obs jfkKey reject, 3), (ask jfkKey roll separated, 2), (ask jfkKey clear separated, 2),
    (ask jfkKey cancel forSafety, 2), (obs jfkKey exit, 3)]

/-- Line up and wait without a takeoff clearance, then an unauthorized roll. -/
def lineUpOnly : IO Unit :=
  series jfkKey [(ask jfkKey lineUp, 1), (obs jfkKey lineUp, 3), (ask jfkKey enter, 1),
    (obs jfkKey enter, 3), (ask jfkKey roll separated, 2), (obs jfkKey roll separated, 4),
    (obs jfkKey exit, 3)]

/-- A direct takeoff clearance on assurance, a roll without separation refused, then with
separation. -/
def assurance : IO Unit :=
  series jfkKey [(ask jfkKey clear assured, 1), (obs jfkKey clear assured, 3),
    (ask jfkKey roll assured, 2), (ask jfkKey roll 0, 2), (ask jfkKey roll separated, 1),
    (obs jfkKey roll separated, 3), (obs jfkKey exit, 3)]

/-- Cancellation before the roll, the missing reason and need, a refused roll after the
cancellation, and a new clearance. -/
def cancelBefore : IO Unit :=
  series jfkKey [(obs jfkKey lineUp, 3), (obs jfkKey enter, 3), (obs jfkKey clear separated, 3),
    (ask jfkKey cancel 0, 2), (ask jfkKey cancel forTraffic, 1), (obs jfkKey cancel forTraffic, 3),
    (ask jfkKey roll separated, 2), (ask jfkKey enter, 2), (obs jfkKey clear separated, 3),
    (ask jfkKey roll separated, 1)]

/-- Cancellation during the roll: traffic management alone fails, safety passes, and the runway
stays occupied until the exit. -/
def cancelDuring : IO Unit :=
  series jfkKey [(obs jfkKey clear separated, 3), (obs jfkKey roll separated, 3),
    (ask jfkKey cancel forTraffic, 2), (obs jfkKey cancel forSafety, 3),
    (ask jfkKey roll separated, 2), (ask jfkKey cancel forSafety, 2), (obs jfkKey reject, 3),
    (obs jfkKey exit, 3), (ask jfkKey lineUp, 2)]

/-- A line up and wait instruction over a live clearance: the proposal is withheld, the
transmission is recorded without endorsement, a roll and a new clearance fail, and a proper
cancellation recovers. -/
def conflict : IO Unit :=
  series jfkKey [(obs jfkKey clear separated, 3), (ask jfkKey lineUp, 2), (obs jfkKey lineUp, 4),
    (ask jfkKey roll separated, 2), (ask jfkKey clear separated, 2),
    (obs jfkKey clear separated, 4), (obs jfkKey enter, 3), (ask jfkKey cancel forTraffic, 1),
    (obs jfkKey cancel forTraffic, 3), (ask jfkKey roll separated, 2),
    (obs jfkKey clear separated, 3), (ask jfkKey roll separated, 1)]

/-- An entry without an instruction is recorded and refused, and occupancy needs an exit. -/
def unauthorizedEntry : IO Unit :=
  series jfkKey [(ask jfkKey enter, 2), (obs jfkKey enter, 4), (ask jfkKey lineUp, 1),
    (obs jfkKey exit, 3), (ask jfkKey lineUp, 2)]

/-- Interleaved keys passed to three state words: each word records only its own visit, a record
with another operation key returns 5, and a record with the word's operation key and another
aircraft returns 6. -/
def twoKeys : IO Unit := do
  let stream : List Call :=
    [obs jfkKey clear separated, obs jfkKey roll separated, obs jfkKey reject, ask nextKey lineUp,
      obs jfkKey exit, obs nextKey lineUp, obs otherKey enter, obs nextKey clear separated,
      obs ⟨1, 4, 9, 2⟩ roll, obs nextKey roll separated]
  series jfkKey (stream.zip [3, 3, 3, 5, 3, 5, 5, 5, 5, 5])
  series nextKey (stream.zip [5, 5, 5, 1, 5, 3, 5, 3, 6, 3])
  series otherKey (stream.zip [5, 5, 5, 5, 5, 5, 4, 5, 5, 5])

/-- Malformed words in a series record nothing, and the series continues. -/
def malformedInSeries : IO Unit :=
  series jfkKey [(obs jfkKey clear separated, 3), (⟨⟨1, 5, 7, 1⟩, 1, 7, 0⟩, 0),
    (⟨⟨1, 5, 7, 1⟩, 2, roll, 0⟩, 0), (⟨⟨1, 5, 7, 1⟩, 1, roll, 32⟩, 0),
    (⟨otherKey, 2, roll, 0⟩, 0), (⟨otherKey, 1, roll, 32⟩, 0), (⟨jfkKey, 2, roll, separated⟩, 0),
    (⟨jfkKey, 1, 7, 0⟩, 0), (⟨jfkKey, 1, roll, 32⟩, 0), (⟨jfkKey, top, top, top⟩, 0),
    (⟨otherKey, 1, 7, 0⟩, 0), (ask jfkKey roll separated, 1)]

/-- Keys at the top of the word range, and keys that differ from the addressed key in one word
each. -/
def large : IO Unit := do
  let k : Key := ⟨top, top, top, top⟩
  series k [(obs k clear separated, 3), (obs ⟨top, top, top - 1, top⟩ enter, 6),
    (obs ⟨0, top, top, top⟩ enter, 6), (obs ⟨top, 0, top, top⟩ enter, 6),
    (obs ⟨top, top, top, 0⟩ enter, 5), (ask k roll separated, 1)]
  series jfkKey [(obs jfkKey clear separated, 3), (obs ⟨1, 5, 7, 1⟩ roll, 6),
    (obs ⟨2, 4, 7, 1⟩ roll, 6), (obs ⟨1, 4, 8, 1⟩ roll, 6), (ask jfkKey roll separated, 1)]

/-- Cancellations that separate the reason from the need: masks 4 and 20 tell the reason
without a need, and masks 8 and 24 give a need without the reason, before and during the roll,
and during a conflict.  Necessity requires its own evidence. -/
def reasonAndNeed : IO Unit := do
  series jfkKey [(obs jfkKey clear separated, 3), (ask jfkKey cancel 4, 2),
    (ask jfkKey cancel 8, 2), (ask jfkKey cancel 20, 2), (ask jfkKey cancel 24, 2),
    (ask jfkKey cancel 12, 1), (obs jfkKey roll separated, 3), (ask jfkKey cancel 20, 2),
    (ask jfkKey cancel 24, 2), (ask jfkKey cancel 28, 1)]
  series nextKey [(obs nextKey clear separated, 3), (obs nextKey lineUp, 4),
    (ask nextKey cancel 4, 2), (ask nextKey cancel 8, 2), (ask nextKey cancel 20, 2),
    (ask nextKey cancel 12, 1), (obs nextKey cancel 4, 4),
    (ask nextKey roll separated, 2)]

/-- Every state word below 128 with each mode, act, and some masks, on a matching key, on a key
with another operation word, and on a key with the same operation word and another strip.  A
word is well-formed when the specification gives it to the history of one of the `witnesses`,
and the specification on that history gives the expected results.  The test requires the
module's check of the word to agree.  Every other word, and words above 127, are malformed. -/
def states : IO Unit := do
  let k := jfkKey
  for i in List.range 128 do
    let x := i.toUInt64
    let found := (witnesses.map fun as => (as.map fun a =>
      (⟨k.visit, .observe, a, judgmentOf 0⟩ : Record))).find? fun h =>
        pack (specFlags k.visit h) == x
    unless found.isSome == stateOk x do
      throw <| IO.userError s!"state word {x}: the check of the word disagrees with the witnesses"
    for mode in [0, 1] do
      for act in [0, 1, 2, 3, 4, 5, 6] do
        for mask in (if act = 2 then [0, 3, 4, 8, 12, 20, 24, 28, 31] else [0, 3, 12, 31]) do
          let c : Call := ⟨k, mode, act, mask⟩
          match found with
          | some h => check k x c (expected k h c)
          | none => check k x c (x, 0, Grades.none)
    match found with
    | some _ =>
      check k x ⟨otherKey, 1, roll, 0⟩ (x, 5, Grades.none)
      check k x ⟨⟨1, 5, 7, 1⟩, 1, roll, 0⟩ (x, 6, Grades.none)
    | none =>
      check k x ⟨otherKey, 1, roll, 0⟩ (x, 0, Grades.none)
      check k x ⟨⟨1, 5, 7, 1⟩, 1, roll, 0⟩ (x, 0, Grades.none)
  for x in [128, 255, 4096, top] do
    for act in [0, 4, 6] do
      check k x ⟨k, 1, act, 0⟩ (x, 0, Grades.none)
    check k x ⟨otherKey, 1, roll, 0⟩ (x, 0, Grades.none)
    check k x ⟨⟨1, 5, 7, 1⟩, 1, roll, 0⟩ (x, 0, Grades.none)

def cases : IO Unit := do
  jfk
  lineUpOnly
  assurance
  cancelBefore
  cancelDuring
  conflict
  unauthorizedEntry
  twoKeys
  malformedInSeries
  large
  reasonAndNeed
  states

end TestSupport.ATC.Depart
