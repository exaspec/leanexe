module

public import TestSupport.ATC.Ground
public import Demos.ATC.LedgerExport

@[expose] public section

/-! Cases of the ledger export.  A reference host keeps the history and makes the calls of each
input in order.  The expected reply of every call comes from `specReply` over the records of the
history before it.  The expected owner words of a runway and flag word of a visit come from
`Holds`, `Open`, and `Used` over the records after it.  The expected tally words after each listed
visit come from `Open` over the records and the listed prefix, and the expected fold words from
`summary` of the checks so far.  None of these reads the word functions or the typed machine.  The
raw cases send malformed and well-formed words to every export, with expected words from the
documented rules. -/

namespace TestSupport.ATC.Ledger

open Demos.ATC.Ledger
open Demos.ATC.Ledger.Words

abbrev Pair := Demos.ATC.Ledger.Words.Pair

def pairWords (p : Pair) : List UInt64 := [p.1, p.2]

def fourWords (o : UInt64 × UInt64 × UInt64 × UInt64) : List UInt64 :=
  [o.1, o.2.1, o.2.2.1, o.2.2.2]

def b (x : Bool) : UInt64 := if x then 1 else 0

/-! ## Expected words from the specification -/

/-- The owner words of runway `r` after the records `L`: the visit among `keys` that holds it. -/
def ownerOf (bind : UInt64 → Visit Pair) (keys : List UInt64) (L : List (Record Pair UInt64))
    (r : Pair) : Pair :=
  match keys.find? fun k => decide ((bind k).runway = r ∧ Holds L k) with
  | some k => (1, k)
  | none => (0, 0)

def slotOf (L : List (Record Pair UInt64)) (k : UInt64) : UInt64 :=
  b (decide (Open L k)) + 2 * b (decide (Used L k))

def accOf (cs : List Result) : UInt64 :=
  if cs.isEmpty then 0 else (summary cs).code

def checkObserve (slot tag : UInt64) (expected : Pair) : IO Unit :=
  verifyWords "atcLedger" "observe" [slot, tag] (pairWords expected) (pairWords (observe slot tag))

def checkGather (acc code expected : UInt64) : IO Unit :=
  verifyWords "atcLedger" "gather" [acc, code] [expected] [gather acc code]

def checkStart (complete : UInt64) (expected : Pair) : IO Unit :=
  verifyWords "atcLedger" "start" [complete] (pairWords expected) (pairWords (start complete))

def checkTally (ra rs c d va vs s : UInt64) (expected : Pair) : IO Unit :=
  verifyWords "atcLedger" "tally" [ra, rs, c, d, va, vs, s] (pairWords expected)
    (pairWords (tally ra rs c d va vs s))

def checkPropose (k held owner slot c d acc : UInt64)
    (expected : UInt64 × UInt64 × UInt64 × UInt64) : IO Unit :=
  verifyWords "atcLedger" "propose" [k, held, owner, slot, c, d, acc] (fourWords expected)
    (fourWords (propose k held owner slot c d acc))

def checkReconcile (k held owner slot acc : UInt64)
    (expected : UInt64 × UInt64 × UInt64 × UInt64) : IO Unit :=
  verifyWords "atcLedger" "reconcile" [k, held, owner, slot, acc] (fourWords expected)
    (fourWords (reconcile k held owner slot acc))

/-- The reference host's tables: the owner words and flag words that the earlier calls returned,
which the host passes back unchanged. -/
structure Tables where
  owner : Pair → Pair
  slot : UInt64 → UInt64

def Tables.empty : Tables := ⟨fun _ => (0, 0), fun _ => 0⟩

/-- The calls for every input of a history, from empty tables.  Each call's expected words come
from the specification; the tables take the expected words. -/
def run (name : String) (bind : UInt64 → Visit Pair) (h : List (Input Pair UInt64))
    (intended : List UInt64) : IO Unit := do
  let specified := (specReplies bind h).map Reply.code
  unless specified == intended do
    throw <| IO.userError s!"{name}: the specification replies {specified}, not {intended}"
  let keys := h.filterMap Input.subject
  let mut tables := Tables.empty
  let mut past : List (Input Pair UInt64) := []
  for x in h do
    let L := labels bind past
    let after := labels bind (past ++ [x])
    let reply := (specReply bind L x).code
    match x with
    | .observe k o =>
      checkObserve (tables.slot k) o.tag (slotOf after k, reply)
      tables := { tables with slot := put tables.slot k (slotOf after k) }
    | .notice .. => pure ()
    | .propose k roster complete cs =>
      let r := (bind k).runway
      checkStart (b complete) (b complete, 0)
      let mut t : Pair := (b complete, 0)
      let mut listed : List UInt64 := []
      for j in roster do
        listed := listed ++ [j]
        let next : Pair := (b complete, b (listed.any fun i =>
          decide ((bind i).runway = r ∧ Open L i)))
        checkTally r.1 r.2 t.1 t.2 (bind j).runway.1 (bind j).runway.2 (tables.slot j) next
        t := next
      let mut acc : UInt64 := 0
      let mut seen : List Result := []
      for c in cs do
        seen := seen ++ [c]
        checkGather acc c.code (accOf seen)
        acc := accOf seen
      let o := ownerOf bind keys after r
      checkPropose k (tables.owner r).1 (tables.owner r).2 (tables.slot k) t.1 t.2 acc
        (o.1, o.2, slotOf after k, reply)
      tables := { owner := put tables.owner r o, slot := put tables.slot k (slotOf after k) }
    | .reconcile k cs =>
      let r := (bind k).runway
      let mut acc : UInt64 := 0
      let mut seen : List Result := []
      for c in cs do
        seen := seen ++ [c]
        checkGather acc c.code (accOf seen)
        acc := accOf seen
      let o := ownerOf bind keys after r
      checkReconcile k (tables.owner r).1 (tables.owner r).2 (tables.slot k) acc
        (o.1, o.2, slotOf after k, reply)
      tables := { owner := put tables.owner r o, slot := put tables.slot k (slotOf after k) }
    past := past ++ [x]

/-! ## Scenarios -/

/-- The trace of `Demos.ATC.Ledger.Cases` as words, with its arrival, departures, tug, inspection
crew, intrusion, shift and closure, early, stale, and cross-key releases, and later grants. -/
def bindT : UInt64 → Visit Pair := fun k =>
  let v := Demos.ATC.Ledger.Cases.bind k.toNat
  ⟨(v.runway.airport.key.toUInt64, v.runway.strip.key.toUInt64), v.kind⟩

def traceCodes : List UInt64 :=
  Demos.ATC.Ledger.Cases.expected.map Reply.code

/-- A host that builds every proposal's roster from every key it recorded for the runway, with an
external inventory that omits the intruder: the intrusion still blocks the grant, also after a
closure, and an absent external inventory leaves every proposal incomplete. -/
def requests : List (Request Pair UInt64) :=
  [.observe 25 .entered, .notice (1, 4) .closure, .propose 23 [21, 22, 23] true [.met],
    .propose 23 [] false [.met], .reconcile 25 [.met], .propose 23 [21, 22, 23] true [.met],
    .propose 22 [] true [.unknown, .met], .propose 31 [] true [.met]]

def scenarios : IO Unit := do
  run "example" bindE historyE codesE
  run "trace" bindT (Demos.ATC.Ledger.Cases.trace.map caseWords) traceCodes
  run "group through the convoy monitor" bindG groupWords [2, 1, 1, 13, 3]
  run "host rosters" bindE (build bindE (recorded bindE) requests) [1, 1, 7, 5, 3, 2, 14, 2]
  run "host rosters on three runways" bindE (build bindE (recorded bindE) requestsF) codesF
  run "distinct host rosters" bindE (build bindE (distinct bindE) requestsF) codesF
  run "all keys as host rosters" bindE (build bindE allKeys requestsF) codesF
  -- A clear observation, a report, a handoff, and an emergency release nothing: the departure's
  -- duty blocks the tug until its reconciliation.
  run "observations release nothing" bindE
    [.observe 22 .entered, .observe 22 .clear, .observe 22 .report, .observe 22 .handoff,
      .observe 22 .emergency, .propose 23 rosterE true [.met], .reconcile 22 [.met],
      .propose 23 rosterE true [.met]]
    [1, 1, 1, 1, 1, 7, 3, 2]

/-! ## Raw words -/

def top : UInt64 := 18446744073709551615

/-- The documented order of results: met, pending, unknown, failed, inconsistent. -/
def order (c : UInt64) : Nat :=
  if c == 1 then 0 else if c == 3 then 1 else if c == 4 then 2 else if c == 2 then 3 else 4

def worseOf (a c : UInt64) : UInt64 := if a == 0 then c else if order a < order c then c else a

def raw : IO Unit := do
  -- Observations: malformed flag words or tags return the flag word with reply 0; tags 1 to 3
  -- open and use the visit; the others leave the flag word.
  for slot in ([1, 4, 5, top] : List UInt64) do
    for tag in ([1, 4, 10] : List UInt64) do
      checkObserve slot tag (slot, 0)
  for slot in ([0, 2, 3] : List UInt64) do
    for tag in ([0, 11, 255, top] : List UInt64) do
      checkObserve slot tag (slot, 0)
    for n in List.range 10 do
      let tag := (n + 1).toUInt64
      checkObserve slot tag (if tag ≤ 3 then 3 else slot, 1)
  -- The requirement fold.
  for acc in ([0, 1, 2, 3, 4, 5] : List UInt64) do
    for code in ([1, 2, 3, 4, 5] : List UInt64) do
      checkGather acc code (worseOf acc code)
    for code in ([0, 6, 7, top] : List UInt64) do
      checkGather acc code 6
  for acc in ([6, 7, top] : List UInt64) do
    for code in ([0, 1, 5, top] : List UInt64) do
      checkGather acc code 6
  for c in ([0, 1, 2, top] : List UInt64) do
    checkStart c (c, 0)
  -- The tally: malformed words give the duty word 2; a visit of the runway adds its open duty;
  -- a visit of another runway changes nothing.
  for (c, d, s) in ([(2, 0, 0), (top, 0, 0), (0, 2, 0), (1, top, 2), (1, 0, 1), (0, 0, 4),
      (1, 1, top)] : List (UInt64 × UInt64 × UInt64)) do
    checkTally 1 4 c d 1 4 s (c, 2)
    checkTally 1 4 c d 1 13 s (c, 2)
  for c in ([0, 1] : List UInt64) do
    for d in ([0, 1] : List UInt64) do
      for s in ([0, 2, 3] : List UInt64) do
        checkTally 1 4 c d 1 4 s (c, if d == 1 || s == 3 then 1 else 0)
        checkTally 1 4 c d 1 13 s (c, d)
        checkTally 1 4 c d 2 4 s (c, d)
  -- Proposals: malformed words return the state words with reply 0.
  for (held, owner, slot, c, d, acc) in ([(2, 0, 0, 1, 0, 1), (0, 5, 0, 1, 0, 1),
      (top, top, 0, 1, 0, 1), (0, 0, 1, 1, 0, 1), (0, 0, 4, 1, 0, 1), (0, 0, 0, 2, 0, 1),
      (0, 0, 0, 1, 2, 1), (0, 0, 0, 1, 0, 6), (1, 7, 3, top, top, top)] :
      List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)) do
    checkPropose 9 held owner slot c d acc (held, owner, slot, 0)
  -- Well-formed proposals: a used visit, an incomplete roster, unendorsed checks, a held runway,
  -- and an open duty of a listed visit, in that order; otherwise the grant.
  for (held, owner) in ([(0, 0), (1, 7), (1, 9)] : List (UInt64 × UInt64)) do
    for slot in ([0, 2, 3] : List UInt64) do
      for c in ([0, 1] : List UInt64) do
        for d in ([0, 1] : List UInt64) do
          for acc in ([0, 1, 2, 3, 4, 5] : List UInt64) do
            let worst := if acc == 0 then 4 else acc
            let reply : UInt64 :=
              if slot != 0 then 4 else if c == 0 then 5 else if worst != 1 then 10 + worst
              else if held == 1 then 6 else if d == 1 then 7 else 2
            let expected := if reply == 2 then (1, 9, 2, 2) else (held, owner, slot, reply)
            checkPropose 9 held owner slot c d acc expected
  -- Reconciliations: malformed words return the state words with reply 0.
  for (held, owner, slot, acc) in ([(2, 0, 3, 1), (0, 9, 3, 1), (1, 9, 1, 1), (1, 9, 4, 1),
      (1, 9, 3, 6), (top, 9, 3, top)] : List (UInt64 × UInt64 × UInt64 × UInt64)) do
    checkReconcile 9 held owner slot acc (held, owner, slot, 0)
  -- Well-formed reconciliations: no open item of the visit, then unendorsed checks; an accepted
  -- one frees the runway only when the stored owner is the visit and closes the visit's duty.
  for (held, owner) in ([(0, 0), (1, 7), (1, 9)] : List (UInt64 × UInt64)) do
    for slot in ([0, 2, 3] : List UInt64) do
      for acc in ([0, 1, 2, 3, 4, 5] : List UInt64) do
        let worst := if acc == 0 then 4 else acc
        let own := held == 1 && owner == 9
        let expected : UInt64 × UInt64 × UInt64 × UInt64 :=
          if !(own || slot == 3) then (held, owner, slot, 8)
          else if worst != 1 then (held, owner, slot, 10 + worst)
          else if own then (0, 0, if slot == 3 then 2 else slot, 3)
          else (held, owner, if slot == 3 then 2 else slot, 3)
        checkReconcile 9 held owner slot acc expected

def cases : IO Unit := do
  scenarios
  raw

end TestSupport.ATC.Ledger
