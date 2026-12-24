module

public import TestSupport.ATC.Ground
public import Demos.ATC.ConvoyCalls

@[expose] public section

/-! Cases of the convoy export.  A reference host keeps the stream and, for each listed visit,
its binding.  The expected state words of each `observe` call come from `layout`, which writes in
the flag layout of `packDuty` and `packAuthority` the specification's predicates of the visit's
record, with the issued-movement flags read from the facts after the latest issue or entry; the
expected reply comes from `reply`, the expected findings from `specFindings`, the expected
remaining flags from `detailsOf`, which reads the same predicates, the expected tally
words after each listed visit from `Shows` and `Doubtful` on the roster of the visits listed so
far, and the expected verdicts from `occupancy` and `permits`.  None of these reads `advance`,
`Words.tally`, or the typed monitor.  Each scenario also states the replies, the final findings,
and the verdicts that it intends.  The raw cases send every tag and runway word pattern to a few
reachable states, and refused previous-runway words, tags, runway words, and state words to
`observe`, `findings`, and the roster calls. -/

namespace TestSupport.ATC.Convoy

open Demos.ATC
open Demos.ATC.Convoy
open Demos.ATC.Convoy.Words (Duty Authority packDuty packAuthority runwayOf specFindings reply
  verdictCode grantCode flag Report)

/-- One visit of a stream: its typed binding and the words of the same binding. -/
structure Party where
  binding : Binding UInt64
  visit : Words.Visit

/-- The visit with key `k` of member `m` at point 1 of the runway with words `(a, s)`, issued by
position 1, after a previous runway when `previous`. -/
def party (k : UInt64) (m : Nat) (a s : UInt64) (previous : Bool) : Party :=
  ⟨⟨⟨k, ⟨⟨runwayOf a s, ⟨1⟩⟩, ⟨m⟩, ⟨1⟩⟩⟩, previous⟩, ⟨k, a, s, if previous then 1 else 0⟩⟩

def record (p : Party) (h : List Words.Input) : List Fact :=
  facts p.visit.key (h.map Words.Input.typed)

/-! ## The expected words -/

def opening (g : Issued.Fact) : Bool := decide (g = .issued) || decide (g = .entered)

/-- The issued-movement facts after the latest issue or entry, or all of them when none
occurs. -/
def sinceOpening (gs : List Issued.Fact) : List Issued.Fact :=
  (gs.reverse.takeWhile (fun g => !opening g)).reverse

def follows (xs gs : List Issued.Fact) : Bool := decide (List.Sublist xs gs)

def dutyOf (b : Binding UInt64) (fs : List Fact) : Duty :=
  let gs := fs.filterMap (issuedFact b.runway)
  let rest := sinceOpening gs
  ⟨gs.any opening, decide (Issued.Fact.entered ∈ gs), decide (Issued.Fact.clear ∈ rest),
    follows [.clear, .completionReport] rest, decide (Issued.Fact.cancel ∈ rest),
    follows [.cancel, .acknowledge] rest, follows [.cancel, .acknowledge, .stopShort] rest,
    follows [.cancel, .acknowledge, .stopShort, .stopReport] rest, decide (Occupied fs),
    decide (Site fs), decide (Crossed fs), decide (Malformed fs)⟩

def authorityOf (b : Binding UInt64) (fs : List Fact) : Authority :=
  ⟨decide (InSafetyArea fs), decide (Radio fs), decide (Working b.runway fs), decide (Covered fs),
    decide (Closed b.runway fs), decide (Transit b.runway b.predecessor fs),
    decide (Agreement b.runway fs), decide (AreaAgreement b.runway fs), decide (Fact.prior ∈ fs),
    decide (Conflict b.runway b.predecessor fs), decide (Premature b.runway b.predecessor fs),
    decide (AreaConflict b.runway fs)⟩

/-- The words of the runway whose coverage is in force, and two zeros when none is. -/
def coverWords (fs : List Fact) : UInt64 × UInt64 :=
  match (coverRunways fs).find? (fun r => decide (CoveredBy r fs)) with
  | some r => (r.airport.key.toUInt64, r.strip.key.toUInt64)
  | none => (0, 0)

/-- The state words that the record `fs` of the visit with binding `b` means. -/
def layout (b : Binding UInt64) (fs : List Fact) : Words.Words :=
  (packDuty (dutyOf b fs), packAuthority (authorityOf b fs), (coverWords fs).1, (coverWords fs).2)

def stateWords (w : Words.Words) : List UInt64 := [w.1, w.2.1, w.2.2.1, w.2.2.2]

def reportWords (r : Report) : List UInt64 :=
  [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

def tripleWords (t : UInt64 × UInt64 × UInt64) : List UInt64 := [t.1, t.2.1, t.2.2]

/-- The remaining flags and the covering runway that the record `fs` of the visit with binding `b`
means, in the order of `details`. -/
def detailsOf (b : Binding UInt64) (fs : List Fact) : List UInt64 :=
  [1, flag (Transit b.runway b.predecessor fs), flag (Closed b.runway fs),
    flag (Agreement b.runway fs), flag (AreaAgreement b.runway fs), flag (Radio fs),
    flag (Fact.prior ∈ fs), (coverWords fs).1, (coverWords fs).2]

def detailsWords (r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64) : List UInt64 :=
  [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.2]

/-- The tally words that the roster `ro` means on runway `r`. -/
def tallyOf (r : Runway) (ro : Roster UInt64) : UInt64 × UInt64 × UInt64 :=
  (flag (Shows r ro fun _ fs => Occupies fs), flag (Shows r ro Outstanding), flag (Doubtful r ro))

def rosterOf (complete : UInt64) (h : List Words.Input) (ms : List Party) : Roster UInt64 :=
  ⟨ms.map fun p => (p.binding, record p h), complete == 1⟩

/-- The event of a tag and its runway words, by the table of the interface. -/
def eventOf (tag a s : UInt64) : Option Words.Event :=
  match tag.toNat with
  | 1 => some (.cross a s) | 7 => some (.work a s) | 8 => some (.workEnd a s)
  | 9 => some (.cover a s) | 11 => some (.closed a s) | 12 => some (.reopened a s)
  | 13 => some (.loa a s) | 14 => some (.rsaLoa a s)
  | t =>
    if a != 0 || s != 0 then none
    else match t with
      | 2 => some .readback | 3 => some .cancel | 4 => some .acknowledge | 5 => some .stopCall
      | 6 => some .emergencyCall | 10 => some .restrict | 15 => some .radio
      | 16 => some .radioLost | 17 => some .prior | 18 => some .proposed | 19 => some .entered
      | 20 => some .clear | 21 => some .stopShort | 22 => some .rsaEnter | 23 => some .rsaExit
      | 24 => some .siteActive | 25 => some .siteClosed | 26 => some .completionReport
      | 27 => some .stopReport
      | _ => none

def top : UInt64 := 18446744073709551615

/-! ## Calls -/

def checkObserve (v : Words.Visit) (pred : UInt64) (w : Words.Words) (subject tag xa xs : UInt64)
    (expected : Words.Words × UInt64) : IO Unit := do
  let out := Words.observe v.key v.airport v.strip pred w.1 w.2.1 w.2.2.1 w.2.2.2 subject tag xa xs
  verifyWords "atcConvoy" "observe"
    ([v.key, v.airport, v.strip, pred] ++ stateWords w ++ [subject, tag, xa, xs])
    (stateWords expected.1 ++ [expected.2]) [out.1, out.2.1, out.2.2.1, out.2.2.2.1, out.2.2.2.2]

def checkFindings (w : Words.Words) (expected : List UInt64) : IO Unit :=
  verifyWords "atcConvoy" "findings" (stateWords w) expected
    (reportWords (Words.findings w.1 w.2.1 w.2.2.1 w.2.2.2))

def checkDetails (w : Words.Words) (expected : List UInt64) : IO Unit :=
  verifyWords "atcConvoy" "details" (stateWords w) expected
    (detailsWords (Words.details w.1 w.2.1 w.2.2.1 w.2.2.2))

def checkTally (ra rs : UInt64) (acc : UInt64 × UInt64 × UInt64) (ma ms : UInt64)
    (w : Words.Words) (expected : UInt64 × UInt64 × UInt64) : IO Unit :=
  verifyWords "atcConvoy" "tally" ([ra, rs] ++ tripleWords acc ++ [ma, ms] ++ stateWords w)
    (tripleWords expected)
    (tripleWords (Words.tally ra rs acc.1 acc.2.1 acc.2.2 ma ms w.1 w.2.1 w.2.2.1 w.2.2.2))

def checkVerdict (acc : UInt64 × UInt64 × UInt64) (expected : UInt64 × UInt64) : IO Unit :=
  let out := Words.verdict acc.1 acc.2.1 acc.2.2
  verifyWords "atcConvoy" "verdict" (tripleWords acc) [expected.1, expected.2] [out.1, out.2]

def checkStart (complete : UInt64) (expected : UInt64 × UInt64 × UInt64) : IO Unit :=
  verifyWords "atcConvoy" "start" [complete] (tripleWords expected)
    (tripleWords (Words.start complete))

/-- The calls of the visit `p` for the inputs `rest` after `past`, from the words `w`. -/
def feed (p : Party) : Words.Words → List Words.Input → List Words.Input → IO Words.Words
  | w, _, [] => pure w
  | w, past, i :: rest => do
    let next := layout p.binding (record p (past ++ [i]))
    checkObserve p.visit p.visit.previous w i.subject i.event.tag i.event.runway.1
      i.event.runway.2 (next, reply p.visit.key (record p past) i)
    checkFindings next (reportWords (specFindings p.binding (record p (past ++ [i]))))
    checkDetails next (detailsOf p.binding (record p (past ++ [i])))
    feed p next (past ++ [i]) rest

/-- The replies that `reply` specifies for the calls of the visit with key `k`. -/
def specReplies (p : Party) : List Words.Input → List Words.Input → List UInt64
  | _, [] => []
  | past, i :: rest => reply p.visit.key (record p past) i :: specReplies p (past ++ [i]) rest

/-- The roster calls on runway `(ra, rs)` for the visits `ms` after the stream `h`. -/
def roster (name : String) (h : List Words.Input) (ra rs complete : UInt64) (ms : List Party)
    (intended : UInt64 × UInt64) : IO Unit := do
  let r := runwayOf ra rs
  let ro := rosterOf complete h ms
  let codes := (verdictCode (occupancy r ro), grantCode (permits r ro))
  unless codes == intended do
    throw <| IO.userError s!"{name}: the specification gives {codes}, not {intended}"
  let first := tallyOf r (rosterOf complete h [])
  checkStart complete first
  let mut acc := first
  let mut j := 0
  for p in ms do
    j := j + 1
    let next := tallyOf r (rosterOf complete h (ms.take j))
    checkTally ra rs acc p.visit.airport p.visit.strip (layout p.binding (record p h)) next
    acc := next
  checkVerdict acc intended

/-- A stream, the replies and final findings that the scenario intends for each visit, and the
verdicts that it intends for each roster on runway `(ra, rs)` with complete word `c`. -/
def scenario (name : String) (h : List Words.Input)
    (parties : List (Party × List UInt64 × List UInt64))
    (rosters : List (UInt64 × UInt64 × UInt64 × List Party × UInt64 × UInt64)) : IO Unit := do
  for (p, replies, final) in parties do
    unless layout p.binding [] == (0, 0, 0, 0) do
      throw <| IO.userError s!"{name}: the empty record does not mean four zeros"
    let specified := specReplies p [] h
    unless specified == replies do
      throw <| IO.userError s!"{name}, key {p.visit.key}: the specification replies \
        {specified}, not {replies}"
    let findings := reportWords (specFindings p.binding (record p h))
    unless findings == final do
      throw <| IO.userError s!"{name}, key {p.visit.key}: the specification finds {findings}, \
        not {final}"
    checkFindings (0, 0, 0, 0) (reportWords (specFindings p.binding []))
    checkDetails (0, 0, 0, 0) (detailsOf p.binding [])
    let last ← feed p (0, 0, 0, 0) [] h
    unless last == layout p.binding (record p h) do
      throw <| IO.userError s!"{name}, key {p.visit.key}: the feed ends off the layout"
  for (ra, rs, c, ms, v, g) in rosters do
    roster s!"{name}, roster on ({ra}, {rs})" h ra rs c ms (v, g)

/-! ## Scenarios

Runway words (1, 1), (1, 2), and (1, 3) are runways A, B, and C of one airport.  Findings are in
the order of `findings`: valid, occupied, site, unresolved, working, covered, authorized,
premature, conflict, in the safety area, unpermitted there, conflict there, crossed, malformed,
and outstanding. -/

def lead : Party := party 1 11 1 1 false
def follower : Party := party 2 12 1 1 false

def convoy : List Words.Input :=
  [⟨1, .cross 1 1⟩, ⟨2, .cross 1 1⟩, ⟨1, .readback⟩, ⟨2, .readback⟩, ⟨1, .entered⟩,
    ⟨2, .entered⟩, ⟨1, .clear⟩, ⟨1, .completionReport⟩]

def stopped : Party := party 2 12 1 1 false

def stopStream : List Words.Input :=
  [⟨1, .cross 1 1⟩, ⟨1, .readback⟩, ⟨1, .entered⟩, ⟨2, .cross 1 1⟩, ⟨1, .stopCall⟩,
    ⟨2, .stopCall⟩, ⟨2, .entered⟩, ⟨1, .stopShort⟩, ⟨1, .stopReport⟩]

def early : Party := party 4 11 1 1 true
def waiting : Party := party 15 16 1 1 true

def prematureStream : List Words.Input :=
  [⟨4, .cross 1 1⟩, ⟨4, .readback⟩, ⟨4, .entered⟩, ⟨4, .prior⟩, ⟨4, .cross 1 1⟩,
    ⟨15, .cross 1 1⟩]

def covered : Party := party 5 13 1 1 false
def restricted : Party := party 6 14 1 1 false
def renewed : Party := party 16 17 1 1 false

def coverStream : List Words.Input :=
  [⟨5, .cover 1 2⟩, ⟨5, .entered⟩, ⟨6, .cover 1 2⟩, ⟨6, .restrict⟩, ⟨6, .entered⟩,
    ⟨5, .workEnd 1 3⟩, ⟨5, .clear⟩, ⟨5, .completionReport⟩, ⟨6, .clear⟩,
    ⟨6, .completionReport⟩]

def coverEnds : List Words.Input :=
  coverStream ++ [⟨5, .workEnd 1 2⟩, ⟨16, .cover 1 2⟩, ⟨16, .cover 1 3⟩, ⟨16, .workEnd 1 2⟩]

def worker : Party := party 7 18 1 1 false

def workStream : List Words.Input :=
  [⟨7, .work 1 1⟩, ⟨7, .entered⟩, ⟨7, .clear⟩, ⟨7, .completionReport⟩]

def responder : Party := party 8 19 1 1 false

def inArea : Party := party 9 20 1 1 false
def intruder : Party := party 10 21 1 1 false

def areaStream : List Words.Input :=
  [⟨9, .rsaLoa 1 1⟩, ⟨9, .radio⟩, ⟨9, .rsaEnter⟩, ⟨10, .rsaEnter⟩]

def closedUse : Party := party 11 22 1 1 false

def closedStream : List Words.Input :=
  [⟨11, .closed 1 1⟩, ⟨11, .loa 1 1⟩, ⟨11, .entered⟩, ⟨11, .clear⟩, ⟨11, .completionReport⟩]

def broken : Party := party 12 23 1 1 false
def elsewhere : Party := party 13 24 1 2 false
def firstVisit : Party := party 1 11 1 1 false
def secondVisit : Party := party 14 11 1 1 true

def mixed : List Words.Input :=
  [⟨12, .clear⟩, ⟨13, .cross 1 2⟩, ⟨13, .entered⟩, ⟨1, .cross 1 1⟩, ⟨1, .entered⟩, ⟨1, .clear⟩,
    ⟨1, .completionReport⟩, ⟨14, .prior⟩, ⟨14, .cross 1 1⟩]

def vehicle : Party := party 1 11 1 1 false
def vehicleAfter : Party := party 1 11 1 1 true

def atThreshold : List Words.Input := [⟨1, .cross 1 1⟩, ⟨1, .readback⟩]
def afterStop : List Words.Input := atThreshold ++ [⟨1, .entered⟩, ⟨1, .stopCall⟩]

def quiet : List UInt64 := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def scenarios : IO Unit := do
  -- A group instruction to two members; the leader's clear observation and report leave the
  -- follower on the runway, and listing a visit twice changes nothing.
  scenario "convoy" convoy
    [(lead, [1, 2, 1, 2, 1, 2, 1, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (follower, [2, 1, 2, 1, 2, 1, 2, 2], [1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1])]
    [(1, 1, 1, [lead, follower], 2, 2), (1, 1, 1, [lead], 1, 1), (1, 1, 0, [lead], 3, 3),
      (1, 1, 1, [follower, lead, lead], 2, 2)]
  -- A stop transmission ends the crossing instruction's authority and releases nothing: the
  -- member on the runway stays occupied and unresolved, a stop short after it is no stop of
  -- the issued-movement model, and an entry after it is a conflict.
  scenario "stop transmission" stopStream
    [(lead, [1, 1, 1, 2, 1, 2, 2, 1, 1], [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
      (stopped, [2, 2, 2, 1, 2, 1, 1, 2, 2], [1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1])]
    [(1, 1, 1, [lead], 2, 2), (1, 1, 1, [lead, stopped], 2, 2)]
  -- An instruction before the previous runway was crossed authorizes nothing, and an entry
  -- under it is a conflict; an instruction after the prior crossing authorizes.
  scenario "premature instruction" prematureStream
    [(early, [1, 1, 1, 1, 1, 2], [1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1]),
      (waiting, [2, 2, 2, 2, 2, 1], [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1])]
    [(1, 1, 1, [early], 2, 2), (1, 1, 1, [waiting], 1, 2)]
  -- Coverage by the work on runway B authorizes the entry and lasts past the end of other work
  -- and past the crossing, until the work on B ends; a restriction ends it before an entry.
  scenario "coverage" coverStream
    [(covered, [1, 1, 2, 2, 2, 1, 1, 1, 2, 2], [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1]),
      (restricted, [2, 2, 1, 1, 1, 2, 2, 2, 1, 1], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0])]
    [(1, 1, 1, [covered, restricted], 1, 2)]
  scenario "coverage ends with the covering work" coverEnds
    [(covered, [1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 1, 2, 2, 2],
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (renewed, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1],
        [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1])]
    [(1, 1, 1, [covered, restricted], 1, 1), (1, 1, 1, [covered, restricted, renewed], 1, 2)]
  -- Work on the runway lasts past the crossing until its explicit end; the end of work on
  -- another runway does not end it.
  scenario "work" workStream
    [(worker, [1, 1, 1, 1], [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1])]
    [(1, 1, 1, [worker], 1, 2)]
  scenario "work ends" (workStream ++ [⟨7, .workEnd 1 2⟩, ⟨7, .workEnd 1 1⟩])
    [(worker, [1, 1, 1, 1, 1, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]
    [(1, 1, 1, [worker], 1, 1)]
  -- An emergency call is no evidence of occupancy; positive evidence of a site on the runway
  -- is, until the site closes.
  scenario "emergency call" [⟨8, .emergencyCall⟩] [(responder, [1], quiet)]
    [(1, 1, 1, [responder], 1, 1)]
  scenario "emergency site" [⟨8, .emergencyCall⟩, ⟨8, .siteActive⟩]
    [(responder, [1, 1], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
    [(1, 1, 1, [responder], 2, 1)]
  scenario "site closed" [⟨8, .emergencyCall⟩, ⟨8, .siteActive⟩, ⟨8, .siteClosed⟩]
    [(responder, [1, 1, 1], quiet)] [(1, 1, 1, [responder], 1, 1)]
  -- Presence in the safety area with its agreement and two-way communication, and without.
  scenario "safety area" areaStream
    [(inArea, [1, 1, 1, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
      (intruder, [2, 2, 2, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1])]
    [(1, 1, 1, [inArea], 1, 1), (1, 1, 1, [inArea, intruder], 1, 2)]
  scenario "safety area left, radio lost" (areaStream ++ [⟨10, .rsaExit⟩, ⟨9, .radioLost⟩])
    [(inArea, [1, 1, 1, 2, 2, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1]),
      (intruder, [2, 2, 2, 1, 1, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])]
    [(1, 1, 1, [inArea, intruder], 1, 2), (1, 1, 1, [intruder], 1, 1)]
  -- A closed runway with an agreement authorizes until it reopens.
  scenario "closed runway" closedStream
    [(closedUse, [1, 1, 1, 1, 1], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1])]
    [(1, 1, 1, [closedUse], 1, 2)]
  scenario "reopened runway" (closedStream ++ [⟨11, .reopened 1 1⟩])
    [(closedUse, [1, 1, 1, 1, 1, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]
    [(1, 1, 1, [closedUse], 1, 1)]
  -- A malformed record, a visit of another runway, and two visits of one member.
  scenario "malformed, other runway, repeated visits" mixed
    [(broken, [3, 2, 2, 2, 2, 2, 2, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (elsewhere, [2, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]),
      (firstVisit, [2, 2, 2, 1, 1, 1, 1, 2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (secondVisit, [2, 2, 2, 2, 2, 2, 2, 1, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1])]
    [(1, 1, 1, [broken], 3, 3), (1, 1, 1, [elsewhere], 1, 1), (1, 2, 1, [elsewhere], 2, 2),
      (1, 1, 1, [firstVisit, elsewhere], 1, 1), (1, 1, 1, [firstVisit, secondVisit], 1, 2),
      (1, 1, 1, [broken, firstVisit, secondVisit], 3, 2), (1, 1, 1, [], 1, 1), (1, 1, 0, [], 3, 3)]
  -- The dated record of `Demos.ATC.Convoy.Cases`, in both bindings, on an incomplete roster.
  scenario "dated record at the threshold" atThreshold
    [(vehicle, [1, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]),
      (vehicleAfter, [1, 1], [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1])]
    [(1, 1, 0, [vehicle], 3, 2), (1, 1, 0, [vehicleAfter], 3, 2)]
  scenario "dated record after the stop" afterStop
    [(vehicle, [1, 1, 1, 1], [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
      (vehicleAfter, [1, 1, 1, 1], [1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1])]
    [(1, 1, 0, [vehicle], 2, 2), (1, 1, 0, [vehicleAfter], 2, 2)]

/-- The remaining flags that a scenario intends for the visit `p` after the stream `h`. -/
def intendDetails (name : String) (p : Party) (h : List Words.Input) (intended : List UInt64) :
    IO Unit := do
  let specified := detailsOf p.binding (record p h)
  unless specified == intended do
    throw <| IO.userError s!"{name}, key {p.visit.key}: the specification gives {specified}, \
      not {intended}"
  checkDetails (layout p.binding (record p h)) intended

def remaining : IO Unit := do
  -- The follower's crossing instruction is in force; the closure and its agreement, the area's
  -- agreement with two-way communication, the prior crossing with the later instruction, and the
  -- runway of the covering work, B after the first coverage and C after the newer one.
  intendDetails "convoy" follower convoy [1, 1, 0, 0, 0, 0, 0, 0, 0]
  intendDetails "closed runway" closedUse closedStream [1, 0, 1, 1, 0, 0, 0, 0, 0]
  intendDetails "safety area" inArea areaStream [1, 0, 0, 0, 1, 1, 0, 0, 0]
  intendDetails "repeated visits" secondVisit mixed [1, 1, 0, 0, 0, 0, 1, 0, 0]
  intendDetails "coverage" covered coverStream [1, 0, 0, 0, 0, 0, 0, 1, 2]
  intendDetails "newer coverage" renewed coverEnds [1, 0, 0, 0, 0, 0, 0, 1, 3]

/-! ## Raw words -/

def runwayTag (t : UInt64) : Bool := [1, 7, 8, 9, 11, 12, 13, 14].contains t

/-- Every event for the runway words `(a, s)`. -/
def allEvents (a s : UInt64) : List Words.Event :=
  (List.range 27).filterMap fun n =>
    let t := (n + 1).toUInt64
    eventOf t (if runwayTag t then a else 0) (if runwayTag t then s else 0)

/-- Reachable states: a visit, a stream, and the inputs of the stream so far. -/
def reached : List (Party × List Words.Input) :=
  [(lead, []), (follower, convoy), (covered, coverStream), (early, prematureStream.take 3),
    (broken, mixed.take 1), (inArea, areaStream)]

def zeros : List UInt64 := List.replicate 15 0

def raw : IO Unit := do
  for (p, h) in reached do
    let w := layout p.binding (record p h)
    let v := p.visit
    -- Every event of the runways A, B, the zero words, and the largest words, from the visit's
    -- key and from another key.
    for (a, s) in ([(1, 1), (1, 2), (0, 0), (top, top)] : List (UInt64 × UInt64)) do
      for e in allEvents a s do
        for subject in [v.key, v.key + 100] do
          let i : Words.Input := ⟨subject, e⟩
          checkObserve v v.previous w subject e.tag e.runway.1 e.runway.2
            (layout p.binding (record p (h ++ [i])), reply v.key (record p h) i)
    -- Refused tags, nonzero runway words on a tag that names no runway, and previous-runway
    -- words above 1.
    for tag in ([0, 28, 29, 255, 4294967296, top] : List UInt64) do
      for (a, s) in ([(0, 0), (1, 1)] : List (UInt64 × UInt64)) do
        for subject in [v.key, v.key + 100] do
          checkObserve v v.previous w subject tag a s (w, 0)
    for tag in ([2, 3, 5, 6, 10, 15, 17, 19, 20, 22, 24, 26, 27] : List UInt64) do
      for (a, s) in ([(1, 0), (0, 1), (top, top)] : List (UInt64 × UInt64)) do
        for subject in [v.key, v.key + 100] do
          checkObserve v v.previous w subject tag a s (w, 0)
    for pred in ([2, 3, top] : List UInt64) do
      for tag in ([1, 3, 19, 20] : List UInt64) do
        for subject in [v.key, v.key + 100] do
          checkObserve v pred w subject tag (if tag == 1 then 1 else 0) (if tag == 1 then 1 else 0)
            (w, 0)
  -- State words that `valid` refuses: out of range, or a covering runway without coverage.
  let refused : List Words.Words :=
    [(4096, 0, 0, 0), (8191, 0, 0, 0), (4294967296, 0, 0, 0), (top, 0, 0, 0), (0, 4096, 0, 0),
      (0, top, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, top, top), (1, 7, 1, 2),
      (0, 4095 - 8, 3, 0)]
  for w in refused do
    checkFindings w zeros
    checkDetails w (List.replicate 9 0)
    for tag in ([1, 2, 9, 19, 20] : List UInt64) do
      let a : UInt64 := if tag == 1 || tag == 9 then 1 else 0
      for subject in [lead.visit.key, lead.visit.key + 100] do
        checkObserve lead.visit 0 w subject tag a a (w, 0)
    checkTally 1 1 (0, 0, 0) 1 1 w (0, 0, 1)
    checkTally 1 1 (1, 1, 0) 1 1 w (1, 1, 1)
    checkTally 1 1 (0, 0, 0) 1 2 w (0, 0, 0)
    checkTally 1 1 (1, 0, 1) 1 2 w (1, 0, 1)
  -- Valid words that no record reaches count by their flags.
  checkFindings (2048, 0, 0, 0) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  checkFindings (256, 0, 0, 0) [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  checkFindings (0, 8, 0, 0) [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  checkDetails (0, 8, 0, 0) [1, 0, 0, 0, 0, 0, 0, 0, 0]
  checkDetails (0, 8, top, 7) [1, 0, 0, 0, 0, 0, 0, top, 7]
  checkDetails (0, 4095, 1, 2) [1, 1, 1, 1, 1, 1, 1, 1, 2]
  checkTally 1 1 (0, 0, 0) 1 1 (256, 0, 0, 0) (1, 0, 0)
  checkTally 1 1 (0, 0, 0) 1 1 (0, 4, 0, 0) (0, 1, 0)
  checkTally 1 1 (0, 0, 0) 1 1 (2048, 0, 0, 0) (0, 0, 1)
  -- Tally words above 1 count as set and make the tally doubtful, on any runway.
  checkTally 1 1 (2, 0, 0) 1 2 (0, 0, 0, 0) (1, 0, 1)
  checkTally 1 1 (0, top, 0) 1 2 (0, 0, 0, 0) (0, 1, 1)
  checkTally 1 1 (0, 0, 5) 1 2 (0, 0, 0, 0) (0, 0, 1)
  checkTally 1 1 (2, 0, 0) 1 1 (0, 0, 0, 0) (1, 0, 1)
  checkTally 1 1 (0, 0, top) 1 1 (0, 0, 0, 0) (0, 0, 1)
  -- The complete word 1 alone starts a tally without doubt.
  checkStart 0 (0, 0, 1)
  checkStart 1 (0, 0, 0)
  checkStart 2 (0, 0, 1)
  checkStart top (0, 0, 1)
  -- Verdicts of every tally of single bits, and two zeros for tally words above 1.
  checkVerdict (0, 0, 0) (1, 1)
  checkVerdict (1, 0, 0) (2, 1)
  checkVerdict (0, 1, 0) (1, 2)
  checkVerdict (0, 0, 1) (3, 3)
  checkVerdict (1, 1, 0) (2, 2)
  checkVerdict (1, 0, 1) (2, 3)
  checkVerdict (0, 1, 1) (3, 2)
  checkVerdict (1, 1, 1) (2, 2)
  checkVerdict (2, 0, 0) (0, 0)
  checkVerdict (0, 2, 0) (0, 0)
  checkVerdict (0, 0, 2) (0, 0)
  checkVerdict (top, top, top) (0, 0)

def cases : IO Unit := do
  scenarios
  remaining
  raw

end TestSupport.ATC.Convoy
