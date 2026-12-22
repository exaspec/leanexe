module

public import Demos.ATC.Outage
public import Demos.ATC.OutageWords

@[expose] public section

/-! Cases of the outage export.  A reference host keeps the stream of events, takes each change's
record with `recordOf`, derives the words of each call from the record by its own tables
(`actWords`, `stateOf`, `brokenState`), and takes the expected findings from the specification's
predicates `Carriers`, `Content`, `Closure`, `Inspector`, `Operations`, `Available`, and `Closed`
through `codeWhere`, which requires exactly one outcome.  The expected state words come from the
record too: the facts word from `facts`, `Passed`, the kinds, and `Operated`, and the duties word
from `Early` and `Ever` with the classifiers of each act.  A contradictory record keeps the words
of its longest consistent prefix with the conflict bit, and a record that begins with a
contradictory change keeps the words of that change.  None of these reads the export functions'
internal steps.  The proposal cases take the coverage word as the code of `Rescue.Operation`, fold
`permit` over the capability now of every change of the stream with each step's expected word from
`Proposal` and `Available`, check the folded word against `Capability`, and take the expected reply
from `Proposal`.  Each scenario also states the findings that it intends for its
first key.  The raw cases send refused words, extreme keys and times, and every act after every
change before and after the boundary. -/

namespace TestSupport.ATC.Outage

open Demos.ATC.Outage
open Demos.ATC.Rescue (Outcome Operation ready Change Condition Evidence kinds)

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

def top : UInt64 := 18446744073709551615

def truthCode : Option Bool → UInt64
  | none => 0 | some true => 1 | some false => 2

/-- The words of an act: tag, x, y, z. -/
def actWords : Act → List UInt64
  | .change u z => [1, truthCode u, truthCode z, 0]
  | .carriers a b c => [2, truthCode a, truthCode b, truthCode c]
  | .notam a c => [3, truthCode a, truthCode c, 0]
  | .inspector a => [4, truthCode a, 0, 0]
  | .due => [5, 0, 0, 0]
  | .operation => [6, 0, 0, 0]
  | .restored => [7, 0, 0, 0]
  | .clock => [8, 0, 0, 0]

def bitOf (b : Bool) (n : UInt64) : UInt64 := if b then n else 0

/-- The findings of a record. -/
def findingsOf (rs : List (Act × UInt64)) : List UInt64 :=
  [codeWhere (Carriers rs), codeWhere (Content rs), codeWhere (Closure rs),
    codeWhere (Inspector rs), codeWhere (Operations rs), codeWhere (Available rs),
    codeWhere (Closed rs)]

/-- The state words of a record read as consistent: the time of its last event, the facts word,
and the duties word; three zeros for the empty record. -/
def stateOf (rs : List (Act × UInt64)) : List UInt64 :=
  if rs.isEmpty then [0, 0, 0]
  else
    let f := facts rs
    let early (p : Act → Bool) := decide (Early rs p)
    let ever (p : Act → Bool) := decide (Ever rs p)
    [(rs.getLast?.map (·.2)).getD 0,
      1 + truthCode f.1 * 4 + truthCode f.2 * 16 + bitOf (decide (Passed rs)) 64 +
        bitOf (decide (Act.restored ∈ kinds rs)) 128 + bitOf (decide (Operated rs)) 256,
      bitOf (early carrierDone) 1 + bitOf (early carrierMay) 2 + bitOf (early contentDone) 4 +
        bitOf (early contentMay) 8 + bitOf (early closureDone) 16 + bitOf (early closureMay) 32 +
        bitOf (early inspectorDone) 64 + bitOf (early inspectorMay) 128 +
        bitOf (ever closureDone) 256 + bitOf (ever closingUnknown) 512]

/-- The state words of a contradictory record: those of its longest consistent prefix, or of its
first event when that is the change, with the conflict bit. -/
def brokenState (rs : List (Act × UInt64)) : List UInt64 :=
  let n := ((List.range (rs.length + 1)).filter fun i => !decide (Broken (rs.take i))).getLast?.getD 0
  let base := match rs.take n, rs[n]? with
    | [], some (.change u z, t) => stateOf [(.change u z, t)]
    | p, _ => stateOf p
  [base[0]!, base[1]! + 2, base[2]!]

def wordsOf (rs : List (Act × UInt64)) : List UInt64 :=
  if decide (Broken rs) then brokenState rs else stateOf rs

def outageCall (k : UInt64) (state : List UInt64) (key : UInt64) (w : List UInt64) (t : UInt64)
    (expected : List UInt64) : IO Unit := do
  let r := match state, w with
    | [l, f, d], [tag, x, y, z] => Demos.ATC.Outage.Words.outage k l f d key tag x y z t
    | _, _ => (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
  check s!"outage {k} {state} {key} {w} {t}" expected [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
    r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2]
  IO.println s!"atcOutage|outage|list:i64,i64,i64,i64,i64,i64,i64,i64,i64,i64|{
    args ([k] ++ state ++ [key] ++ w ++ [t])}|{results expected}|0|0"

/-- The call of the change `k`, with the words of its record `rs`, for the event `e`.  Returns the
record after the event. -/
def extend (k : UInt64) (rs : List (Act × UInt64)) (e : Event) : IO (List (Act × UInt64)) := do
  let next := if e.key == k then rs ++ [(e.act, e.time)] else rs
  outageCall k (wordsOf rs) e.key (actWords e.act) e.time (wordsOf next ++ findingsOf next)
  return next

/-- A stream of events.  The host tracks each key of `keys` from three zero words and calls
`outage` for every event on the words of every tracked key.  The intended findings after each
event are those of the first key. -/
def stream (keys : List UInt64) (events : List (Event × List UInt64)) : IO Unit := do
  let mut es : List Event := []
  for (e, intended) in events do
    let next := es ++ [e]
    let f := findingsOf (recordOf keys.head! next)
    unless f == intended do
      throw <| IO.userError s!"{repr next}: the specification gives {f}, not {intended}"
    for k in keys do
      let rs ← extend k (recordOf k es) e
      unless rs == recordOf k next do
        throw <| IO.userError s!"{repr next}: the record of {k} differs from recordOf"
    es := next

def ev (k : UInt64) (a : Act) (t : UInt64) (intended : List UInt64) : Event × List UInt64 :=
  (⟨k, a, t⟩, intended)

def yes : Option Bool := some true
def no : Option Bool := some false
def unk : Option Bool := none

/-! ## Streams -/

def streams : IO Unit := do
  -- A partial reduction notified before the boundary; a later change leaves its findings.
  stream [1, 2] [ev 1 (.change yes no) 100 [3, 3, 1, 1, 1, 1, 3],
    ev 1 (.carriers yes yes yes) 200 [1, 3, 1, 1, 1, 1, 3],
    ev 1 (.notam yes no) 300 [1, 1, 1, 1, 1, 1, 3], ev 1 .due 400 [1, 1, 1, 1, 1, 1, 3],
    ev 2 (.change yes yes) 1000 [1, 1, 1, 1, 1, 1, 3], ev 2 .due 1300 [1, 1, 1, 1, 1, 1, 3]]
  -- The NOTAM does not notify the carriers, and a notice after the boundary is late.
  stream [1] [ev 1 (.change yes no) 100 [3, 3, 1, 1, 1, 1, 3],
    ev 1 (.notam yes no) 300 [3, 1, 1, 1, 1, 1, 3], ev 1 .due 400 [2, 1, 1, 1, 1, 1, 3],
    ev 1 (.carriers yes yes yes) 500 [2, 1, 1, 1, 1, 1, 3]]
  -- The order of events at the boundary's second.
  stream [1] [ev 1 (.change yes no) 100 [3, 3, 1, 1, 1, 1, 3],
    ev 1 (.notam yes no) 300 [3, 1, 1, 1, 1, 1, 3],
    ev 1 (.carriers yes yes yes) 400 [1, 1, 1, 1, 1, 1, 3], ev 1 .due 400 [1, 1, 1, 1, 1, 1, 3]]
  stream [1] [ev 1 (.change yes no) 100 [3, 3, 1, 1, 1, 1, 3],
    ev 1 (.notam yes no) 300 [3, 1, 1, 1, 1, 1, 3], ev 1 .due 400 [2, 1, 1, 1, 1, 1, 3],
    ev 1 (.carriers yes yes yes) 400 [2, 1, 1, 1, 1, 1, 3]]
  -- Notices from an incomplete list, of unknown completeness, without match, or by another
  -- channel.
  stream [1] [ev 1 (.change yes no) 100 [3, 3, 1, 1, 1, 1, 3],
    ev 1 (.carriers unk yes yes) 200 [3, 3, 1, 1, 1, 1, 3],
    ev 1 (.carriers no yes yes) 210 [3, 3, 1, 1, 1, 1, 3], ev 1 .due 400 [4, 2, 1, 1, 1, 1, 3],
    ev 1 (.carriers yes yes yes) 500 [4, 2, 1, 1, 1, 1, 3]]
  stream [1] [ev 1 (.change yes no) 100 [3, 3, 1, 1, 1, 1, 3],
    ev 1 (.carriers yes no yes) 200 [3, 3, 1, 1, 1, 1, 3],
    ev 1 (.carriers yes yes no) 210 [3, 3, 1, 1, 1, 1, 3],
    ev 1 (.notam yes no) 300 [3, 1, 1, 1, 1, 1, 3], ev 1 .due 400 [2, 1, 1, 1, 1, 1, 3]]
  -- Zero capability notified and closed, an operation, the return, and a later operation.
  stream [2, 1] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.carriers yes yes yes) 1010 [1, 3, 3, 3, 3, 2, 3],
    ev 2 (.notam yes yes) 1020 [1, 1, 1, 3, 3, 2, 1],
    ev 2 (.inspector yes) 1030 [1, 1, 1, 1, 3, 2, 1], ev 2 .due 1300 [1, 1, 1, 1, 3, 2, 1],
    ev 2 .operation 3600 [1, 1, 1, 1, 2, 2, 1], ev 2 .restored 7200 [1, 1, 1, 1, 2, 1, 1],
    ev 2 .operation 7300 [1, 1, 1, 1, 2, 1, 1]]
  -- A NOTAM without the closure at zero, the inspector notice missed, and a later correction.
  stream [2] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.carriers yes yes yes) 1010 [1, 3, 3, 3, 3, 2, 3],
    ev 2 (.notam yes no) 1020 [1, 1, 3, 3, 3, 2, 3], ev 2 .due 1300 [1, 1, 2, 2, 3, 2, 3],
    ev 2 (.notam yes yes) 1400 [1, 1, 2, 2, 3, 2, 1],
    ev 2 (.inspector yes) 1410 [1, 1, 2, 2, 3, 2, 1], ev 2 .restored 2000 [1, 1, 2, 2, 1, 1, 1]]
  -- The inspector notice that did not accompany the closure, and one of unknown accompaniment.
  stream [2] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.carriers yes yes yes) 1010 [1, 3, 3, 3, 3, 2, 3],
    ev 2 (.notam yes yes) 1020 [1, 1, 1, 3, 3, 2, 1],
    ev 2 (.inspector no) 1030 [1, 1, 1, 3, 3, 2, 1], ev 2 .due 1300 [1, 1, 1, 2, 3, 2, 1]]
  stream [2] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.carriers yes yes yes) 1010 [1, 3, 3, 3, 3, 2, 3],
    ev 2 (.notam yes yes) 1020 [1, 1, 1, 3, 3, 2, 1],
    ev 2 (.inspector unk) 1030 [1, 1, 1, 3, 3, 2, 1], ev 2 .due 1300 [1, 1, 1, 4, 3, 2, 1]]
  -- Below Index A with zero unknown, and with zero absent.
  stream [1] [ev 1 (.change yes unk) 100 [3, 3, 3, 3, 3, 4, 3],
    ev 1 (.carriers yes yes yes) 200 [1, 3, 3, 3, 3, 4, 3],
    ev 1 (.notam yes no) 300 [1, 1, 3, 3, 3, 4, 3], ev 1 .due 400 [1, 1, 4, 4, 3, 4, 3],
    ev 1 .operation 500 [1, 1, 4, 4, 4, 4, 3]]
  stream [1] [ev 1 (.change yes no) 100 [3, 3, 1, 1, 1, 1, 3], ev 1 .due 400 [2, 2, 1, 1, 1, 1, 3],
    ev 1 .operation 500 [2, 2, 1, 1, 1, 1, 3]]
  -- The partial reduction and the transition to zero under a fresh key: notices of the earlier
  -- change, a closing NOTAM and an inspector notice among them, issued before the zero change's
  -- boundary, do not answer it; the same notices under its key answer it.
  for (k, after) in [((1 : UInt64), [2, 2, 2, 2, 3, 2, 3]), (2, [1, 1, 1, 1, 3, 2, 1])] do
    let other := k == 1
    stream [2, 1] [ev 1 (.change yes no) 100 [1, 1, 1, 1, 1, 1, 3],
      ev 1 (.carriers yes yes yes) 200 [1, 1, 1, 1, 1, 1, 3],
      ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
      ev k (.carriers yes yes yes) 1100 (if other then [3, 3, 3, 3, 3, 2, 3]
        else [1, 3, 3, 3, 3, 2, 3]),
      ev k (.notam yes yes) 1110 (if other then [3, 3, 3, 3, 3, 2, 3] else [1, 1, 1, 3, 3, 2, 1]),
      ev k (.inspector yes) 1120 (if other then [3, 3, 3, 3, 3, 2, 3] else [1, 1, 1, 1, 3, 2, 1]),
      ev 2 .due 1300 after]
  -- Notices under the zero change's key whose content does not state the change, with the
  -- closure held fixed.
  stream [2] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.carriers yes no yes) 1010 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.notam no yes) 1020 [3, 3, 1, 3, 3, 2, 1],
    ev 2 (.inspector yes) 1030 [3, 3, 1, 1, 3, 2, 1], ev 2 .due 1300 [2, 2, 1, 1, 3, 2, 1]]
  -- The inspector notice without a closing NOTAM, and with one only after the boundary.
  stream [2] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.carriers yes yes yes) 1010 [1, 3, 3, 3, 3, 2, 3],
    ev 2 (.inspector yes) 1030 [1, 3, 3, 3, 3, 2, 3], ev 2 .due 1300 [1, 2, 2, 2, 3, 2, 3]]
  stream [2] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.carriers yes yes yes) 1010 [1, 3, 3, 3, 3, 2, 3],
    ev 2 (.notam yes no) 1020 [1, 1, 3, 3, 3, 2, 3],
    ev 2 (.inspector yes) 1030 [1, 1, 3, 3, 3, 2, 3], ev 2 .due 1300 [1, 1, 2, 2, 3, 2, 3],
    ev 2 (.notam yes yes) 1400 [1, 1, 2, 2, 3, 2, 1]]
  -- An operation recorded under every change's key during zero capability.
  stream [2, 1] [ev 1 (.change yes no) 100 [1, 1, 1, 1, 1, 1, 3],
    ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 1 .operation 1400 [3, 3, 3, 3, 3, 2, 3], ev 2 .operation 1400 [3, 3, 3, 3, 2, 2, 3],
    ev 2 .restored 2000 [3, 3, 3, 3, 2, 1, 3]]
  -- Unknown facts, an operation, and the return.
  stream [2] [ev 2 (.change unk unk) 1000 [3, 3, 3, 3, 3, 4, 3],
    ev 2 .due 1300 [4, 4, 4, 4, 3, 4, 3], ev 2 .operation 1400 [4, 4, 4, 4, 4, 4, 3],
    ev 2 .restored 1500 [4, 4, 4, 4, 4, 1, 3]]
  -- A NOTAM of unknown closure.
  stream [2] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.carriers yes yes yes) 1010 [1, 3, 3, 3, 3, 2, 3],
    ev 2 (.notam yes unk) 1020 [1, 1, 3, 3, 3, 2, 4], ev 2 .due 1300 [1, 1, 4, 2, 3, 2, 4]]
  -- No numeric limit: without the boundary the duties stay pending.
  stream [2] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 .clock 1000000 [3, 3, 3, 3, 3, 2, 3], ev 2 .due 1000001 [2, 2, 2, 2, 3, 2, 3]]
  -- Contradictions.
  let five := [5, 5, 5, 5, 5, 5, 5]
  stream [2] [ev 2 (.change no yes) 1000 five, ev 2 (.carriers yes yes yes) 1010 five]
  stream [2] [ev 2 (.notam yes yes) 900 five, ev 2 (.change yes yes) 1000 five]
  stream [2] [ev 2 (.change yes no) 1000 [3, 3, 1, 1, 1, 1, 3], ev 2 (.change yes yes) 1100 five,
    ev 2 .due 1200 five]
  stream [2] [ev 2 (.change yes yes) 1000 [3, 3, 3, 3, 3, 2, 3],
    ev 2 (.carriers yes yes yes) 1010 [1, 3, 3, 3, 3, 2, 3], ev 2 (.notam yes yes) 990 five,
    ev 2 .restored 2000 five]
  -- Extreme keys and times, and an event of another change at an earlier time.
  stream [top, 1] [ev top (.change yes yes) 0 [3, 3, 3, 3, 3, 2, 3],
    ev 1 (.change yes no) 0 [3, 3, 3, 3, 3, 2, 3],
    ev top (.notam yes yes) top [3, 1, 1, 3, 3, 2, 1],
    ev 1 (.carriers yes yes yes) 5 [3, 1, 1, 3, 3, 2, 1],
    ev top .due top [2, 1, 1, 2, 3, 2, 1]]

/-! ## Proposed operations -/

def permitCall (c a expected : UInt64) : IO Unit := do
  check s!"permit {c} {a}" [expected] [Demos.ATC.Outage.Words.permit c a]
  IO.println s!"atcOutage|permit|i64|{args [c, a]}|{expected}|0|0"

def decodeOutcome (w : UInt64) : Outcome :=
  if w == 1 then .met else if w == 2 then .failed else if w == 3 then .pending
  else if w == 4 then .unknown else .inconsistent

/-- The keys of a stream, each once, in order of first appearance. -/
def keysOf (es : List Event) : List UInt64 :=
  es.foldl (fun ks e => if ks.contains e.key then ks else ks ++ [e.key]) []

/-- A proposed operation after the operational record `pre` and the stream `es`, with the reply
that the scenario intends.  The host folds `permit` over the capability now of every change of the
stream, from 1, each call's expected word being the join of the outcome so far with the change's
`Available`, checks the folded word against `Capability`, and calls `permit` with the coverage. -/
def propose (pre : List Change) (r l p : Option Nat) (es : List Event) (intended : UInt64) :
    IO Unit := do
  let coverage := Operation r l p (ready pre)
  let expected := codeWhere (Proposal coverage (Capability es))
  unless expected == intended do
    throw <| IO.userError s!"{repr es}: the specification gives {expected}, not {intended}"
  let mut acc : UInt64 := 1
  for k in keysOf es do
    let a := Available (recordOf k es)
    let next := codeWhere (Proposal (· = decodeOutcome acc) a)
    permitCall acc (codeWhere a) next
    acc := next
  check s!"{repr es}: the capability word" [codeWhere (Capability es)] [acc]
  permitCall (codeWhere coverage) acc expected

/-- The conditions of (d), with the notice to air carriers established or absent. -/
def established (informed : Bool) : List Change :=
  [.condition .procedures .established, .condition .recall .established,
    .condition .published .established,
    .condition .informed (if informed then .established else .absent)]

def proposals : IO Unit := do
  let reduced : List Event := [⟨1, .change yes no, 100⟩, ⟨1, .carriers yes yes yes, 200⟩,
    ⟨1, .notam yes no, 300⟩]
  let zero : List Event := [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes yes yes, 1010⟩,
    ⟨2, .notam yes yes, 1020⟩, ⟨2, .inspector yes, 1030⟩, ⟨2, .due, 1300⟩]
  let restored := zero ++ [⟨2, .restored, 7200⟩]
  let contradictory : List Event := [⟨2, .change no yes, 1000⟩]
  let unknown : List Event := [⟨2, .change unk unk, 1000⟩]
  let partialThenZero : List Event := reduced ++ [⟨1, .due, 400⟩] ++ zero
  for (pre, r, l, p) in [(([] : List Change), some 1, some 1, some 1),
      (established true, some 4, some 2, some 2)] do
    propose pre r l p reduced 1
    propose pre r l p zero 2
    propose pre r l p restored 1
    propose pre r l p unknown 4
    propose pre r l p contradictory 5
    propose pre r l p partialThenZero 2
    propose pre r l p (partialThenZero ++ [⟨2, .restored, 7200⟩]) 1
    propose pre r l p (⟨1, .change unk unk, 100⟩ :: contradictory) 5
    propose pre r l p (⟨1, .change unk unk, 100⟩ :: zero) 2
    propose pre r l p (⟨1, .change unk unk, 100⟩ :: restored) 4
    propose pre r l p [] 1
  -- Coverage failed: below Index A, a longer group than provided, and a reduction without the
  -- notice of (d).
  for (pre, r, l, p) in [(([] : List Change), some 1, some 1, some 0), ([], some 3, some 3, some 2),
      (established false, some 4, some 2, some 2)] do
    for es in [reduced, zero, restored, unknown, contradictory, partialThenZero] do
      propose pre r l p es 2
  -- Coverage unknown.
  propose [] (some 1) (some 1) none reduced 4
  propose [] (some 1) (some 1) none zero 2
  propose [] (some 1) (some 1) none unknown 4
  propose [] (some 1) (some 1) none contradictory 5

/-! ## Raw words -/

def allActs : List Act :=
  let t := [unk, yes, no]
  (t.flatMap fun u => t.map fun z => Act.change u z) ++
    (t.flatMap fun a => t.flatMap fun b => t.map fun c => Act.carriers a b c) ++
    (t.flatMap fun a => t.map fun c => Act.notam a c) ++ t.map Act.inspector ++
    [.due, .operation, .restored, .clock]

def rawWords : IO Unit := do
  -- Every act after every change, before and after the boundary, and at a decreasing time.
  for u in [unk, yes, no] do
    for z in [unk, yes, no] do
      let start ← extend 7 [] ⟨7, .change u z, 100⟩
      let passed ← extend 7 start ⟨7, .due, 150⟩
      for a in allActs do
        discard <| extend 7 start ⟨7, a, 200⟩
        discard <| extend 7 passed ⟨7, a, 200⟩
        discard <| extend 7 start ⟨7, a, 50⟩
        discard <| extend 7 passed ⟨8, a, 50⟩
  -- Refused keys and state words.
  let st := stateOf [(.change yes yes, 100)]
  let refused (k : UInt64) (state : List UInt64) (key : UInt64) (w : List UInt64) : IO Unit :=
    outageCall k state key w 200 (state ++ [0, 0, 0, 0, 0, 0, 0])
  refused 0 st 7 [5, 0, 0, 0]
  refused 7 st 0 [5, 0, 0, 0]
  for (f, d) in [((512 : UInt64), (0 : UInt64)), (top, 0), (1 + 3 * 4, 0), (1 + 3 * 16, 0),
      (st[1]!, 1024), (st[1]!, top)] do
    refused 7 [100, f, d] 7 [5, 0, 0, 0]
  -- Refused act words.
  for w in [[0, 0, 0, 0], [9, 0, 0, 0], [top, 0, 0, 0], [1, 3, 0, 0], [1, 0, 3, 0], [1, 1, 1, 1],
      [2, 3, 1, 1], [2, 1, 3, 1], [2, 1, 1, 3], [2, top, 1, 1], [3, 3, 0, 0], [3, 1, 3, 0],
      [3, 1, 1, 1], [4, 3, 0, 0], [4, 1, 1, 0], [4, 1, 0, 1], [5, 1, 0, 0], [6, 0, 1, 0],
      [7, 0, 0, 1], [8, top, 0, 0]] do
    refused 7 st 7 w
    refused 7 st 8 w
  -- Every pair of permit words.
  let ws : List UInt64 := [0, 1, 2, 3, 4, 5, 6, top]
  for c in ws do
    for a in ws do
      let expected :=
        if c == 0 || c > 5 || a == 0 || a > 5 then 0
        else codeWhere (Proposal (· = decodeOutcome c) (· = decodeOutcome a))
      permitCall c a expected

def cases : IO Unit := do
  streams
  proposals
  rawWords

end TestSupport.ATC.Outage
