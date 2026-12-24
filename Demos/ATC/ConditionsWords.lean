module

public import Demos.ATC.ConditionsProof

@[expose] public section

/-! Words for the conditions model.  Every export takes the host's identity word for the call
first and returns it first.  Every export but `decision` then returns a code: 0 when it applied
an event or answered a query, 1 for a tag outside its range, and 2 for an invalid word.  A
nonzero code returns the stored words as received.  A flag word is 1 for true and 0 for false,
and any other flag word is invalid.  Validity checks the range of each word: words in range that
no history reaches, such as an advisory issued but never opened, return code 0 and the checker's
step on their decoded state.

* A condition is four words: its version, `pending` (a recovery for the version is due),
  `disordered`, and `ever` (some change of it did not raise the version).
* A row is ten words: the accepted report's revision, version, outcome, start, stop, and receipt,
  and the flags `conflict`, `forward`, `current`, and `unsettled`.  An outcome word is 0 for
  indeterminate, 1 for positive, and 2 for negative, and any other outcome word is invalid.
* A notice is six flags: received, copied, confirmed, relayed, unreachable, and NOTAM.
* An advisory is three words: the flags `opened` and `issued` and the earliest issue time.
* A pilot request is four words: its stage, at most 7, and the flags `requested`, `improper`,
  and `ownRisk`.

All words of a state that the host has not stored are 0, except that a row of a condition whose
`ever` flag is 1 starts unsettled. -/

namespace Demos.ATC.Conditions

def bit (b : Bool) : UInt64 := if b then 1 else 0

def isFlag (w : UInt64) : Bool := decide (w ≤ 1)

structure CondWords where
  version : UInt64
  pending : UInt64
  disordered : UInt64
  ever : UInt64
  deriving DecidableEq, Repr

structure ReportWords where
  revision : UInt64
  version : UInt64
  outcome : UInt64
  start : UInt64
  stop : UInt64
  received : UInt64
  deriving DecidableEq, Repr

structure RowWords where
  revision : UInt64
  version : UInt64
  outcome : UInt64
  start : UInt64
  stop : UInt64
  received : UInt64
  conflict : UInt64
  forward : UInt64
  current : UInt64
  unsettled : UInt64
  deriving DecidableEq, Repr

structure NoticeWords where
  received : UInt64
  copied : UInt64
  confirmed : UInt64
  relayed : UInt64
  unreachable : UInt64
  notam : UInt64
  deriving DecidableEq, Repr

structure AdvisoryWords where
  opened : UInt64
  issued : UInt64
  earliest : UInt64
  deriving DecidableEq, Repr

structure PilotWords where
  stage : UInt64
  requested : UInt64
  improper : UInt64
  ownRisk : UInt64
  deriving DecidableEq, Repr

/-- The reply of `condition`: the new condition words and 1 when the change did not raise the
version, so that the host disturbs the condition's stored rows. -/
structure CondReply where
  id : UInt64
  code : UInt64
  words : CondWords
  disturb : UInt64
  deriving DecidableEq, Repr

structure RowReply where
  id : UInt64
  code : UInt64
  words : RowWords
  deriving DecidableEq, Repr

structure StatusReply where
  id : UInt64
  code : UInt64
  status : UInt64
  deriving DecidableEq, Repr

/-- The reply of `notice`: the new words and the outstanding copy, confirmation, relay, and
NOTAM. -/
structure NoticeReply where
  id : UInt64
  code : UInt64
  words : NoticeWords
  copy : UInt64
  confirm : UInt64
  relay : UInt64
  notam : UInt64
  deriving DecidableEq, Repr

/-- The reply of `advisory`: the new words and a status code, 0 for an applied step. -/
structure AdvisoryReply where
  id : UInt64
  code : UInt64
  words : AdvisoryWords
  status : UInt64
  deriving DecidableEq, Repr

/-- The reply of `pilot`: the new words and the flags inform due, deny due, may advise, improper
advisory, and own-risk advisory. -/
structure PilotReply where
  id : UInt64
  code : UInt64
  words : PilotWords
  inform : UInt64
  deny : UInt64
  may : UInt64
  improper : UInt64
  ownRisk : UInt64
  deriving DecidableEq, Repr

def condValid (w : CondWords) : Bool := isFlag w.pending && isFlag w.disordered && isFlag w.ever

/-- Tag 0 is a change to version `v`, and tag 1 a recovery for version `v`. -/
def condition (id tag : UInt64) (w : CondWords) (v : UInt64) : CondReply :=
  if condValid w then
    if tag = 0 then
      if w.version < v then ⟨id, 0, ⟨v, 1, 0, w.ever⟩, 0⟩
      else ⟨id, 0, ⟨w.version, w.pending, 1, 1⟩, 1⟩
    else if tag = 1 then
      if v = w.version then ⟨id, 0, ⟨w.version, 0, w.disordered, w.ever⟩, 0⟩
      else ⟨id, 0, w, 0⟩
    else ⟨id, 1, w, 0⟩
  else ⟨id, 2, w, 0⟩

def rowValid (s : RowWords) : Bool :=
  decide (s.outcome ≤ 2) && isFlag s.conflict && isFlag s.forward && isFlag s.current &&
    isFlag s.unsettled

/-- A report of the row, read against its condition's words. -/
def report (id : UInt64) (c : CondWords) (s : RowWords) (x : ReportWords) : RowReply :=
  if condValid c && rowValid s && decide (x.outcome ≤ 2) then
    if s.revision < x.revision then
      ⟨id, 0, ⟨x.revision, x.version, x.outcome, x.start, x.stop, x.received, 0,
        bit (decide (c.version < x.version)),
        bit (x.version == c.version && c.pending == 0),
        bit (s.unsettled == 1 &&
          !(x.version == c.version && c.pending == 0 && c.disordered == 0))⟩⟩
    else if x.revision = s.revision ∧ s.revision ≠ 0 ∧
        (x.version ≠ s.version ∨ x.outcome ≠ s.outcome ∨ x.start ≠ s.start ∨ x.stop ≠ s.stop) then
      ⟨id, 0, ⟨s.revision, s.version, s.outcome, s.start, s.stop, s.received, 1, s.forward,
        s.current, s.unsettled⟩⟩
    else ⟨id, 0, s⟩
  else ⟨id, 2, s⟩

/-- A change of the row's condition that did not raise its version. -/
def disturb (id : UInt64) (s : RowWords) : RowReply :=
  if rowValid s then
    ⟨id, 0, ⟨s.revision, s.version, s.outcome, s.start, s.stop, s.received, s.conflict,
      s.forward, s.current, 1⟩⟩
  else ⟨id, 2, s⟩

def flag (w : UInt64) : Bool := w == 1

def outcomeOf (w : UInt64) : Outcome :=
  if w = 1 then .positive else if w = 2 then .negative else .indeterminate

/-- The checker's state of a condition's words. -/
def condState (w : CondWords) : CondState := ⟨w.version, !flag w.pending, flag w.disordered⟩

/-- The checker's state of a row's words. -/
def rowState (s : RowWords) : RowState :=
  ⟨⟨s.revision, s.version, outcomeOf s.outcome, s.start, s.stop, s.received⟩, flag s.conflict,
    flag s.forward, flag s.current, flag s.unsettled⟩

/-- `RowState.status`, under a name that the compiled module can list. -/
def rowStatus (s : RowState) (c : CondState) (t : UInt64) : Status :=
  if c.disordered || s.unsettled then .inconsistent
  else if s.report.revision = 0 then .pending
  else if s.conflict || s.forward || decide (s.report.stop < s.report.start) then .inconsistent
  else if t < s.report.received then .unknown
  else if !(s.current && decide (s.report.version = c.version)) then
    if c.recovered then .pending else .unknown
  else if t < s.report.start ∨ s.report.stop < t then .unknown
  else
    match s.report.outcome with
    | .positive => .met
    | .negative => .failed
    | .indeterminate => .unknown

/-- `Status.code`, under a name that the compiled module can list. -/
def statusWord : Status → UInt64
  | .met => 1
  | .failed => 2
  | .pending => 3
  | .unknown => 4
  | .inconsistent => 5

/-- The status code of a row at a query time: 1 met, 2 failed, 3 pending, 4 unknown, and
5 inconsistent. -/
def statusCode (c : CondWords) (s : RowWords) (t : UInt64) : UInt64 :=
  statusWord (rowStatus (rowState s) (condState c) t)

def status (id : UInt64) (c : CondWords) (s : RowWords) (t : UInt64) : StatusReply :=
  if condValid c && rowValid s then ⟨id, 0, statusCode c s t⟩ else ⟨id, 2, 0⟩

def noticeValid (w : NoticeWords) : Bool :=
  isFlag w.received && isFlag w.copied && isFlag w.confirmed && isFlag w.relayed &&
    isFlag w.unreachable && isFlag w.notam

/-- Tags 0 to 5 in the order of `NoticeStep`; each step after the receipt counts only after it. -/
def noticeStep (w : NoticeWords) (tag : UInt64) : NoticeWords :=
  if tag = 0 then ⟨1, w.copied, w.confirmed, w.relayed, w.unreachable, w.notam⟩
  else if tag = 1 then
    ⟨w.received, bit (w.copied == 1 || w.received == 1), w.confirmed, w.relayed, w.unreachable,
      w.notam⟩
  else if tag = 2 then
    ⟨w.received, w.copied, bit (w.confirmed == 1 || w.received == 1), w.relayed, w.unreachable,
      w.notam⟩
  else if tag = 3 then
    ⟨w.received, w.copied, w.confirmed, bit (w.relayed == 1 || w.received == 1), w.unreachable,
      w.notam⟩
  else if tag = 4 then
    ⟨w.received, w.copied, w.confirmed, w.relayed, bit (w.unreachable == 1 || w.received == 1),
      w.notam⟩
  else if tag = 5 then
    ⟨w.received, w.copied, w.confirmed, w.relayed, w.unreachable,
      bit (w.notam == 1 || w.unreachable == 1)⟩
  else w

/-- Tags 0 to 5 are the steps of 3-3-1, and tag 6 asks for the duties without a step. -/
def notice (id : UInt64) (w : NoticeWords) (authoritative military tag : UInt64) : NoticeReply :=
  if noticeValid w && isFlag authoritative && isFlag military then
    if tag ≤ 6 then
      let n := noticeStep w tag
      ⟨id, 0, n, bit (n.received == 1 && n.copied == 0),
        bit (n.received == 1 && authoritative == 0 && military == 0 && n.confirmed == 0),
        bit (n.received == 1 && n.relayed == 0), bit (n.unreachable == 1 && n.notam == 0)⟩
    else ⟨id, 1, w, 0, 0, 0, 0⟩
  else ⟨id, 2, w, 0, 0, 0, 0⟩

def advisoryValid (w : AdvisoryWords) : Bool := isFlag w.opened && isFlag w.issued

/-- The status code of an advisory: 1 closed, 2 due, 3 overdue, 4 timely, and 5 late. -/
def advisoryCode (w : AdvisoryWords) (deadline t : UInt64) : UInt64 :=
  if !(w.opened == 1) then 1
  else if w.issued == 1 && decide (w.earliest ≤ t) then
    if w.earliest ≤ deadline then 4 else 5
  else if t ≤ deadline then 2
  else 3

/-- Tag 0 opens the advisory, tag 1 issues it at time `x`, and tag 2 asks for its status at time
`x`.  A step answers 0, which acknowledges it. -/
def advisory (id : UInt64) (w : AdvisoryWords) (deadline tag x : UInt64) : AdvisoryReply :=
  if advisoryValid w then
    if tag = 0 then ⟨id, 0, ⟨1, w.issued, w.earliest⟩, 0⟩
    else if tag = 1 then
      if w.opened = 1 then
        ⟨id, 0, ⟨1, 1, if w.issued = 1 ∧ w.earliest ≤ x then w.earliest else x⟩, 0⟩
      else ⟨id, 0, w, 0⟩
    else if tag = 2 then ⟨id, 0, w, advisoryCode w deadline x⟩
    else ⟨id, 1, w, 0⟩
  else ⟨id, 2, w, 0⟩

def pilotValid (w : PilotWords) : Bool :=
  decide (w.stage ≤ 7) && isFlag w.requested && isFlag w.improper && isFlag w.ownRisk

/-- The request's words after tag `tag`: 0 to 6 the steps of 3-3-2 in their order, 7 a change of
the request's dependency, and 8 a query. -/
def pilotStep (w : PilotWords) (disordered tag : UInt64) : PilotWords :=
  if tag = 7 then ⟨if w.requested = 1 then 1 else 0, w.requested, w.improper, w.ownRisk⟩
  else if tag = 8 then w
  else
    ⟨if w.stage < 7 ∧ tag = w.stage then w.stage + 1 else w.stage,
      bit (w.requested == 1 || tag == 0),
      bit (w.improper == 1 || (tag == 6 && !(disordered == 0 && decide (6 ≤ w.stage)))),
      bit (w.ownRisk == 1 || (tag == 6 && disordered == 0 && decide (6 ≤ w.stage)))⟩

/-- `disordered` is the flag of the request's dependency. -/
def pilot (id : UInt64) (w : PilotWords) (disordered tag : UInt64) : PilotReply :=
  if pilotValid w && isFlag disordered then
    if tag ≤ 8 then
      let n := pilotStep w disordered tag
      ⟨id, 0, n, bit (n.stage == 1), bit (n.stage == 3),
        bit (disordered == 0 && decide (6 ≤ n.stage)), n.improper, n.ownRisk⟩
    else ⟨id, 1, w, 0, 0, 0, 0, 0⟩
  else ⟨id, 2, w, 0, 0, 0, 0, 0⟩

/-- One step of the decision over the required rows: the accumulator 1 eligible, 2 refused, or
3 withheld, and a row's status code.  The host folds it from 1; 0 marks an invalid word. -/
def decision (id acc st : UInt64) : UInt64 × UInt64 :=
  if 1 ≤ acc ∧ acc ≤ 3 ∧ 1 ≤ st ∧ st ≤ 5 then
    (id, if acc = 2 ∨ st = 2 then 2 else if acc = 3 ∨ st ≠ 1 then 3 else 1)
  else (id, 0)

end Demos.ATC.Conditions
