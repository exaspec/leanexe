module

public import Demos.ATC.IssuedProof

@[expose] public section

/-! Airport conditions, evidence rows, and the duties that condition reports and pilot requests
create, over finite chronological histories.

## Dated rule interpretation

The inputs are selected paragraphs of FAA Order JO 7110.65BB Change 3, read as in force on
December 21, 2026.

| Paragraph | Reading used here |
|---|---|
| 3-1-1 | Service rests on known or observed traffic and conditions. |
| 3-1-7 | A position determination precedes movement-area authorization, taxi instructions, and takeoff clearance. |
| 3-3-1(a-d) | A received condition report is relayed to management, copied verbatim with the source's name, and confirmed when the source is not authoritative unless the military office is responsible.  When management cannot be reached, a NOTAM is issued and management is notified later. |
| 3-3-2 | A closed or unsafe runway precludes clearance for takeoff, landing, or touch-and-go.  The pilot is told of the condition.  On persistence the controller quotes the NOTAM and denies clearance.  On further insistence an own-risk advisory requires a judgment that the operation will not adversely affect other traffic.  An advisory is never a clearance. |
| 3-3-3 | Relevant condition information is issued in time for safe use. |

The order prescribes none of the following project rules: the five statuses of an evidence row
and the three-valued decision built on them, the treatment of a missing or pending item as no
observation, the position row that every authorization lists, revisions, lifetimes, condition
versions, the requirement of an observed recovery and a new report after a change, the
treatment of receipt times, the orders imposed on the steps of 3-3-1 and 3-3-2, the restart of a
pilot exchange at every change of the request's dependency, and the deadlines of 3-3-3, which
the caller supplies.

## Decisions

* Freshness and applicability: a report decides its row at a query time `t` when it is the row's
  accepted report (its revision exceeds 0 and every earlier revision of the row, and no later
  report has a greater revision), no later report repeats its revision with other contents, it
  names the version of its condition that was current when it arrived, it arrived after the
  observed recovery of that version or at version 0, which needs no recovery, no change of the
  condition followed it, the condition is not disordered and the row awaits no settlement of
  an earlier disorder, it was received by `t`, and `t` lies in its inclusive lifetime.  The
  status rules below give the answer when any of these fails.
* Evidence updates: a fresh revision replaces the row's report, and a stale or repeated report
  changes nothing.  A change that raises the condition's version removes the evidence of every
  row that depends on it until an observed recovery and a new report for the new version.  A
  change that does not raise the version is mistimed or out of order: it makes every row of the
  condition, with or without a report, inconsistent until a change with a greater version, its
  observed recovery, and a report of the row with a fresh revision made for the version current
  on its arrival while the condition is not disordered.  A report that names a version before its
  change arrives is inconsistent until a fresh revision replaces it.
* Closures: closing, reopening, and reclosing a runway are change events of its closure
  condition and of the dependency of every request that the closure affects.  A report with a
  new outcome records evidence for the current version and never changes the closure status.
* Own-risk approval, an explicit project interpretation of 3-3-2: each pilot request binds its
  whole exchange, the judgment included, to one dependency key, whose versions stand for the
  current combination of closure, safety, applicable NOTAM, active runway configuration, and
  every other relevant dependency.  Every change event of that key, whether or not it raises the
  version, restarts the exchange.  A request made before it stands, and the pilot must be told
  the current condition again, persist again, be denied again with the applicable NOTAM, and
  insist again, and the controller must judge again, before an own-risk advisory is permitted.
  A disordered dependency withholds the permission until a change with a greater version and a
  new exchange after it.  `OwnRisk` and `Improper` record advisories already issued, which a
  change leaves recorded: the restart withdraws the permission to advise again and, for a
  request that the pilot made, makes the information due.  The order does not address a change
  during the exchange, and the restart is the project's reading.
* Notification duties: each received condition report keeps its own duties of 3-3-1 until the
  steps that end them occur after its receipt.  No condition change, recovery, report, advisory,
  or pilot step ends them.

## Evidence rows

A row has a stable identity and a dependency on one operational condition, both bound by the
caller.  A report carries a revision, the condition version for which it was made, an outcome, an
inclusive lifetime, and its receipt time.  A report is accepted when its revision exceeds 0 and
every earlier revision of its row.  A later report with a smaller revision, or with the same
revision and the same contents, is stale and changes nothing.  The receipt time is not part of
the contents, so a retransmission keeps the original receipt.  A condition change carries its new
version.  A change whose version exceeds every earlier one takes effect, and after it a row of
that condition counts again only after an observed recovery for the new version and a later
report for that version.  Any other change leaves the condition disordered until a change with a
greater version.  The status of a row at a query time is

* inconsistent (5) when its condition is disordered, when a change of its condition that did not
  raise the version has not yet been settled by a report of the row with a fresh revision, made
  for the version current on its arrival after its observed recovery while the condition was not
  disordered, or when the accepted report has an empty lifetime, names a version that was
  not yet announced when it arrived, or meets a later report with its revision and other
  contents;
* pending (3) when there is no accepted report, or when the report no longer counts and the
  condition has recovered;
* unknown (4) when the report arrived after the query time, when it no longer counts and the
  condition has not recovered, or when it counts but the query time lies outside its lifetime or
  its outcome is indeterminate;
* met (1) or failed (2) when it counts, the query time lies in its lifetime, and its outcome is
  positive or negative.

Changes and recoveries carry no time, so a change applies at every query time, including times
before its arrival.  The model keeps one report per row, so a query about a time before the
latest receipt answers unknown.  Two queries about the same time therefore answer differently
when a report arrives between them, and each answer already given stays as it was.

## Caller obligations

* Identity: each event names the row, condition, notice, advisory, or request of its source.  A
  row's dependency, a notice's attributes, and a request's condition are fixed for its key.
* Dependencies of requests: the host gives each request a dependency key and emits a change of
  that key for every material change of closure, safety, applicable NOTAM, active runway
  configuration, or another relevant dependency, including reopening and reclosing.  It may emit
  one aggregate change for several dependency changes.  The change arrives with the material
  change, before the host reads any duty or permission of a request bound to that dependency key
  and before any later step of such a request.  The model cannot detect a late aggregate
  change.  A change of closure status is a change event and cannot be supplied as a report
  alone.
* Requests: a request lasts while its key receives events.  After every change of its dependency
  the model owes the pilot the current condition, also for a request that already received an
  own-risk advisory, so the host gives a completed request no further events and stops reading
  its duties.
* Order: the history lists events in the order of their arrival, and every relevant event is
  present.  A condition change precedes every report made for its version.  The caller delivers
  the changes of one condition in increasing order of version and removes repeated deliveries of
  one change.  A change out of that order leaves the condition disordered until a change with a
  greater version, whatever recoveries and reports follow, and its rows inconsistent until
  they are settled as the evidence-update decision states.  A recovery counts only for the version
  current at its arrival, so a recovery delivered before its change is lost.  The receipt times of
  one row's reports do not decrease along the history.  A notice records an unsuccessful attempt
  to reach management only when the relay of (a) has not succeeded.
* Times: times, deadlines, and lifetimes are supplied on one clock.  The model compares them and
  computes nothing from them, and it sets no operational time limit.
* Revisions and versions: each is fresh for its key.  A report with the greatest word as its
  revision cannot be superseded, and a change with the greatest word as its version cannot be
  followed by an effective change. -/

namespace Demos.ATC.Conditions

/-- Codes 1 to 5 in this order. -/
inductive Status where
  | met | failed | pending | unknown | inconsistent
  deriving DecidableEq, Repr

def Status.code : Status → UInt64
  | .met => 1
  | .failed => 2
  | .pending => 3
  | .unknown => 4
  | .inconsistent => 5

/-- What a report asserts about its fact during its lifetime. -/
inductive Outcome where
  | positive | negative | indeterminate
  deriving DecidableEq, Repr

structure Report where
  revision : UInt64
  version : UInt64
  outcome : Outcome
  start : UInt64
  stop : UInt64
  received : UInt64
  deriving DecidableEq, Repr

/-- What a report says, apart from its revision and receipt time. -/
def Report.content (r : Report) : UInt64 × Outcome × UInt64 × UInt64 :=
  (r.version, r.outcome, r.start, r.stop)

/-- An evidence row and the condition on which it depends. -/
structure Row (κ : Type) where
  key : κ
  condition : κ
  deriving DecidableEq, Repr

/-- The rows that an authorization requires: a position determination, which 3-1-7 requires before
movement-area authorization, taxi instructions, and takeoff clearance, and the other rows that
the caller lists, such as the runway's usability for a takeoff clearance.  The model requires the
position row for every authorization. -/
structure Authorization (κ : Type) where
  position : Row κ
  rows : List (Row κ)
  deriving DecidableEq, Repr

def Authorization.required {κ : Type} (a : Authorization κ) : List (Row κ) := a.position :: a.rows

inductive Decision where
  | eligible | refused | withheld
  deriving DecidableEq, Repr

/-- The steps of 3-3-1 for one received condition report. -/
inductive NoticeStep where
  | received | copied | confirmed | relayed | unreachable | notam
  deriving DecidableEq, Repr

/-- A received condition report and the attributes of its source. -/
structure Notice (κ : Type) where
  key : κ
  authoritative : Bool
  military : Bool
  deriving DecidableEq, Repr

inductive AdvisoryStep where
  | opened
  | issued (time : UInt64)
  deriving DecidableEq, Repr

/-- An advisory of 3-3-3 with the deadline that the caller supplies. -/
structure Advisory (κ : Type) where
  key : κ
  deadline : UInt64
  deriving DecidableEq, Repr

/-- The steps of 3-3-2 for one pilot request to use a closed or unsafe runway. -/
inductive PilotStep where
  | requested | informed | persisted | denied | insisted | judged | advised
  deriving DecidableEq, Repr

/-- A pilot request and the dependency key to which its whole exchange is bound. -/
structure Request (κ : Type) where
  key : κ
  condition : κ
  deriving DecidableEq, Repr

inductive Event (κ : Type) where
  | change (condition : κ) (version : UInt64)
  | recover (condition : κ) (version : UInt64)
  | report (row : Row κ) (r : Report)
  | query (row : Row κ) (time : UInt64)
  | notice (n : Notice κ) (step : NoticeStep)
  | advisory (a : Advisory κ) (step : AdvisoryStep)
  | pilot (request : Request κ) (step : PilotStep)
  deriving DecidableEq, Repr

variable {κ : Type} [DecidableEq κ]

/-! Conditions. -/

def changesOf (c : κ) : List (Event κ) → List UInt64 :=
  List.filterMap fun
    | .change d v => if d = c then some v else none
    | _ => none

/-- The greatest word of a list, 0 for the empty list. -/
def greatest (l : List UInt64) : UInt64 := l.foldl (fun m v => if m < v then v else m) 0

/-- The greatest version announced for the condition, 0 before any change. -/
def version (h : List (Event κ)) (c : κ) : UInt64 := greatest (changesOf c h)

/-- No effective change, or a recovery for the current version follows the change that set it. -/
def Recovered (h : List (Event κ)) (c : κ) : Prop :=
  version h c = 0 ∨ ∃ before after, h = before ++ .recover c (version h c) :: after ∧
    Event.change c (version h c) ∈ before

/-- A change whose version did not exceed the version before it, and no greater version since. -/
def Disordered (h : List (Event κ)) (c : κ) : Prop :=
  ∃ before w after, h = before ++ .change c w :: after ∧ w ≤ version before c ∧
    version h c = version before c

/-! Evidence rows. -/

def reportsOf (ρ : Row κ) : List (Event κ) → List Report :=
  List.filterMap fun
    | .report σ r => if σ = ρ then some r else none
    | _ => none

/-- Every report of the row before `r` has a smaller revision, and none after it a greater. -/
def Fresh (ρ : Row κ) (before : List (Event κ)) (r : Report) (after : List (Event κ)) : Prop :=
  0 < r.revision ∧ (∀ x ∈ reportsOf ρ before, x.revision < r.revision) ∧
    ∀ x ∈ reportsOf ρ after, x.revision ≤ r.revision

/-- `r` is the row's accepted report. -/
def Accepted (h : List (Event κ)) (ρ : Row κ) (before : List (Event κ)) (r : Report)
    (after : List (Event κ)) : Prop :=
  h = before ++ .report ρ r :: after ∧ Fresh ρ before r after

/-- An empty lifetime, a version not yet announced on arrival, or a later report with the same
revision and other contents. -/
def Conflicting (ρ : Row κ) (before : List (Event κ)) (r : Report) (after : List (Event κ)) :
    Prop :=
  r.stop < r.start ∨ version before ρ.condition < r.version ∨
    ∃ x ∈ reportsOf ρ after, x.revision = r.revision ∧ x.content ≠ r.content

/-- The report counts: it was made for the condition's version after its recovery, and no change
followed. -/
def Counts (h : List (Event κ)) (ρ : Row κ) (before : List (Event κ)) (r : Report) : Prop :=
  r.version = version before ρ.condition ∧ Recovered before ρ.condition ∧
    version h ρ.condition = r.version

/-- A report of the row that settles a disorder of its condition: fresh on arrival, made for the
condition's version after its observed recovery, while the condition is not disordered. -/
def Settles (before : List (Event κ)) (ρ : Row κ) (r : Report) : Prop :=
  0 < r.revision ∧ (∀ x ∈ reportsOf ρ before, x.revision < r.revision) ∧
    r.version = version before ρ.condition ∧ Recovered before ρ.condition ∧
    ¬ Disordered before ρ.condition

/-- A change of the row's condition that did not raise its version, with no settling report of
the row after it: the finding stays inconsistent until a greater version, its observed recovery,
and fresh evidence for it. -/
def Unsettled (h : List (Event κ)) (ρ : Row κ) : Prop :=
  ∃ b w a, h = b ++ .change ρ.condition w :: a ∧ w ≤ version b ρ.condition ∧
    ¬ ∃ b' r a', a = b' ++ .report ρ r :: a' ∧ Settles (b ++ .change ρ.condition w :: b') ρ r

def Met (h : List (Event κ)) (ρ : Row κ) (t : UInt64) : Prop :=
  ¬ Disordered h ρ.condition ∧ ¬ Unsettled h ρ ∧
  ∃ before r after, Accepted h ρ before r after ∧ (¬ Conflicting ρ before r after ∧
    r.received ≤ t ∧ Counts h ρ before r ∧ r.start ≤ t ∧ t ≤ r.stop ∧ r.outcome = .positive)

def Failed (h : List (Event κ)) (ρ : Row κ) (t : UInt64) : Prop :=
  ¬ Disordered h ρ.condition ∧ ¬ Unsettled h ρ ∧
  ∃ before r after, Accepted h ρ before r after ∧ (¬ Conflicting ρ before r after ∧
    r.received ≤ t ∧ Counts h ρ before r ∧ r.start ≤ t ∧ t ≤ r.stop ∧ r.outcome = .negative)

def Pending (h : List (Event κ)) (ρ : Row κ) (t : UInt64) : Prop :=
  ¬ Disordered h ρ.condition ∧ ¬ Unsettled h ρ ∧
  ((∀ before r after, ¬ Accepted h ρ before r after) ∨
    ∃ before r after, Accepted h ρ before r after ∧ (¬ Conflicting ρ before r after ∧
      r.received ≤ t ∧ ¬ Counts h ρ before r ∧ Recovered h ρ.condition))

def Unknown (h : List (Event κ)) (ρ : Row κ) (t : UInt64) : Prop :=
  ¬ Disordered h ρ.condition ∧ ¬ Unsettled h ρ ∧
  ∃ before r after, Accepted h ρ before r after ∧ (¬ Conflicting ρ before r after ∧
    (t < r.received ∨ (r.received ≤ t ∧
      ((¬ Counts h ρ before r ∧ ¬ Recovered h ρ.condition) ∨
        (Counts h ρ before r ∧ (t < r.start ∨ r.stop < t ∨ r.outcome = .indeterminate))))))

def Inconsistent (h : List (Event κ)) (ρ : Row κ) : Prop :=
  Disordered h ρ.condition ∨ Unsettled h ρ ∨
    ∃ before r after, Accepted h ρ before r after ∧ Conflicting ρ before r after

/-- The specification's status of a row at a query time. -/
def Holds (h : List (Event κ)) (ρ : Row κ) (t : UInt64) : Status → Prop
  | .met => Met h ρ t
  | .failed => Failed h ρ t
  | .pending => Pending h ρ t
  | .unknown => Unknown h ρ t
  | .inconsistent => Inconsistent h ρ

/-- An authorization is refused when a required row has failed, eligible when every required row
is met, and withheld otherwise. -/
def Decides (h : List (Event κ)) (a : Authorization κ) (t : UInt64) : Decision → Prop
  | .refused => ∃ ρ ∈ a.required, Failed h ρ t
  | .eligible => ∀ ρ ∈ a.required, Met h ρ t
  | .withheld => (∀ ρ ∈ a.required, ¬ Failed h ρ t) ∧ ∃ ρ ∈ a.required, ¬ Met h ρ t

/-- The number of queries in a history, which indexes the next answer. -/
def queries (h : List (Event κ)) : Nat :=
  (h.filter fun | .query _ _ => true | _ => false).length

/-! Notices of 3-3-1.  Each step counts only after the report's receipt. -/

def noticeSteps (n : Notice κ) : List (Event κ) → List NoticeStep :=
  List.filterMap fun
    | .notice m s => if m = n then some s else none
    | _ => none

def Received (h : List (Event κ)) (n : Notice κ) : Prop := .received ∈ noticeSteps n h

/-- (b) The verbatim copy with the source's name is outstanding. -/
def CopyDue (h : List (Event κ)) (n : Notice κ) : Prop :=
  Received h n ∧ ¬ List.Sublist [.received, .copied] (noticeSteps n h)

/-- (c) Confirmation of a nonauthoritative source, unless the military office is responsible. -/
def ConfirmDue (h : List (Event κ)) (n : Notice κ) : Prop :=
  Received h n ∧ n.authoritative = false ∧ n.military = false ∧
    ¬ List.Sublist [.received, .confirmed] (noticeSteps n h)

/-- (a) and the later notification of (d): management has not been told. -/
def RelayDue (h : List (Event κ)) (n : Notice κ) : Prop :=
  Received h n ∧ ¬ List.Sublist [.received, .relayed] (noticeSteps n h)

/-- (d) Management could not be reached after the receipt, and no NOTAM followed. -/
def NotamDue (h : List (Event κ)) (n : Notice κ) : Prop :=
  List.Sublist [.received, .unreachable] (noticeSteps n h) ∧
    ¬ List.Sublist [.received, .unreachable, .notam] (noticeSteps n h)

/-! Advisories of 3-3-3.  An issue counts after the opening and from its own time on. -/

def advisorySteps (a : Advisory κ) : List (Event κ) → List AdvisoryStep :=
  List.filterMap fun
    | .advisory b s => if b = a then some s else none
    | _ => none

/-- The advisory was issued at time `x`, after it opened. -/
def IssuedAt (h : List (Event κ)) (a : Advisory κ) (x : UInt64) : Prop :=
  List.Sublist [.opened, .issued x] (advisorySteps a h)

inductive AdvisoryStatus where
  | closed | due | overdue | timely | late
  deriving DecidableEq, Repr

def AdvisoryHolds (h : List (Event κ)) (a : Advisory κ) (t : UInt64) : AdvisoryStatus → Prop
  | .closed => .opened ∉ advisorySteps a h
  | .due => .opened ∈ advisorySteps a h ∧ (∀ x, IssuedAt h a x → t < x) ∧ t ≤ a.deadline
  | .overdue => .opened ∈ advisorySteps a h ∧ (∀ x, IssuedAt h a x → t < x) ∧ a.deadline < t
  | .timely => .opened ∈ advisorySteps a h ∧ ∃ x, IssuedAt h a x ∧ x ≤ t ∧ x ≤ a.deadline
  | .late => .opened ∈ advisorySteps a h ∧ (∃ x, IssuedAt h a x ∧ x ≤ t) ∧
      ∀ x, IssuedAt h a x → x ≤ t → a.deadline < x

/-! Pilot requests of 3-3-2. -/

/-- The project's order of the steps of 3-3-2: request, notice of the condition, persistence,
denial quoting the NOTAM, further insistence, the judgment that other traffic is not adversely
affected, and the own-risk advisory. -/
def chain : List PilotStep :=
  [.requested, .informed, .persisted, .denied, .insisted, .judged, .advised]

def pilotSteps (p : Request κ) : List (Event κ) → List PilotStep :=
  List.filterMap fun
    | .pilot q s => if q = p then some s else none
    | _ => none

/-- The first `k` steps of the order occur in order among the request's steps. -/
def Reached (k : Nat) (steps : List PilotStep) : Prop := List.Sublist (chain.take k) steps

/-- A change of the condition. -/
def ChangeOf (c : κ) : Event κ → Prop
  | .change d _ => d = c
  | _ => False

/-- The steps of the request's current exchange satisfy `P`.  After the latest change of the
request's dependency, the exchange holds the steps that followed it, after the pilot's request
when that came before the change.  Without a change it holds all of the request's steps. -/
def Current (h : List (Event κ)) (p : Request κ) (P : List PilotStep → Prop) : Prop :=
  (∃ b w a, h = b ++ .change p.condition w :: a ∧ (∀ e ∈ a, ¬ ChangeOf p.condition e) ∧
    P ((if PilotStep.requested ∈ pilotSteps p b then [.requested] else []) ++ pilotSteps p a)) ∨
  ((∀ e ∈ h, ¬ ChangeOf p.condition e) ∧ P (pilotSteps p h))

/-- The pilot has requested and has not been told of the current condition. -/
def InformDue (h : List (Event κ)) (p : Request κ) : Prop :=
  Current h p fun s => Reached 1 s ∧ ¬ Reached 2 s

/-- The pilot has persisted and the controller has not denied clearance quoting the NOTAM in the
current exchange. -/
def DenyDue (h : List (Event κ)) (p : Request κ) : Prop :=
  Current h p fun s => Reached 3 s ∧ ¬ Reached 4 s

/-- An own-risk advisory is permitted: in the current exchange the controller judged after
further insistence, and the dependency is not disordered. -/
def MayAdvise (h : List (Event κ)) (p : Request κ) : Prop :=
  ¬ Disordered h p.condition ∧ Current h p (Reached 6)

/-- An advisory was issued while it was not permitted. -/
def Improper (h : List (Event κ)) (p : Request κ) : Prop :=
  ∃ before after, h = before ++ .pilot p .advised :: after ∧ ¬ MayAdvise before p

/-- An own-risk advisory was issued while it was permitted. -/
def OwnRisk (h : List (Event κ)) (p : Request κ) : Prop :=
  ∃ before after, h = before ++ .pilot p .advised :: after ∧ MayAdvise before p

/-! Decision procedures for the tests. -/

/-- Every report of the row with the events before and after it. -/
def reportSplits (h : List (Event κ)) (ρ : Row κ) :
    List (List (Event κ) × Report × List (Event κ)) :=
  (Issued.splits h).filterMap fun s =>
    match s.2.1 with
    | .report σ r => if σ = ρ then some (s.1, r, s.2.2) else none
    | _ => none

theorem mem_reportSplits {h : List (Event κ)} {ρ : Row κ} {b a : List (Event κ)} {r : Report} :
    (b, r, a) ∈ reportSplits h ρ ↔ h = b ++ .report ρ r :: a := by
  simp only [reportSplits, List.mem_filterMap]
  constructor
  · rintro ⟨⟨b', e, a'⟩, mem, eq⟩
    have split := Issued.mem_splits.mp mem
    cases e with
    | report σ x =>
      by_cases same : σ = ρ
      · subst same
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        exact split
      · simp [same] at eq
    | _ => cases eq
  · intro eq
    exact ⟨(b, .report ρ r, a), Issued.mem_splits.mpr eq, by simp⟩

theorem exists_accepted_iff {h : List (Event κ)} {ρ : Row κ}
    {P : List (Event κ) → Report → List (Event κ) → Prop} :
    (∃ before r after, Accepted h ρ before r after ∧ P before r after) ↔
      ∃ x ∈ reportSplits h ρ, Fresh ρ x.1 x.2.1 x.2.2 ∧ P x.1 x.2.1 x.2.2 := by
  constructor
  · rintro ⟨b, r, a, ⟨eq, fresh⟩, p⟩
    exact ⟨(b, r, a), mem_reportSplits.mpr eq, fresh, p⟩
  · rintro ⟨⟨b, r, a⟩, mem, fresh, p⟩
    exact ⟨b, r, a, ⟨mem_reportSplits.mp mem, fresh⟩, p⟩

theorem recovered_iff {h : List (Event κ)} {c : κ} :
    Recovered h c ↔ version h c = 0 ∨
      ∃ s ∈ Issued.splits h, s.2.1 = .recover c (version h c) ∧
        Event.change c (version h c) ∈ s.1 := by
  unfold Recovered
  apply or_congr_right
  constructor
  · rintro ⟨b, a, eq, mem⟩
    exact ⟨(b, .recover c (version h c), a), Issued.mem_splits.mpr eq, rfl, mem⟩
  · rintro ⟨⟨b, e, a⟩, mem, rfl, change⟩
    exact ⟨b, a, Issued.mem_splits.mp mem, change⟩

/-- Every change of the condition with the events before it. -/
def changeSplits (h : List (Event κ)) (c : κ) : List (List (Event κ) × UInt64) :=
  (Issued.splits h).filterMap fun s =>
    match s.2.1 with
    | .change d w => if d = c then some (s.1, w) else none
    | _ => none

/-- Every change of the condition with the events before and after it. -/
def changeSplits' (h : List (Event κ)) (c : κ) : List (List (Event κ) × UInt64 × List (Event κ)) :=
  (Issued.splits h).filterMap fun s =>
    match s.2.1 with
    | .change d w => if d = c then some (s.1, w, s.2.2) else none
    | _ => none

theorem mem_changeSplits' {h : List (Event κ)} {c : κ} {b a : List (Event κ)} {w : UInt64} :
    (b, w, a) ∈ changeSplits' h c ↔ h = b ++ .change c w :: a := by
  simp only [changeSplits', List.mem_filterMap]
  constructor
  · rintro ⟨⟨b', e, a'⟩, mem, eq⟩
    have split := Issued.mem_splits.mp mem
    cases e with
    | change d v =>
      by_cases same : d = c
      · subst same
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        exact split
      · simp [same] at eq
    | _ => cases eq
  · intro eq
    exact ⟨(b, .change c w, a), Issued.mem_splits.mpr eq, by simp⟩

theorem disordered_iff {h : List (Event κ)} {c : κ} :
    Disordered h c ↔ ∃ x ∈ changeSplits h c, x.2 ≤ version x.1 c ∧ version h c = version x.1 c := by
  unfold Disordered changeSplits
  constructor
  · rintro ⟨b, w, a, eq, le, same⟩
    exact ⟨(b, w), List.mem_filterMap.mpr ⟨(b, .change c w, a), Issued.mem_splits.mpr eq,
      by simp⟩, le, same⟩
  · rintro ⟨⟨b, w⟩, mem, le, same⟩
    obtain ⟨⟨b', e, a⟩, split, eq⟩ := List.mem_filterMap.mp mem
    cases e with
    | change d v =>
      by_cases dc : d = c
      · subst dc
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        exact ⟨b', v, a, Issued.mem_splits.mp split, le, same⟩
      · simp [dc] at eq
    | _ => cases eq

instance (h : List (Event κ)) (c : κ) : Decidable (Recovered h c) :=
  decidable_of_iff _ recovered_iff.symm

instance (h : List (Event κ)) (c : κ) : Decidable (Disordered h c) :=
  decidable_of_iff _ disordered_iff.symm

instance (ρ : Row κ) (b : List (Event κ)) (r : Report) (a : List (Event κ)) :
    Decidable (Fresh ρ b r a) := by
  unfold Fresh
  infer_instance

instance (ρ : Row κ) (b : List (Event κ)) (r : Report) (a : List (Event κ)) :
    Decidable (Conflicting ρ b r a) := by
  unfold Conflicting
  infer_instance

instance (h : List (Event κ)) (ρ : Row κ) (b : List (Event κ)) (r : Report) :
    Decidable (Counts h ρ b r) := by
  unfold Counts
  infer_instance

/-- Every report of the row after a split point, with the events before it. -/
theorem unsettled_iff {h : List (Event κ)} {ρ : Row κ} :
    Unsettled h ρ ↔ ∃ x ∈ changeSplits' h ρ.condition, x.2.1 ≤ version x.1 ρ.condition ∧
      ¬ ∃ y ∈ reportSplits x.2.2 ρ,
        Settles (x.1 ++ .change ρ.condition x.2.1 :: y.1) ρ y.2.1 := by
  unfold Unsettled
  constructor
  · rintro ⟨b, w, a, eq, le, none⟩
    refine ⟨(b, w, a), mem_changeSplits'.mpr eq, le, ?_⟩
    rintro ⟨⟨b', r, a'⟩, mem, st⟩
    exact none ⟨b', r, a', mem_reportSplits.mp mem, st⟩
  · rintro ⟨⟨b, w, a⟩, mem, le, none⟩
    refine ⟨b, w, a, mem_changeSplits'.mp mem, le, ?_⟩
    rintro ⟨b', r, a', eq, st⟩
    exact none ⟨(b', r, a'), mem_reportSplits.mpr eq, st⟩

instance (b : List (Event κ)) (ρ : Row κ) (r : Report) : Decidable (Settles b ρ r) := by
  unfold Settles
  infer_instance

instance (h : List (Event κ)) (ρ : Row κ) : Decidable (Unsettled h ρ) :=
  decidable_of_iff _ unsettled_iff.symm

theorem met_iff {h : List (Event κ)} {ρ : Row κ} {t : UInt64} :
    Met h ρ t ↔ ¬ Disordered h ρ.condition ∧ ¬ Unsettled h ρ ∧
      ∃ x ∈ reportSplits h ρ, Fresh ρ x.1 x.2.1 x.2.2 ∧
      (¬ Conflicting ρ x.1 x.2.1 x.2.2 ∧ x.2.1.received ≤ t ∧ Counts h ρ x.1 x.2.1 ∧
        x.2.1.start ≤ t ∧ t ≤ x.2.1.stop ∧ x.2.1.outcome = .positive) := by
  unfold Met
  rw [exists_accepted_iff]

theorem failed_iff {h : List (Event κ)} {ρ : Row κ} {t : UInt64} :
    Failed h ρ t ↔ ¬ Disordered h ρ.condition ∧ ¬ Unsettled h ρ ∧
      ∃ x ∈ reportSplits h ρ, Fresh ρ x.1 x.2.1 x.2.2 ∧
      (¬ Conflicting ρ x.1 x.2.1 x.2.2 ∧ x.2.1.received ≤ t ∧ Counts h ρ x.1 x.2.1 ∧
        x.2.1.start ≤ t ∧ t ≤ x.2.1.stop ∧ x.2.1.outcome = .negative) := by
  unfold Failed
  rw [exists_accepted_iff]

theorem pending_iff {h : List (Event κ)} {ρ : Row κ} {t : UInt64} :
    Pending h ρ t ↔ ¬ Disordered h ρ.condition ∧ ¬ Unsettled h ρ ∧
      ((¬ ∃ x ∈ reportSplits h ρ, Fresh ρ x.1 x.2.1 x.2.2) ∨
        ∃ x ∈ reportSplits h ρ, Fresh ρ x.1 x.2.1 x.2.2 ∧ (¬ Conflicting ρ x.1 x.2.1 x.2.2 ∧
          x.2.1.received ≤ t ∧ ¬ Counts h ρ x.1 x.2.1 ∧ Recovered h ρ.condition)) := by
  have none : (∀ b r a, ¬ Accepted h ρ b r a) ↔
      ¬ ∃ x ∈ reportSplits h ρ, Fresh ρ x.1 x.2.1 x.2.2 := by
    constructor
    · rintro all ⟨⟨b, r, a⟩, mem, fresh⟩
      exact all b r a ⟨mem_reportSplits.mp mem, fresh⟩
    · rintro none b r a ⟨eq, fresh⟩
      exact none ⟨(b, r, a), mem_reportSplits.mpr eq, fresh⟩
  unfold Pending
  rw [none, exists_accepted_iff]

theorem unknown_iff {h : List (Event κ)} {ρ : Row κ} {t : UInt64} :
    Unknown h ρ t ↔ ¬ Disordered h ρ.condition ∧ ¬ Unsettled h ρ ∧
      ∃ x ∈ reportSplits h ρ, Fresh ρ x.1 x.2.1 x.2.2 ∧
      (¬ Conflicting ρ x.1 x.2.1 x.2.2 ∧ (t < x.2.1.received ∨ (x.2.1.received ≤ t ∧
        ((¬ Counts h ρ x.1 x.2.1 ∧ ¬ Recovered h ρ.condition) ∨
          (Counts h ρ x.1 x.2.1 ∧ (t < x.2.1.start ∨ x.2.1.stop < t ∨
            x.2.1.outcome = .indeterminate)))))) := by
  unfold Unknown
  rw [exists_accepted_iff]

theorem inconsistent_iff {h : List (Event κ)} {ρ : Row κ} :
    Inconsistent h ρ ↔ Disordered h ρ.condition ∨ Unsettled h ρ ∨ ∃ x ∈ reportSplits h ρ,
      Fresh ρ x.1 x.2.1 x.2.2 ∧ Conflicting ρ x.1 x.2.1 x.2.2 := by
  unfold Inconsistent
  rw [exists_accepted_iff]

instance (h : List (Event κ)) (ρ : Row κ) (t : UInt64) : (s : Status) → Decidable (Holds h ρ t s)
  | .met => decidable_of_iff _ met_iff.symm
  | .failed => decidable_of_iff _ failed_iff.symm
  | .pending => decidable_of_iff _ pending_iff.symm
  | .unknown => decidable_of_iff _ unknown_iff.symm
  | .inconsistent => decidable_of_iff _ inconsistent_iff.symm

instance (h : List (Event κ)) (ρ : Row κ) (t : UInt64) : Decidable (Met h ρ t) :=
  decidable_of_iff _ met_iff.symm

instance (h : List (Event κ)) (ρ : Row κ) (t : UInt64) : Decidable (Failed h ρ t) :=
  decidable_of_iff _ failed_iff.symm

instance (h : List (Event κ)) (a : Authorization κ) (t : UInt64) :
    (d : Decision) → Decidable (Decides h a t d)
  | .refused => inferInstanceAs (Decidable (∃ ρ ∈ a.required, Failed h ρ t))
  | .eligible => inferInstanceAs (Decidable (∀ ρ ∈ a.required, Met h ρ t))
  | .withheld => inferInstanceAs
      (Decidable ((∀ ρ ∈ a.required, ¬ Failed h ρ t) ∧ ∃ ρ ∈ a.required, ¬ Met h ρ t))

instance (h : List (Event κ)) (n : Notice κ) : Decidable (Received h n) := by
  unfold Received
  infer_instance

instance (h : List (Event κ)) (n : Notice κ) : Decidable (CopyDue h n) := by
  unfold CopyDue
  infer_instance

instance (h : List (Event κ)) (n : Notice κ) : Decidable (ConfirmDue h n) := by
  unfold ConfirmDue
  infer_instance

instance (h : List (Event κ)) (n : Notice κ) : Decidable (RelayDue h n) := by
  unfold RelayDue
  infer_instance

instance (h : List (Event κ)) (n : Notice κ) : Decidable (NotamDue h n) := by
  unfold NotamDue
  infer_instance

instance (k : Nat) (steps : List PilotStep) : Decidable (Reached k steps) := by
  unfold Reached
  infer_instance


instance (c : κ) (e : Event κ) : Decidable (ChangeOf c e) := by
  cases e <;> unfold ChangeOf <;> infer_instance

/-- The latest change of the condition, with the events before and after it. -/
theorem current_iff {h : List (Event κ)} {p : Request κ} {P : List PilotStep → Prop} :
    Current h p P ↔
      (∃ s ∈ Issued.splits h, ChangeOf p.condition s.2.1 ∧
        (∀ e ∈ s.2.2, ¬ ChangeOf p.condition e) ∧
        P ((if PilotStep.requested ∈ pilotSteps p s.1 then [.requested] else []) ++
          pilotSteps p s.2.2)) ∨
      ((∀ e ∈ h, ¬ ChangeOf p.condition e) ∧ P (pilotSteps p h)) := by
  unfold Current
  apply or_congr_left
  constructor
  · rintro ⟨b, w, a, eq, none, q⟩
    exact ⟨(b, .change p.condition w, a), Issued.mem_splits.mpr eq, rfl, none, q⟩
  · rintro ⟨⟨b, x, a⟩, mem, ch, none, q⟩
    cases x with
    | change d w =>
      cases ch
      exact ⟨b, w, a, Issued.mem_splits.mp mem, none, q⟩
    | _ => cases ch

instance (h : List (Event κ)) (p : Request κ) (P : List PilotStep → Prop) [DecidablePred P] :
    Decidable (Current h p P) :=
  decidable_of_iff _ current_iff.symm

instance (h : List (Event κ)) (p : Request κ) : Decidable (MayAdvise h p) := by
  unfold MayAdvise
  infer_instance

instance (h : List (Event κ)) (p : Request κ) : Decidable (InformDue h p) := by
  unfold InformDue
  infer_instance

instance (h : List (Event κ)) (p : Request κ) : Decidable (DenyDue h p) := by
  unfold DenyDue
  infer_instance

/-- Every advisory step of the request with the events before it. -/
def adviseSplits (h : List (Event κ)) (p : Request κ) : List (List (Event κ)) :=
  (Issued.splits h).filterMap fun s => if s.2.1 = .pilot p .advised then some s.1 else none

theorem mem_adviseSplits {h : List (Event κ)} {p : Request κ} {b : List (Event κ)} :
    b ∈ adviseSplits h p ↔ ∃ after, h = b ++ .pilot p .advised :: after := by
  unfold adviseSplits
  constructor
  · intro mem
    obtain ⟨⟨b', e, a⟩, split, eq⟩ := List.mem_filterMap.mp mem
    by_cases advised : e = .pilot p .advised
    · subst advised
      simp only [↓reduceIte, Option.some.injEq] at eq
      subst eq
      exact ⟨a, Issued.mem_splits.mp split⟩
    · simp [advised] at eq
  · rintro ⟨a, eq⟩
    exact List.mem_filterMap.mpr ⟨(b, .pilot p .advised, a), Issued.mem_splits.mpr eq, by simp⟩

instance (h : List (Event κ)) (p : Request κ) : Decidable (Improper h p) :=
  decidable_of_iff (∃ b ∈ adviseSplits h p, ¬ MayAdvise b p) <| by
    unfold Improper
    constructor
    · rintro ⟨b, mem, no⟩
      obtain ⟨a, eq⟩ := mem_adviseSplits.mp mem
      exact ⟨b, a, eq, no⟩
    · rintro ⟨b, a, eq, no⟩
      exact ⟨b, mem_adviseSplits.mpr ⟨a, eq⟩, no⟩

instance (h : List (Event κ)) (p : Request κ) : Decidable (OwnRisk h p) :=
  decidable_of_iff (∃ b ∈ adviseSplits h p, MayAdvise b p) <| by
    unfold OwnRisk
    constructor
    · rintro ⟨b, mem, yes⟩
      obtain ⟨a, eq⟩ := mem_adviseSplits.mp mem
      exact ⟨b, a, eq, yes⟩
    · rintro ⟨b, a, eq, yes⟩
      exact ⟨b, mem_adviseSplits.mpr ⟨a, eq⟩, yes⟩

/-- The times of the issued advisories. -/
def issuedTimes : List AdvisoryStep → List UInt64 :=
  List.filterMap fun
    | .issued x => some x
    | _ => none

theorem issued_mem {steps : List AdvisoryStep} {x : UInt64} :
    AdvisoryStep.issued x ∈ steps ↔ x ∈ issuedTimes steps := by
  simp only [issuedTimes, List.mem_filterMap]
  constructor
  · intro mem
    exact ⟨_, mem, rfl⟩
  · rintro ⟨y, mem, eq⟩
    cases y with
    | opened => cases eq
    | issued z =>
      cases eq
      exact mem

instance (h : List (Event κ)) (a : Advisory κ) (x : UInt64) : Decidable (IssuedAt h a x) := by
  unfold IssuedAt
  infer_instance

theorem issuedAt_mem {h : List (Event κ)} {a : Advisory κ} {x : UInt64} (at_ : IssuedAt h a x) :
    x ∈ issuedTimes (advisorySteps a h) :=
  issued_mem.mp (at_.subset (by simp))

/-- The advisory's statuses with quantifiers over the issue times in the history, which `decide`
evaluates over the list. -/
theorem advisoryHolds_iff {h : List (Event κ)} {a : Advisory κ} {t : UInt64}
    {s : AdvisoryStatus} :
    AdvisoryHolds h a t s ↔ match s with
      | .closed => .opened ∉ advisorySteps a h
      | .due => .opened ∈ advisorySteps a h ∧
          (∀ x ∈ issuedTimes (advisorySteps a h), IssuedAt h a x → t < x) ∧ t ≤ a.deadline
      | .overdue => .opened ∈ advisorySteps a h ∧
          (∀ x ∈ issuedTimes (advisorySteps a h), IssuedAt h a x → t < x) ∧ a.deadline < t
      | .timely => .opened ∈ advisorySteps a h ∧
          (issuedTimes (advisorySteps a h)).any
            (fun x => decide (IssuedAt h a x) && decide (x ≤ t ∧ x ≤ a.deadline)) = true
      | .late => .opened ∈ advisorySteps a h ∧
          (issuedTimes (advisorySteps a h)).any
            (fun x => decide (IssuedAt h a x) && decide (x ≤ t)) = true ∧
          ∀ x ∈ issuedTimes (advisorySteps a h), IssuedAt h a x → x ≤ t → a.deadline < x := by
  have every {P : UInt64 → Prop} : (∀ x, IssuedAt h a x → P x) ↔
      ∀ x ∈ issuedTimes (advisorySteps a h), IssuedAt h a x → P x :=
    ⟨fun all x _ at_ => all x at_, fun all x at_ => all x (issuedAt_mem at_) at_⟩
  have some {P : UInt64 → Prop} [DecidablePred P] : (∃ x, IssuedAt h a x ∧ P x) ↔
      (issuedTimes (advisorySteps a h)).any (fun x => decide (IssuedAt h a x) && decide (P x)) =
        true := by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨x, at_, p⟩ => ⟨x, issuedAt_mem at_, at_, p⟩, fun ⟨x, _, at_, p⟩ => ⟨x, at_, p⟩⟩
  cases s
  · rfl
  · simp only [AdvisoryHolds]
    rw [every]
  · simp only [AdvisoryHolds]
    rw [every]
  · simp only [AdvisoryHolds]
    rw [some]
  · simp only [AdvisoryHolds]
    rw [some, @every (fun x => x ≤ t → a.deadline < x)]

instance (h : List (Event κ)) (a : Advisory κ) (t : UInt64) :
    (s : AdvisoryStatus) → Decidable (AdvisoryHolds h a t s)
  | .closed => decidable_of_iff (.opened ∉ advisorySteps a h)
      (advisoryHolds_iff (h := h) (a := a) (t := t) (s := .closed)).symm
  | .due => decidable_of_iff (.opened ∈ advisorySteps a h ∧
      (∀ x ∈ issuedTimes (advisorySteps a h), IssuedAt h a x → t < x) ∧ t ≤ a.deadline)
      (advisoryHolds_iff (h := h) (a := a) (t := t) (s := .due)).symm
  | .overdue => decidable_of_iff (.opened ∈ advisorySteps a h ∧
      (∀ x ∈ issuedTimes (advisorySteps a h), IssuedAt h a x → t < x) ∧ a.deadline < t)
      (advisoryHolds_iff (h := h) (a := a) (t := t) (s := .overdue)).symm
  | .timely => decidable_of_iff (.opened ∈ advisorySteps a h ∧
      (issuedTimes (advisorySteps a h)).any
        (fun x => decide (IssuedAt h a x) && decide (x ≤ t ∧ x ≤ a.deadline)) = true)
      (advisoryHolds_iff (h := h) (a := a) (t := t) (s := .timely)).symm
  | .late => decidable_of_iff (.opened ∈ advisorySteps a h ∧
      (issuedTimes (advisorySteps a h)).any
        (fun x => decide (IssuedAt h a x) && decide (x ≤ t)) = true ∧
      ∀ x ∈ issuedTimes (advisorySteps a h), IssuedAt h a x → x ≤ t → a.deadline < x)
      (advisoryHolds_iff (h := h) (a := a) (t := t) (s := .late)).symm

end Demos.ATC.Conditions
