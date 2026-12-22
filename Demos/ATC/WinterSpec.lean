module

public import Demos.ATC.ConditionsSpec

@[expose] public section

/-! The evidence of a winter runway change for one aircraft visit, stated over the histories of
`Demos.ATC.Conditions.Event` and the predicates of `Demos.ATC.ConditionsSpec` alone.

## Rules and scenario choices

The notice and the advisory are those of the conditions model: 3-3-1(a-d) of FAA Order JO
7110.65BB Change 3 gives `Demos.ATC.Conditions.Received` and the four duties
`Demos.ATC.Conditions.CopyDue`, `ConfirmDue`, `RelayDue`, and `NotamDue`, and 3-3-3 gives
`Demos.ATC.Conditions.AdvisoryHolds` with the last useful issue time that the caller supplies as
the deadline, inclusive.  The following are choices of the scenario, not rules of the order.

* One physical runway and one aircraft visit.  The runway plan is one condition of the conditions
  model, `Scenario.plan`, whose versions the host assigns to its material changes: positive
  words, each greater than every earlier version, with a change event for each.  A change whose
  version does not exceed an earlier one disorders the plan, which blocks every version until a
  change to a greater one.  A plan change makes the reports of every row bound to the plan
  condition stale until the observed recovery of the new version and a fresh report made for
  it.
* For each version `v`, one notice, `noticeOf v`, with key `v` from an authoritative source that
  is not military, and one advisory, `Scenario.advisory s v`, with key `v` and the deadline
  `s.deadline v` that the host fixes for the version.  A notice or an advisory with another key,
  or with key `v` and other attributes or another deadline, is another notice or advisory and
  counts for nothing here.
* The receipt of the operator's report for `v` records the notice's receipt and opens the
  advisory (`Action.receipt`).  A copy with the source, a relay, an unsuccessful attempt to reach
  management, and a NOTAM concern the notice of that version only, and an issue at time `x`
  concerns the advisory of that version only.  A step of the notice before its receipt, or an
  issue before the advisory's opening, earns no credit.  The notice and the advisory are separate
  records of the conditions model, so an issue counts after the receipt only because the host
  opens a version's advisory with the receipt of its report and in no other way.

## The evidence

`Evidence s h v a t` is the test of the current review: the supplied version `v` is positive and
is the plan's current version, the plan condition is not disordered and its recovery for `v` was
observed, the decision of the conditions model on the authorization `a` at time `t` is eligible,
so that its position row and every listed row are met, the report of `v` was received, none of
the four duties of its notice is outstanding, and the advisory of `v` is timely at `t`.  A query
about an earlier version reads that version's own notice and advisory, whose status keeps an
earlier missed deadline, and the evidence of an earlier version fails because it is not current.  A
closed or unsafe designation of the runway, the content of the advisory, ATIS, codes, lighting,
and the other checks outside the conditions model are separate.

The review answers as of the whole history.  The plan's version, disorder, and recovery and the
notice's receipt and steps count regardless of the query time, as the conditions model treats
changes and recoveries, while the query time dates the row reports, through their receipt times
and lifetimes, and the advisory's issue.  The host asks for the current review at or after the
time of its latest entry, and an earlier query time gives no retrospective review of an earlier
history.

## Host assumptions

The host binds to the plan condition every row that the runway plan affects, such as usability,
braking action, and contaminants, and lists them in the authorization with the position row.
The test cannot detect an authorization without such a row.  The scenario's plan key and
deadline map are the same for every entry and every review.  Times are readings of one clock.
The host identifies the version, the applicability, and the meaning of each entry faithfully: a
receipt, copy, relay, attempt, NOTAM, or issue that it records under version `v` concerns `v`,
and it records the steps of one notice and of one advisory in the order in which they occurred.
The history need not contain every report or every timely issue, and plan changes and reports
may arrive out of order: the specification answers for every history. -/

namespace Demos.ATC.Winter

open Conditions

/-- The host's fixed choices for one physical runway and one aircraft visit: the key of the
condition that carries the runway plan's versions, and the deadline of each version's
advisory. -/
structure Scenario where
  plan : UInt64
  deadline : UInt64 → UInt64

/-- The notice of version `v`: the operator's report under key `v`, from an authoritative source
that is not military. -/
def noticeOf (v : UInt64) : Notice UInt64 := ⟨v, true, false⟩

/-- The advisory of version `v`, with the deadline that the host fixes for it. -/
def Scenario.advisory (s : Scenario) (v : UInt64) : Advisory UInt64 := ⟨v, s.deadline v⟩

/-- The actions that concern one version's notice and advisory. -/
inductive Action where
  | receipt
  | copy
  | relay
  | unreachable
  | notam
  | issue (time : UInt64)
  deriving DecidableEq, Repr

/-- The events of an action for version `v`.  A receipt records the notice's receipt and opens
the advisory. -/
def Action.events (s : Scenario) (v : UInt64) : Action → List (Conditions.Event UInt64)
  | .receipt => [.notice (noticeOf v) .received, .advisory (s.advisory v) .opened]
  | .copy => [.notice (noticeOf v) .copied]
  | .relay => [.notice (noticeOf v) .relayed]
  | .unreachable => [.notice (noticeOf v) .unreachable]
  | .notam => [.notice (noticeOf v) .notam]
  | .issue x => [.advisory (s.advisory v) (.issued x)]

/-- The events of a list of actions for version `v`. -/
def actions (s : Scenario) (v : UInt64) (as : List Action) : List (Conditions.Event UInt64) :=
  as.flatMap (Action.events s v)

/-- The evidence of version `v` for the authorization `a` at time `t`. -/
def Evidence (s : Scenario) (h : List (Conditions.Event UInt64)) (v : UInt64)
    (a : Authorization UInt64) (t : UInt64) : Prop :=
  0 < v ∧ version h s.plan = v ∧ ¬ Disordered h s.plan ∧ Recovered h s.plan ∧
    Decides h a t .eligible ∧ Received h (noticeOf v) ∧ ¬ CopyDue h (noticeOf v) ∧
    ¬ ConfirmDue h (noticeOf v) ∧ ¬ RelayDue h (noticeOf v) ∧ ¬ NotamDue h (noticeOf v) ∧
    AdvisoryHolds h (s.advisory v) t .timely

instance (s : Scenario) (h : List (Conditions.Event UInt64)) (v : UInt64) (a : Authorization UInt64)
    (t : UInt64) : Decidable (Evidence s h v a t) := by
  unfold Evidence
  infer_instance

/-- An event that the evidence of version `v` does not read: a step of another notice or another
advisory, a query, or a pilot step. -/
def Foreign (s : Scenario) (v : UInt64) : Conditions.Event UInt64 → Prop
  | .notice n _ => n ≠ noticeOf v
  | .advisory b _ => b ≠ s.advisory v
  | .query _ _ => True
  | .pilot _ _ => True
  | _ => False

/-- An event that the record of version `v` does not read: any event but a step of its notice or
of its advisory. -/
def Unrelated (s : Scenario) (v : UInt64) : Conditions.Event UInt64 → Prop
  | .notice n _ => n ≠ noticeOf v
  | .advisory b _ => b ≠ s.advisory v
  | _ => True

end Demos.ATC.Winter
