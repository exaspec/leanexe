module

public import LeanExe.Base

@[expose] public section

/-! Findings on the roles of a facility manager, a traffic management unit, and aircraft operators
in changes of airport conditions at a towered civil airport, from FAA Order JO 7210.3EE Change 3,
paragraphs 10-1-5, 10-1-6, 10-1-8 to 10-1-10, 10-1-12, and 10-1-13.  Each finding is evaluated at
the time of its action, or at the time of review for an action that has not occurred, for the actor,
place, period, and applicability that the caller identifies.  The findings grant no taxi, takeoff,
or landing authority, and they leave the separate checks of the other programs unchanged.

## Inputs and answers

Every input is complete.  A Boolean word is 0 for false and 1 for true, and an enumerated word
takes one of its listed tags.  A word outside its range is malformed, also in a position that
no finding of the call reads.  `verdict V P` is the code of a finding with proposition `P` for
words whose ranges `V` states: 0 when a word is malformed, 1 when `P` holds, and 2 when it does
not.  A finding of a recommendation, such as the suggested items of an opening and closing
checklist, uses the same codes, and a 2 there records a recommendation not followed, never a
failed requirement.

## Scope

The items of 10-1-12(c) apply under an operator's request for a plan, and each of their findings
holds when there is none.  The no-exemption finding of 10-1-12 applies with or without a plan.
The briefing and directive findings of 10-1-10 apply where a local plan exists, the findings of
10-1-13 where a precision obstacle free zone applies, and the reversion finding of 10-1-9 while a
waiver is in effect.  The items that an agreement of 10-1-8 should address if relevant are
recommendations, checked as `suggestion` items 9 to 11.  No finding reads the suggested wording of
10-1-5, the suggested alternatives of 10-1-12, or operators' holdover compliance, which air
traffic control does not track.  The compliance finding of 10-1-6 concerns the
standard operating procedures and the applicable letters of agreement themselves.

## Host assumptions

The caller decides the time, relevance, content, and every independent human assessment behind a
fact, and states each fact for the actor and the action of the call.  Where a finding names no
actor, the caller states the fact of the actor that the requirement assigns.  Airport management and
the military operations office are those of the change's airport for `authority`, and those of the
facility's airport for `opening`.  An aircraft observation is no evidence of civil authority to open
or close a runway.  The issuing authority of an opening or closing is decided by its own call,
separate from the selection of the active runway, which is no power to open or reopen a runway. -/

namespace Demos.ATC.FacilityPlan

/-- A Boolean word is true. -/
def Holds (w : UInt64) : Prop := w.toNat = 1

/-- A word is a Boolean word. -/
def Bit (w : UInt64) : Prop := w.toNat ≤ 1

/-- A word is a tag from `lo` to `hi`. -/
def Within (w : UInt64) (lo hi : Nat) : Prop := lo ≤ w.toNat ∧ w.toNat ≤ hi

instance (w : UInt64) : Decidable (Holds w) := by unfold Holds; infer_instance

instance (w : UInt64) : Decidable (Bit w) := by unfold Bit; infer_instance

instance (w : UInt64) (lo hi : Nat) : Decidable (Within w lo hi) := by
  unfold Within
  infer_instance

/-- The code of a finding `P` for words whose ranges `V` states. -/
def verdict (V P : Prop) [Decidable V] [Decidable P] : UInt64 :=
  if V then (if P then 1 else 2) else 0

theorem verdict_zero (V P : Prop) [Decidable V] [Decidable P] : verdict V P = 0 ↔ ¬ V := by
  unfold verdict
  by_cases v : V <;> by_cases p : P <;> simp [v, p]

theorem verdict_one (V P : Prop) [Decidable V] [Decidable P] : verdict V P = 1 ↔ V ∧ P := by
  unfold verdict
  by_cases v : V <;> by_cases p : P <;> simp [v, p]

theorem verdict_two (V P : Prop) [Decidable V] [Decidable P] : verdict V P = 2 ↔ V ∧ ¬ P := by
  unfold verdict
  by_cases v : V <;> by_cases p : P <;> simp [v, p]

/-! The findings.  Each takes the propositions of its facts, and an enumerated fact as a
natural number. -/

/-- 10-1-5: for a covered area of nonvisibility, the manager coordinated with airport management
before issuing the letter to airmen that describes it, or, for a letter not yet issued, by the
time of review. -/
abbrev NonvisibilityCoordination (covered coordinated : Prop) : Prop := covered → coordinated

/-- 10-1-5: for a covered area of nonvisibility, the manager issued to airmen the letter that
describes it. -/
abbrev NonvisibilityLetter (covered issued : Prop) : Prop := covered → issued

/-- 10-1-6: the tower supervisor or controller-in-charge (1) selected the active runway, or a
position (2) to which the supervisor or controller-in-charge delegated the selection by a
directive defining specific coordination requirements. -/
abbrev Selector (selector : Nat) (delegation : Prop) : Prop :=
  selector = 1 ∨ (selector = 2 ∧ delegation)

/-- 10-1-6: the selecting position coordinated with each affected facility before the change took
effect. -/
abbrev AffectedCoordination (affected coordinated : Prop) : Prop := affected → coordinated

/-- 10-1-6: where tailwind and crosswind considerations compete with delay, capacity, or noise,
the selection preferred them. -/
abbrev WindPreference (competing windFirst : Prop) : Prop := competing → windFirst

/-- 10-1-6: the facility's standard operating procedures and the applicable letters of agreement
for runway selection comply with the paragraph. -/
abbrev Compliance (compliant : Prop) : Prop := compliant

/-- 10-1-6: a known safety factor was considered. -/
abbrev Factor (known considered : Prop) : Prop := known → considered

/-- 10-1-8: the issuing authority of an opening or closing is the management of the airport
(tag 1) or its military operations office (tag 2).  Tag 0 names no actor, 3 air traffic
control, 4 an aircraft or pilot report, and 5 another party. -/
def Authorized (actor : Nat) : Prop := actor = 1 ∨ actor = 2

instance (actor : Nat) : Decidable (Authorized actor) := by unfold Authorized; infer_instance

/-- 10-1-8: the manager's letter of agreement is with an authorized party and defines authority,
responsibility, and procedures. -/
abbrev Agreement (party : Nat) (authority responsibility procedures : Prop) : Prop :=
  Authorized party ∧ authority ∧ responsibility ∧ procedures

/-- 10-1-8: a tailored opening and closing checklist was developed and provided, and a directive
names the position responsible for completing it. -/
abbrev Checklist (checklist named : Prop) : Prop := checklist ∧ named

/-- 10-1-8: approved runway status memory aids are implemented, and a directive states mandatory
procedures for their use. -/
abbrev MemoryAids (aids mandatory : Prop) : Prop := aids ∧ mandatory

/-- 10-1-8, a recommendation: a relevant suggested item is in its document, the opening and
closing checklist for items 1 to 8, the letter of agreement for items 9 to 11, and either one for
other locally suggested content (item 12), which is relevant when it is useful. -/
abbrev Suggested (relevant included : Prop) : Prop := relevant → included

/-- 10-1-9: a waiver of flight progress strips is the facility manager's, at an automated terminal
radar facility, with backup systems available, the procedures in a facility directive, no
misunderstanding, and alternative materials provided. -/
abbrev Waiver (waived manager automated backup directive clear alternatives : Prop) : Prop :=
  waived → manager ∧ automated ∧ backup ∧ directive ∧ clear ∧ alternatives

/-- 10-1-9: on a loss of backup while a waiver is in effect, the facility reverted to strips. -/
abbrev Reversion (inEffect lost reverted : Prop) : Prop := inEffect ∧ lost → reverted

/-- 10-1-10: where the national guidelines cover the airport, the facility participated in
developing the local plan. -/
abbrev Participation (covered participated : Prop) : Prop := covered → participated

/-- 10-1-10: with a local plan, every operational person was briefed before its effective date. -/
abbrev Briefing (planned briefed : Prop) : Prop := planned → briefed

/-- 10-1-10: with a local plan, a facility directive contains every included air traffic
procedure. -/
abbrev Contained (planned contained : Prop) : Prop := planned → contained

/-- 10-1-13: where a precision obstacle free zone applies, the facility coordinated with the
Airports Division and Flight Standards. -/
abbrev ZoneCoordination (applies airports standards : Prop) : Prop :=
  applies → airports ∧ standards

/-- 10-1-13: where the zone applies and vertical surfaces of aircraft or vehicles fall within it,
the ILS hold lines were relocated. -/
abbrev HoldLines (applies within relocated : Prop) : Prop := applies ∧ within → relocated

/-- 10-1-12(c)(1): under an operator's request, the facility manager participates in the plan. -/
abbrev ManagerParticipation (requested participates : Prop) : Prop := requested → participates

/-- 10-1-12(c)(1): under a request, the appropriate en route center manager participates or uses
the traffic management unit. -/
abbrev CenterParticipation (requested center : Prop) : Prop := requested → center

/-- 10-1-12(c)(1): under a request, the plan had its annual review and update. -/
abbrev Review (requested annual : Prop) : Prop := requested → annual

/-- 10-1-12(c)(1): under a request, the plan has clear triggers and assigned responsibility for
start and stop notifications. -/
abbrev PlanContent (requested triggers notices : Prop) : Prop := requested → triggers ∧ notices

/-- 10-1-12(c)(1): under a request, a plan in which air traffic control is the trigger was
submitted to the designated service area office for approval. -/
abbrev Approval (requested atcTrigger submitted : Prop) : Prop :=
  requested ∧ atcTrigger → submitted

/-- 10-1-12(c)(2,3): under a request, the plan has local strategies to minimize departure queue
delay. -/
abbrev Strategies (requested strategies : Prop) : Prop := requested → strategies

/-- 10-1-12(c)(7,8): under a request, the facility maintains coordination, communication, and
feedback with the plan's participants. -/
abbrev Feedback (requested feedback : Prop) : Prop := requested → feedback

/-- 10-1-12(c)(9): under a request, this season's training, the program or the annual refresher,
was delivered before this winter and covers the nature of operations, icing conditions, and
minimizing departure queue delay. -/
abbrev Training (requested delivered operations icing queue : Prop) : Prop :=
  requested → delivered ∧ operations ∧ icing ∧ queue

/-- 10-1-12(c)(4): under a request, the facility coordinated the time of an expected start, an
actual start, or an end with the traffic management unit of the appropriate en route center. -/
abbrev EventCoordination (requested coordinated : Prop) : Prop := requested → coordinated

/-- 10-1-12(c)(4): under a request, the en route center's traffic management unit forwarded the
time of the expected start, actual start, or end to the command center. -/
abbrev EventForwarding (requested forwarded : Prop) : Prop := requested → forwarded

/-- 10-1-12(c)(4,5): under a request, the facility balanced flows that need balancing by
adjusting rates. -/
abbrev Balance (requested imbalance adjusted : Prop) : Prop := requested ∧ imbalance → adjusted

/-- 10-1-12(c)(6): under a request, the operator complied with an expected departure clearance
time that applies. -/
abbrev DepartureTime (requested edct compliant : Prop) : Prop := requested ∧ edct → compliant

/-- 10-1-12(c)(6): under a request, traffic management released a treated aircraft unless a
ground stop applicable to it is in effect.  The implication requires a release and grants none:
during a stop it holds whether or not the aircraft was released. -/
abbrev Release (requested treated stopped released : Prop) : Prop :=
  requested ∧ treated ∧ ¬ stopped → released

/-- 10-1-12(c)(6): under a request, a facility that believes operators are not deicing
consistently with meeting assigned times notified the command center through the appropriate
unit. -/
abbrev Notification (requested believes notified : Prop) : Prop :=
  requested ∧ believes → notified

/-- 10-1-12(c)(7,8): under a request, the facility allocated departure capacity according to
available resources when deicing reduces departure rates. -/
abbrev Allocation (requested reduced allocated : Prop) : Prop := requested ∧ reduced → allocated

/-- 10-1-12, with or without a plan: no exemption from traffic initiatives was granted because of
deicing or of the plan alone. -/
abbrev NoExemption (automatic : Prop) : Prop := ¬ automatic

/-- 10-1-12, a recommendation: a covered airport developed a plan. -/
abbrev PlanAdvice (covered developed : Prop) : Prop := covered → developed

/-- 10-1-12(c)(3), advice: under a request, gate hold that is part of the plan was used at
implementation. -/
abbrev GateHold (requested inPlan held : Prop) : Prop := requested ∧ inPlan → held

/-- The airport, runway, change number, and action (1 open, 2 close) of a change. -/
structure Change where
  airport : Nat
  runway : Nat
  number : Nat
  action : Nat
  deriving DecidableEq, Repr

/-- A report names the target change exactly. -/
abbrev Matches (target claimed : Change) : Prop := claimed = target

/-- A report is ready for the change when it names the target change exactly and an authorized
actor. -/
def Ready (target claimed : Change) (actor : Nat) : Prop :=
  Matches target claimed ∧ Authorized actor

instance (target claimed : Change) (actor : Nat) : Decidable (Ready target claimed actor) := by
  unfold Ready
  infer_instance

end Demos.ATC.FacilityPlan
