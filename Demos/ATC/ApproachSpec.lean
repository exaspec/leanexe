module

public import Demos.ATC.DepartSpec

@[expose] public section

/-! The lifecycle of one arrival over a chronological list of records: landing clearance, go-around,
touchdown, and exit.  A visit is one approach of one aircraft to one physical runway under one
local controller, with a fresh key.  A runway change and a new approach after a go-around each
use a new visit, and the old visit keeps its key and its unmet duties.  A record is either a
proposal, which asks the checker about an act and changes nothing, or an observation of an act
that occurred, which counts whatever the checker answered.

The acts fall into five groups: transmissions of the local controller, coordination by the
controllers, the host's determination of exit requirements, replies and reports of the pilot, and
observations of the aircraft or of the frequency.  Release is no act: it is a predicate of the
history.

The selected criteria of FAA Order JO 7110.65BB Change 3 are these.

* 2-4-3: the pilot acknowledges every clearance and instruction, a read back is correct, the
  read back of a hold short is ensured, and a read back carries the aircraft's identification.
  `AckDue` holds from a landing clearance, a continue instruction, a go-around instruction, a
  runway change, a turn-off instruction, taxi directions, a readback request, or a transfer to
  ground control until an acknowledgment with the identification or a correct read back with
  it.  A reply acknowledges every clearance and instruction since the previous reply: the
  records carry no link from a reply to the transmission it answers.  An incorrect read back
  makes a correct read back due, as a hold short does, so an acknowledgment after it fails the
  test `readback` and makes the request due.  The project also requires the identification in
  an acknowledgment, following the AIM's guidance that 2-4-3 quotes.  Evidence of every reply
  that fails a test remains.
* 3-10-5(a): the runway number precedes "cleared to land" in a landing clearance, and the
  number is the visit's runway.  The project applies the same order to a continue instruction,
  following the phraseology of 3-10-5(i).  A clearance that names another runway confers no
  authority for the visit's runway and ends a clearance in force.  A continue instruction that
  names another runway fails the test `runway` and opens the re-evaluation as any continue
  instruction does.
* 3-10-5(c): a clearance that changes the landing runway starts with the change notice and the
  new number, then restates the runway with the clearance.  The record's `needs.change` states
  that the clearance changes the runway, and `says.change` that it has this form.
* 3-10-5(d): when the controller becomes aware that the aircraft is aligned with the wrong
  surface, the controller informs the pilot and issues control instructions, or, if time
  permits, verifies the alignment and issues instructions as necessary.  `AlignmentDue` holds
  from an observation of misalignment until both the information to the pilot and a control
  instruction or a verified correct alignment have followed, in either order.  A go-around
  instruction and a runway change are control instructions, and they meet this duty by their
  content.  A verification query alone, a pilot's acknowledgment, or the pilot's report of
  going around ends nothing.
* 3-10-5(h) and (i): when the runway is shortened, temporarily by construction or permanently
  before the Chart Supplement shows it, a landing clearance and a continue instruction that
  withholds it state "shortened" immediately after the runway number.
* 3-10-6: a landing clearance needs prescribed separation that exists, or the result of the
  separate anticipation check that it will exist when the aircraft crosses the threshold.  The
  LUAW, wake, and geometry checks are separate conditions, and the LUAW check includes the
  restriction of 3-10-6(b) on anticipating separation during LUAW operations.  Traffic
  information goes with the clearance when the host's traffic check requires it.  The
  separation observed when the aircraft crosses the threshold is a separate fact, tested at the
  threshold passage, and a prediction at the clearance establishes none.
* 3-10-7: an aircraft that should be in sight and is not gets "not in sight" and the runway
  restated with the clearance.
* 3-10-8: a withheld clearance is not withheld indefinitely.  `Reevaluate` holds from a
  continue instruction transmitted while the approach is not over until a landing clearance
  that names the visit's runway and is transmitted while the approach is not over, which is a
  clearance that confers authority.  A go-around, a report of going around, a runway change, a
  landing, an exit, a departure from the runway environment, or a clearance after the approach
  is over does not discharge it.  No timeout is modeled.
* 3-10-9: after landing, the turn-off instruction, a hold short when traffic requires it, the
  local controller's taxi directions when compliance with instructions is required before the
  change to ground control (b)(1) or when the aircraft must enter an active runway to taxi clear
  of the landing runway (b)(2), protection of an intersection that the aircraft must enter, by
  both the ground and the local controller, and a request for a hold-short readback that was
  not received.  The host determines the requirements and records them with a `require`
  record.  A hold short in a turn-off instruction or in taxi directions makes its readback due.
  Taxi directions meet (b)(1), and only taxi directions that include the entry onto the active
  runway, `says.enter`, meet (b)(2).  An incorrect read back makes the request due.  A reply
  that is not a correct readback with the identification, or the controller's observation that
  the expected reply is missing, makes the request due while the readback is
  due.  The observed transfer to ground control is the deadline of the taxi directions of
  (b)(1).  The turn-off, the hold short, the taxi directions of (b)(2), and the protection are
  due before the aircraft reaches the turn-off, the hold point, the active runway, or the
  intersection.  The module observes none of these, and the project reads the observed exit as
  their deadline.  The note of 3-10-9(a) on the timing of exit instructions is guidance and is
  not checked.

The project adds these rules.

* A landing clearance that names the visit's runway is in force from its transmission until a
  continue instruction, a go-around instruction, the pilot's report of going around, a runway
  change, a landing clearance that names another runway, an exit, a departure from the runway
  environment, or a landing on another surface.  A clearance transmitted after the approach is
  over confers no authority, while a continue instruction or a runway change transmitted then
  still ends a clearance in force.  A refused clearance that was transmitted on a fresh approach
  and names the visit's runway is in force.
* A go-around instruction and the pilot's report of going around each end the approach.  A
  touchdown after either is a landing despite a go-around.
* The runway is occupied from the threshold passage, the touchdown, an observed deceleration, or
  an observed blocked exit until an observed exit that passed the host's whole-aircraft test, or
  an observation that the aircraft has left the runway environment in flight.  An observation
  counts whatever its tests found.  A go-around instruction, a report of intent, a readback, or
  an acknowledgment ends nothing.
* A touchdown without a landing clearance in force, or a landing on another surface, is an
  incursion that persists until positive evidence: an exit, which after a landing on another
  surface means clear of that surface, or a departure from the runway environment.
* The threshold passage and the touchdown are tested separately.  At the threshold passage of
  an arrival that has not gone around, the project records whether a landing clearance was in
  force, as a project finding: the FAA sets no deadline for the clearance.  An aircraft that
  overflies the threshold after a go-around instruction or report needs no landing clearance.
  The separation observed at the threshold is tested at every passage, an overflight's
  included, so that a passage without separation stays recorded when the aircraft lands
  despite the go-around.  At the touchdown the clearance is required, as 14 CFR 91.129(i)
  requires it of the pilot, and an observed threshold passage must precede the touchdown.
* Evidence is the set of tests that an observed record of the visit failed, each judged on the
  records before it.  It never shrinks: no later record repairs a failure, and a later record
  cannot change the finding of an earlier one.  A proposal leaves no evidence.  The evidence
  holds each failed test once, and the reply to each record lists that record's failures.
* A go-around, a report of going around, a runway change, a touchdown, a landing on another
  surface, an exit, or a departure from the runway environment ends the approach: a later
  landing clearance, continue instruction, or runway change for the visit fails the test
  `fresh`.
* A turn-off instruction or taxi directions given while a hold short is due must contain it, so
  the test `hold` fails without it even when a later instruction carries it.
* A duty stays due until an act that meets it is observed.  A runway change, a go-around, a
  report of going around, a landing, an exit, or a departure discharges no duty except as the
  meeting act that the duty names, so a visit whose duties no later act meets stays unreleased.
  Occupancy, duties, and evidence are separate results.
* `Released` holds after positive evidence of an exit or a departure, with no occupancy, no
  incursion, no clearance in force, and no outstanding duty, the pilot's pending readback and
  acknowledgment included.  Evidence does not affect it.  It grants nothing to another movement:
  the shared exclusion of the physical runway and any release to another movement belong to a
  separate checker.

The caller establishes the following facts.

* Order, completeness, and integrity: the list holds every transmission, reply, report, and
  observation of the visit once, in the order of the events, with its true act.  A transmission
  with two acts, such as "go around, you appear to be aligned with the wrong runway", is
  recorded as one record for each act, and each record carries the reviewed content of the
  whole transmission.  A reply that answers transmissions of two visits, such as a runway
  change and the new clearance, is recorded on each.  The controller's instructions to an
  aircraft that is going around are go-around instructions.  Each exit requirement is recorded
  when the host determines it, before the instruction that meets it.  After a runway change,
  the host records `left` for the old visit once it observes that the aircraft no longer
  approaches the old runway.  After a go-around, the next approach is a new visit with a new
  key, and a runway change of that approach is recorded on that visit, while the clearance for
  the new runway is recorded on the visit of the new runway.  A `left` after a touchdown records
  a departure in flight, which tests no exit duty and discharges none.
* Replies: the host keeps the reply to every record, which lists that record's failures, since
  the evidence holds each failed test once.
* Content: a `taxi` record holds directions that meet the (b)(1) requirement when one is
  recorded, and `says.enter` states that they include the entry onto the active runway.  A
  read back is `correct` when every item read back is correct and it includes every hold short
  whose read back is due and every item that a read back since the last correct one got
  wrong.
* Identity: each record names the visit it describes.  A new approach or a runway change gets a
  new key, and every later record of the old approach keeps the old key.
* Judgments: `needs` holds the requirements, `says` the reviewed content of a transmission or a
  reply, and `checks` the exact results of the separate separation, anticipation, LUAW, wake,
  and geometry checks and of the observed separation at the threshold, each for the time of the
  record.  The LUAW and surveillance checks are the current ones, including N JO 7110.807 when
  it applies.  An exit record passed the host's whole-aircraft test.  An aligned record is a
  correct alignment that the controller verified by observation or by the pilot's
  confirmation.  A no-reply record is the controller's observation that a reply the controller
  expected did not come, without an elapsed time. -/

namespace Demos.ATC.Approach

open Demos.ATC.Depart (Since)

/-- One approach: the physical runway, the aircraft, the local controller, and a fresh key. -/
structure Visit where
  runway : Runway
  aircraft : Aircraft
  controller : Position
  key : Id .operation
  deriving DecidableEq, Repr

inductive Act where
  /-- Landing clearance (3-10-5(a)). -/
  | clear
  /-- Continue: the landing clearance is withheld (3-10-5(i), 3-10-8). -/
  | withhold
  /-- Go-around instruction. -/
  | goAround
  /-- The pilot is told that the aircraft appears aligned with the wrong surface (3-10-5(d)). -/
  | inform
  /-- A query to verify the alignment (3-10-5(d)(2)). -/
  | verify
  /-- Turn-off instruction, with a hold short when stated (3-10-9(a)). -/
  | turnOff
  /-- Taxi directions of the local controller (3-10-9(b)). -/
  | taxi
  /-- Request for a read back: of a hold short (3-10-9(d)), or a correct one (2-4-3). -/
  | request
  /-- The landing runway changes, and the new runway is a new visit (3-10-5(c)). -/
  | change
  /-- The host's determination of the exit requirements (3-10-9). -/
  | require
  /-- The ground controller protects the exit intersection (3-10-9(c)). -/
  | protectGround
  /-- The local controller protects the exit intersection (3-10-9(c)). -/
  | protectLocal
  /-- The pilot's reply that reads back the transmission (2-4-3). -/
  | readback
  /-- The pilot's reply without a read back, such as "roger" (2-4-3). -/
  | acknowledge
  /-- The pilot's report of intent to go around. -/
  | intent
  /-- The aircraft is observed aligned with the wrong surface. -/
  | misaligned
  /-- A correct alignment is verified. -/
  | aligned
  /-- The aircraft crosses the landing threshold. -/
  | threshold
  /-- Touchdown on the visit's runway. -/
  | touchdown
  /-- Landing on a surface other than the visit's runway. -/
  | wrongSurface
  /-- Deceleration on the runway. -/
  | decelerate
  /-- The aircraft's exit is blocked. -/
  | blocked
  /-- The aircraft is clear of the runway by the host's whole-aircraft test. -/
  | exit
  /-- The aircraft has left the runway environment in flight, or, after a runway change, no
  longer approaches the old runway. -/
  | left
  /-- The local controller transfers the aircraft to ground control (3-10-9(b)(1)). -/
  | transfer
  /-- The controller observes that an expected reply of the pilot is missing (3-10-9(d)). -/
  | noReply
  deriving DecidableEq, Repr, Inhabited

inductive Mode where
  /-- A question to the checker.  It changes no state. -/
  | propose
  /-- A transmission, reply, report, or observation that occurred, whatever the checker
  answered. -/
  | observe
  deriving DecidableEq, Repr, Inhabited

/-- Requirements that the host supplies for the time of a record. -/
structure Needs where
  /-- "Shortened" after the runway number (3-10-5(h), (i)). -/
  shortened : Bool
  /-- The clearance changes the landing runway (3-10-5(c)). -/
  change : Bool
  /-- The aircraft should be in sight and is not (3-10-7). -/
  unseen : Bool
  /-- Traffic information is required (3-10-6(a), the host's traffic check). -/
  traffic : Bool
  /-- A turn-off instruction is required (3-10-9(a)). -/
  turn : Bool
  /-- A hold short is required for traffic (3-10-9(a)). -/
  hold : Bool
  /-- Compliance with instructions is required before the change to ground control, so taxi
  directions of the local controller are required before the transfer (3-10-9(b)(1)). -/
  taxi : Bool
  /-- The aircraft must enter an active runway to taxi clear of the landing runway, so taxi
  directions of the local controller are required before it moves off the runway
  (3-10-9(b)(2)). -/
  enter : Bool
  /-- An intersection on the exit must be protected (3-10-9(c)). -/
  intersection : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The reviewed content of a transmission or a reply. -/
structure Says where
  /-- The runway number precedes "cleared to land" or "continue". -/
  runwayFirst : Bool
  /-- The runway named is the visit's runway. -/
  runway : Bool
  /-- "Shortened" immediately after the runway number. -/
  shortened : Bool
  /-- The change notice and the new number, then the runway restated with the clearance. -/
  change : Bool
  /-- "Not in sight" with the runway restated. -/
  unseen : Bool
  /-- The required traffic information. -/
  traffic : Bool
  /-- A hold short of a runway or taxiway, in a turn-off instruction or taxi directions. -/
  hold : Bool
  /-- The pilot's reply carries the aircraft's identification. -/
  ident : Bool
  /-- Every item read back is correct, and the read back includes every hold short whose read
  back is due and every item that an earlier read back got wrong. -/
  correct : Bool
  /-- Taxi directions include the entry onto the active runway (3-10-9(b)(2)). -/
  enter : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Exact results of separate checks for the time of the record. -/
structure Checks where
  /-- Prescribed runway separation exists. -/
  separated : Bool
  /-- The anticipation check of 3-10-6 determines that separation will exist at the threshold. -/
  anticipated : Bool
  /-- The LUAW check of 3-10-5(e) and 3-10-6(b). -/
  luaw : Bool
  /-- The wake check. -/
  wake : Bool
  /-- The geometry check of the approach and the runway. -/
  geometry : Bool
  /-- Prescribed separation was observed as the aircraft crossed the threshold. -/
  threshold : Bool
  deriving DecidableEq, Repr, Inhabited

structure Judgment where
  needs : Needs
  says : Says
  checks : Checks
  deriving DecidableEq, Repr, Inhabited

structure Record where
  visit : Visit
  mode : Mode
  act : Act
  judgment : Judgment
  deriving DecidableEq, Repr

/-- `r` is an observation of `v` whose act is among `acts`. -/
def Seen (v : Visit) (acts : List Act) (r : Record) : Prop :=
  r.visit = v ∧ r.mode = .observe ∧ r.act ∈ acts

/-- `Seen` with a condition on the record's judgment. -/
def SeenIf (v : Visit) (acts : List Act) (p : Judgment → Bool) (r : Record) : Prop :=
  Seen v acts r ∧ p r.judgment = true

/-- Some element of `h` satisfies `start` on the elements before it, and no later element
satisfies `stop`. -/
def After {α : Type} (h : List α) (start : List α → α → Prop) (stop : α → Prop) : Prop :=
  ∃ before x rest, h = before ++ x :: rest ∧ start before x ∧ ∀ y ∈ rest, ¬ stop y

/-- Some element of `h` satisfies `start` on the elements before it, and no later element
satisfies `stop` on the elements before that element. -/
def Between {α : Type} (h : List α) (start stop : List α → α → Prop) : Prop :=
  ∃ before x rest, h = before ++ x :: rest ∧ start before x ∧
    ∀ k (lt : k < rest.length), ¬ stop (before ++ x :: rest.take k) rest[k]

/-- The controller's transmissions that the pilot must acknowledge (2-4-3). -/
def Act.instructions : List Act :=
  [.clear, .withhold, .goAround, .change, .turnOff, .taxi, .request, .transfer]

/-- A reply with a correct read back that carries the identification. -/
def Judgment.heard (j : Judgment) : Bool := j.says.correct && j.says.ident

section predicates

variable (h : List Record) (v : Visit)

/-! Authority. -/

/-- The approach is over: a go-around instruction, a report of going around, a runway change, a
touchdown, a landing on another surface, an exit, or a departure from the runway environment
was observed. -/
def Spent : Prop :=
  ∃ r ∈ h, Seen v [.goAround, .intent, .change, .touchdown, .wrongSurface, .exit, .left] r

/-- A landing clearance for the visit's runway is in force: one was transmitted while the
approach was not over, with no later continue instruction, go-around, report of going around,
runway change, clearance naming another runway, exit, departure, or landing on another
surface. -/
def Cleared : Prop :=
  After h (fun before x => SeenIf v [.clear] (·.says.runway) x ∧ ¬ Spent before v)
    (fun y => Seen v [.withhold, .goAround, .intent, .change, .exit, .left, .wrongSurface] y ∨
      SeenIf v [.clear] (!·.says.runway) y)

/-- A go-around instruction or the pilot's report of going around was observed. -/
def GoAround : Prop := ∃ r ∈ h, Seen v [.goAround, .intent] r

/-! Physical observations. -/

def Crossed : Prop := ∃ r ∈ h, Seen v [.threshold] r

def Landed : Prop := ∃ r ∈ h, Seen v [.touchdown] r

def Decelerated : Prop := ∃ r ∈ h, Seen v [.decelerate] r

/-- A blocked exit with no later exit or departure. -/
def Blocked : Prop := Since h (Seen v [.blocked]) (Seen v [.exit, .left])

/-- The aircraft occupies the runway: a threshold passage, a touchdown, a deceleration, or a
blocked exit with no later exit or departure from the runway environment. -/
def Occupied : Prop :=
  Since h (Seen v [.threshold, .touchdown, .decelerate, .blocked]) (Seen v [.exit, .left])

/-- A touchdown without a landing clearance in force, or a landing on another surface, with no
later exit or departure. -/
def Incursion : Prop :=
  After h (fun before x => (Seen v [.touchdown] x ∧ ¬ Cleared before v) ∨ Seen v [.wrongSurface] x)
    (Seen v [.exit, .left])

/-- Positive evidence that the aircraft is off the runway: an exit or a departure. -/
def Ended : Prop := ∃ r ∈ h, Seen v [.exit, .left] r

/-! Duties.  Each holds from its start until an act that meets it. -/

/-- 3-10-8: a continue instruction transmitted while the approach was not over awaits a landing
clearance that names the visit's runway and is transmitted while the approach is not over. -/
def Reevaluate : Prop :=
  Between h (fun before x => Seen v [.withhold] x ∧ ¬ Spent before v)
    (fun before y => SeenIf v [.clear] (·.says.runway) y ∧ ¬ Spent before v)

/-- 3-10-5(d): the pilot has not been told of the misalignment observed last. -/
def AlignInform : Prop := Since h (Seen v [.misaligned]) (Seen v [.inform])

/-- 3-10-5(d): no go-around instruction, runway change, or verified alignment followed the
misalignment observed last. -/
def AlignControl : Prop := Since h (Seen v [.misaligned]) (Seen v [.goAround, .change, .aligned])

def AlignmentDue : Prop := AlignInform h v ∨ AlignControl h v

def TurnDue : Prop := Since h (SeenIf v [.require] (·.needs.turn)) (Seen v [.turnOff])

def HoldDue : Prop :=
  Since h (SeenIf v [.require] (·.needs.hold)) (SeenIf v [.turnOff, .taxi] (·.says.hold))

/-- 3-10-9(b)(1): taxi directions are required before the transfer to ground control. -/
def TaxiDue : Prop := Since h (SeenIf v [.require] (·.needs.taxi)) (Seen v [.taxi])

/-- 3-10-9(b)(2): taxi directions that include the entry onto the active runway are required
before the aircraft moves off the runway. -/
def EnterDue : Prop :=
  Since h (SeenIf v [.require] (·.needs.enter)) (SeenIf v [.taxi] (·.says.enter))

def GroundDue : Prop :=
  Since h (SeenIf v [.require] (·.needs.intersection)) (Seen v [.protectGround])

def LocalDue : Prop :=
  Since h (SeenIf v [.require] (·.needs.intersection)) (Seen v [.protectLocal])

/-- A hold short was transmitted in a turn-off instruction or taxi directions, or the pilot read
back incorrectly, with no later correct read back that carries the identification. -/
def ReadbackDue : Prop :=
  Since h (fun y => SeenIf v [.turnOff, .taxi] (·.says.hold) y ∨ SeenIf v [.readback]
      (!·.says.correct) y)
    (SeenIf v [.readback] Judgment.heard)

/-- 3-10-9(d) and 2-4-3: an incorrect read back, or, while a read back was due, a reply other
than a correct, identified read back or the controller's observation that the reply is missing,
with no later request or such a read back. -/
def RequestDue : Prop :=
  After h (fun before x => Seen v [.acknowledge, .readback, .noReply] x ∧
      ¬ SeenIf v [.readback] Judgment.heard x ∧
      (ReadbackDue before v ∨ SeenIf v [.readback] (!·.says.correct) x))
    (fun y => Seen v [.request] y ∨ SeenIf v [.readback] Judgment.heard y)

/-- 2-4-3: a clearance or instruction with no later acknowledgment that carries the
identification and no later correct read back that carries it. -/
def AckDue : Prop :=
  Since h (Seen v Act.instructions)
    (fun y => SeenIf v [.acknowledge] (·.says.ident) y ∨ SeenIf v [.readback] Judgment.heard y)

/-- A duty of 3-10-9 that must be met before the exit is pending. -/
def ExitDue : Prop :=
  TurnDue h v ∨ HoldDue h v ∨ EnterDue h v ∨ GroundDue h v ∨ LocalDue h v

def DutyDue : Prop :=
  Reevaluate h v ∨ AlignmentDue h v ∨ TurnDue h v ∨ HoldDue h v ∨ TaxiDue h v ∨ EnterDue h v ∨
    GroundDue h v ∨ LocalDue h v ∨ ReadbackDue h v ∨ RequestDue h v ∨ AckDue h v

/-! Release. -/

/-- The visit holds nothing on the runway and owes nothing: positive evidence of an exit or a
departure, no occupancy, no incursion, no clearance in force, and no duty.  Evidence remains. -/
def Released : Prop :=
  Ended h v ∧ ¬ Occupied h v ∧ ¬ Incursion h v ∧ ¬ Cleared h v ∧ ¬ DutyDue h v

end predicates

/-- The separate tests of a record. -/
inductive Test where
  /-- The approach is not over (project rule). -/
  | fresh
  /-- 3-10-5(a): the runway named is the visit's runway. -/
  | runway
  /-- 3-10-5(a), (i): the runway number first. -/
  | runwayFirst
  /-- 3-10-5(h), (i). -/
  | shortened
  /-- 3-10-5(c). -/
  | change
  /-- 3-10-7. -/
  | unseen
  /-- 3-10-6(a): required traffic information. -/
  | traffic
  /-- 3-10-5(d): no alignment duty outstanding. -/
  | alignment
  /-- 3-10-6: prescribed separation, or the anticipation check. -/
  | separation
  /-- The LUAW check. -/
  | luaw
  /-- The wake check. -/
  | wake
  /-- The geometry check. -/
  | geometry
  /-- A threshold passage with a landing clearance in force, or after a go-around (project
  finding). -/
  | thresholdAuthority
  /-- 3-10-6: separation observed at the threshold passage. -/
  | threshold
  /-- A touchdown with a landing clearance in force. -/
  | authority
  /-- A touchdown without an earlier go-around instruction or report of going around. -/
  | goAround
  /-- A touchdown after an observed threshold passage. -/
  | crossed
  /-- A landing on the visit's runway. -/
  | surface
  /-- 3-10-9(a), (b): a hold short that a `require` record made due. -/
  | hold
  /-- 2-4-3: a reply that carries the aircraft's identification. -/
  | ident
  /-- 2-4-3, 3-10-9(d): a read back is correct, and an acknowledgment comes while no correct
  read back is due. -/
  | readback
  /-- 3-10-9: an exit with no turn-off, hold-short, (b)(2) taxi, or protection duty pending. -/
  | exitDuties
  /-- 3-10-9(b)(1): a transfer to ground control with no (b)(1) taxi directions pending. -/
  | transfer
  deriving DecidableEq, Repr

def Test.all : List Test :=
  [.fresh, .runway, .runwayFirst, .shortened, .change, .unseen, .traffic, .alignment,
    .separation, .luaw, .wake, .geometry, .thresholdAuthority, .threshold, .authority, .goAround,
    .crossed, .surface, .hold, .ident, .readback, .exitDuties, .transfer]

/-- The tests that concern each act. -/
def Applies : Act → Test → Prop
  | .clear, t => t = .fresh ∨ t = .runway ∨ t = .runwayFirst ∨ t = .shortened ∨ t = .change ∨
      t = .unseen ∨ t = .traffic ∨ t = .alignment ∨ t = .separation ∨ t = .luaw ∨ t = .wake ∨
      t = .geometry
  | .withhold, t => t = .fresh ∨ t = .runway ∨ t = .runwayFirst ∨ t = .shortened
  | .change, t => t = .fresh
  | .threshold, t => t = .thresholdAuthority ∨ t = .threshold
  | .touchdown, t => t = .authority ∨ t = .goAround ∨ t = .crossed
  | .wrongSurface, t => t = .surface
  | .turnOff, t => t = .hold
  | .taxi, t => t = .hold
  | .acknowledge, t => t = .ident ∨ t = .readback
  | .readback, t => t = .ident ∨ t = .readback
  | .exit, t => t = .exitDuties
  | .transfer, t => t = .transfer
  | _, _ => False

/-- The test `t` of the act `a` with the judgment `j` is met after the history `h`.  A test that
does not concern the act is met. -/
def Meets (h : List Record) (v : Visit) (j : Judgment) : Act → Test → Prop
  | .clear, .fresh => ¬ Spent h v
  | .clear, .runway => j.says.runway = true
  | .clear, .runwayFirst => j.says.runwayFirst = true
  | .clear, .shortened => j.needs.shortened = true → j.says.shortened = true
  | .clear, .change => j.needs.change = true → j.says.change = true
  | .clear, .unseen => j.needs.unseen = true → j.says.unseen = true
  | .clear, .traffic => j.needs.traffic = true → j.says.traffic = true
  | .clear, .alignment => ¬ AlignmentDue h v
  | .clear, .separation => j.checks.separated = true ∨ j.checks.anticipated = true
  | .clear, .luaw => j.checks.luaw = true
  | .clear, .wake => j.checks.wake = true
  | .clear, .geometry => j.checks.geometry = true
  | .withhold, .fresh => ¬ Spent h v
  | .withhold, .runway => j.says.runway = true
  | .withhold, .runwayFirst => j.says.runwayFirst = true
  | .withhold, .shortened => j.needs.shortened = true → j.says.shortened = true
  | .change, .fresh => ¬ Spent h v
  | .threshold, .thresholdAuthority => Cleared h v ∨ GoAround h v
  | .threshold, .threshold => j.checks.threshold = true
  | .touchdown, .authority => Cleared h v
  | .touchdown, .goAround => ¬ GoAround h v
  | .touchdown, .crossed => Crossed h v
  | .wrongSurface, .surface => False
  | .turnOff, .hold => HoldDue h v → j.says.hold = true
  | .taxi, .hold => HoldDue h v → j.says.hold = true
  | .acknowledge, .ident => j.says.ident = true
  | .acknowledge, .readback => ¬ ReadbackDue h v
  | .readback, .ident => j.says.ident = true
  | .readback, .readback => j.says.correct = true
  | .exit, .exitDuties => ¬ ExitDue h v
  | .transfer, .transfer => ¬ TaxiDue h v
  | _, _ => True

/-- Every test of the act is met. -/
def Permitted (h : List Record) (v : Visit) (a : Act) (j : Judgment) : Prop :=
  ∀ t, Meets h v j a t

/-! Evidence that no later record repairs. -/

/-- An observed record of the visit failed the test `t`, judged on the records before it. -/
def Failed (h : List Record) (v : Visit) (t : Test) : Prop :=
  After h (fun before x => x.visit = v ∧ x.mode = .observe ∧ ¬ Meets before v x.judgment x.act t)
    (fun _ => False)

def Evidence (h : List Record) (v : Visit) : Prop := ∃ t, Failed h v t

/-! Decision procedures, for kernel evaluation of the specification in the cases. -/

theorem Test.mem_all (t : Test) : t ∈ Test.all := by
  cases t <;> simp [Test.all]

theorem after_iff_splits {α : Type} {h : List α} {start : List α → α → Prop}
    {stop : α → Prop} :
    After h start stop ↔ ∃ s ∈ Issued.splits h, start s.1 s.2.1 ∧ ∀ y ∈ s.2.2, ¬ stop y := by
  constructor
  · rintro ⟨b, x, r, eq, rest⟩
    exact ⟨(b, x, r), Issued.mem_splits.mpr eq, rest⟩
  · rintro ⟨⟨b, x, r⟩, mem, rest⟩
    exact ⟨b, x, r, Issued.mem_splits.mp mem, rest⟩

theorem between_iff_splits {α : Type} {h : List α} {start stop : List α → α → Prop} :
    Between h start stop ↔ ∃ s ∈ Issued.splits h, start s.1 s.2.1 ∧
      ∀ k (lt : k < s.2.2.length), ¬ stop (s.1 ++ s.2.1 :: s.2.2.take k) s.2.2[k] := by
  constructor
  · rintro ⟨b, x, r, eq, rest⟩
    exact ⟨(b, x, r), Issued.mem_splits.mpr eq, rest⟩
  · rintro ⟨⟨b, x, r⟩, mem, rest⟩
    exact ⟨b, x, r, Issued.mem_splits.mp mem, rest⟩

theorem permitted_iff_all {h : List Record} {v : Visit} {a : Act} {j : Judgment} :
    Permitted h v a j ↔ ∀ t ∈ Test.all, Meets h v j a t :=
  ⟨fun p t _ => p t, fun p t => p t (Test.mem_all t)⟩

instance (v : Visit) (acts : List Act) (r : Record) : Decidable (Seen v acts r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (v : Visit) (acts : List Act) (p : Judgment → Bool) (r : Record) :
    Decidable (SeenIf v acts p r) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance {α : Type} (h : List α) (start : List α → α → Prop) (stop : α → Prop)
    [∀ b x, Decidable (start b x)] [DecidablePred stop] : Decidable (After h start stop) :=
  decidable_of_iff _ after_iff_splits.symm

instance {α : Type} (h : List α) (start stop : List α → α → Prop)
    [∀ b x, Decidable (start b x)] [∀ b x, Decidable (stop b x)] :
    Decidable (Between h start stop) :=
  decidable_of_iff _ between_iff_splits.symm

section decidable

variable (h : List Record) (v : Visit)

instance : Decidable (Spent h v) := inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance : Decidable (Cleared h v) := by unfold Cleared; infer_instance
instance : Decidable (GoAround h v) := inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance : Decidable (Crossed h v) := inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance : Decidable (Landed h v) := inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance : Decidable (Decelerated h v) := inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance : Decidable (Blocked h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (Occupied h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (Ended h v) := inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance : Decidable (Incursion h v) := by unfold Incursion; infer_instance
instance : Decidable (Reevaluate h v) := by unfold Reevaluate; infer_instance
instance : Decidable (AlignInform h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (AlignControl h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (AlignmentDue h v) := inferInstanceAs (Decidable (_ ∨ _))
instance : Decidable (TurnDue h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (HoldDue h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (TaxiDue h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (EnterDue h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (GroundDue h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (LocalDue h v) := inferInstanceAs (Decidable (Since _ _ _))
instance : Decidable (ReadbackDue h v) := by unfold ReadbackDue; infer_instance
instance : Decidable (RequestDue h v) := by unfold RequestDue; infer_instance
instance : Decidable (AckDue h v) := by unfold AckDue; infer_instance
instance : Decidable (ExitDue h v) := by unfold ExitDue; infer_instance
instance : Decidable (DutyDue h v) := by unfold DutyDue; infer_instance
instance : Decidable (Released h v) := by unfold Released; infer_instance

end decidable

instance (h : List Record) (v : Visit) (j : Judgment) (a : Act) (t : Test) :
    Decidable (Meets h v j a t) := by
  cases a <;> cases t <;> unfold Meets <;> infer_instance

instance (h : List Record) (v : Visit) (a : Act) (j : Judgment) :
    Decidable (Permitted h v a j) :=
  decidable_of_iff _ permitted_iff_all.symm

instance (h : List Record) (v : Visit) (t : Test) : Decidable (Failed h v t) := by
  unfold Failed; infer_instance

theorem evidence_iff_all {h : List Record} {v : Visit} :
    Evidence h v ↔ ∃ t ∈ Test.all, Failed h v t :=
  ⟨fun ⟨t, f⟩ => ⟨t, Test.mem_all t, f⟩, fun ⟨t, _, f⟩ => ⟨t, f⟩⟩

instance (h : List Record) (v : Visit) : Decidable (Evidence h v) :=
  decidable_of_iff _ evidence_iff_all.symm

instance (a : Act) (t : Test) : Decidable (Applies a t) := by
  cases a <;> unfold Applies <;> infer_instance

end Demos.ATC.Approach
