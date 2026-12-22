module

public import Demos.ATC.Wake

@[expose] public section

/-! Arrival duties of FAA JO 7110.65BB Change 3 at one assessment time, for one encounter or visit
that the caller supplies: the wake turbulence advisories of 3-10-3(b) and 3-10-4(d), the
separation of 3-10-4(c), the instructions and traffic advisories of 3-10-4(a) under visual
separation, the runway and wind of 3-10-5(g), and the assistance of 3-10-8.  Notice 7110.807
changes other parts of 3-10-5, which the model leaves out.  The model reviews evidence for
research.  It issues no clearance, authorizes no takeoff or landing, and combines no result into a
grant.

The host supplies every fact as of the assessment time: the encounter (an arriving follower and
the departure or arrival ahead of it), the wake categories A through I, message identity and
content, the completeness of the record, applicability, appropriateness, and whether the
opportunity for a communication has closed.  The model infers no clearance, validity of selection,
aircraft identity, traffic geometry, or truth of an observation.  A fact is established, excluded,
unknown, or conflicting (`Fact`).

A judgment (`Judgment`) is met, failed, pending, unknown, inconsistent, or not applicable.  Each
duty is a rule over Boolean readings of its facts, and the judgment of a duty is the rule's value
in every reading of the facts; when readings give different values, it is inconsistent if some
fact of the duty conflicts and unknown otherwise (`Judged`).  So met, failed, pending, and not
applicable hold only when every reading gives them, whatever the conflicting evidence.  Facts that
a duty combines, such as an advisory addressed to the follower, about the leader, and stating the
item, combine first by `Fact.and`, so a conflict in a conjunct that another conjunct excludes does
not reach the judgment.

A communication duty (`communication`) is not applicable unless required, met when the
communication was given, pending while the opportunity is open, failed when the opportunity has
closed on a complete record, and unknown when it has closed on an incomplete one.  So a missing
record never establishes a violation, and a finite record never establishes that the opportunity
has closed: the host says so. -/

namespace Demos.ATC.ArrivalDuty

open Demos.ATC (WakeClass)

inductive Judgment where
  | met | failed | pending | unknown | inconsistent | notApplicable
  deriving DecidableEq, Repr

def Judgment.code : Judgment → UInt64
  | .met => 1 | .failed => 2 | .pending => 3 | .unknown => 4 | .inconsistent => 5
  | .notApplicable => 6

/-- A fact as of the assessment time: established, excluded, unknown, or with conflicting
evidence. -/
inductive Fact where
  | yes | no | unknown | conflict
  deriving DecidableEq, Repr

/-- The Boolean values that a fact may take. -/
def Fact.readings : Fact → List Bool
  | .yes => [true]
  | .no => [false]
  | .unknown => [true, false]
  | .conflict => [true, false]

def Fact.ofBool (b : Bool) : Fact := if b then .yes else .no

/-- Both facts: excluded when one is, conflicting when neither is excluded and one conflicts,
unknown when neither conflicts and one is unknown, and established otherwise. -/
def Fact.and : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .yes, .yes => .yes

/-- Either fact: established when one is, conflicting when neither is established and one
conflicts, unknown when neither conflicts and one is unknown, and excluded otherwise. -/
def Fact.or : Fact → Fact → Fact
  | .yes, _ => .yes
  | _, .yes => .yes
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .no, .no => .no

/-- Every reading of a list of facts. -/
def readings : List Fact → List (List Bool)
  | [] => [[]]
  | f :: fs => f.readings.flatMap fun b => (readings fs).map (b :: ·)

/-- The judgment `j` of the rule `r` over the facts `fs`: the rule's value in every reading, or,
when two readings give different values, inconsistent if some fact conflicts and unknown
otherwise. -/
def Judged (r : List Bool → Judgment) (fs : List Fact) (j : Judgment) : Prop :=
  (∀ x ∈ readings fs, r x = j) ∨
    ((∃ x ∈ readings fs, ∃ y ∈ readings fs, r x ≠ r y) ∧
      ((j = .inconsistent ∧ Fact.conflict ∈ fs) ∨ (j = .unknown ∧ Fact.conflict ∉ fs)))

instance (r : List Bool → Judgment) (fs : List Fact) (j : Judgment) : Decidable (Judged r fs j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A communication duty over the readings of required, given, the record complete, and the
opportunity closed. -/
def communication : List Bool → Judgment
  | [required, given, complete, closed] =>
    if !required then .notApplicable else if given then .met
    else if !closed then .pending else if complete then .failed else .unknown
  | _ => .unknown

/-- Every conjunct holds: the conditions of an advisory trigger, `met` when they hold. -/
def allTrue (xs : List Bool) : Judgment := if xs.all id then .met else .notApplicable

/-! ## Wake categories -/

/-- 3-10-3(b) and 3-10-4(c): followers B through I behind A, B, or D; E through I behind C; and I
behind E. -/
def Listed (follower leader : WakeClass) : Prop :=
  (leader ∈ [.A, .B, .D] ∧ follower ∈ [.B, .C, .D, .E, .F, .G, .H, .I]) ∨
    (leader = .C ∧ follower ∈ [.E, .F, .G, .H, .I]) ∨ (leader = .E ∧ follower = .I)

instance (f l : WakeClass) : Decidable (Listed f l) := inferInstanceAs (Decidable (_ ∨ _))

/-- 3-10-4(c): 180 seconds for a listed follower behind A, 120 seconds for the other listed
pairs, and no interval for an unlisted pair. -/
def Required (follower leader : WakeClass) : Option Nat :=
  if Listed follower leader then (if leader = .A then some 180 else some 120) else none

/-- 3-10-4(d)(1): a departure of category A, B, C, D, or E. -/
def CrossingLeader (leader : WakeClass) : Prop := leader ∈ [.A, .B, .C, .D, .E]

instance (l : WakeClass) : Decidable (CrossingLeader l) := inferInstanceAs (Decidable (_ ∈ _))

/-- 3-10-4(d)(2): an arriving A, B, C, or D, and an arriving E for a follower of category I. -/
def VfrPair (follower leader : WakeClass) : Prop :=
  leader ∈ [.A, .B, .C, .D] ∨ (leader = .E ∧ follower = .I)

instance (f l : WakeClass) : Decidable (VfrPair f l) := inferInstanceAs (Decidable (_ ∨ _))

/-! ## The advisory triggers -/

/-- The runways of the follower's landing and of the leader's operation. -/
inductive Relation where
  | unknown | same | parallel | other
  deriving DecidableEq, Repr

/-- The same runway, or parallel runways whose centerlines are less than 2500 feet apart, with the
separation in feet when known. -/
def near : Relation → Option Nat → Fact
  | .same, _ => .yes
  | .other, _ => .no
  | .unknown, _ => .unknown
  | .parallel, some gap => if gap < 2500 then .yes else .no
  | .parallel, none => .unknown

/-- The facts of one trigger for the encounter.

* `sameOrClose relation gap`, 3-10-3(b): the follower lands behind a departure or arrival on the
  same runway or a parallel runway less than 2500 feet away.
* `crossingDeparture crossing rotation wake`, 3-10-4(d)(1): the follower lands on a crossing runway
  behind a departure (`crossing`), its path crosses behind the departure's rotation point
  (`rotation`), and the leader requires wake separation behind it (`wake`), an external fact
  independent of the interval of the pair.
* `vfrCrossing vfr intersecting`, 3-10-4(d)(2): the follower is VFR (`vfr`) and lands on a crossing
  runway whose arrival path intersects that of the arriving leader (`intersecting`). -/
inductive Trigger where
  | sameOrClose (relation : Relation) (gap : Option Nat)
  | crossingDeparture (crossing rotation wake : Fact)
  | vfrCrossing (vfr intersecting : Fact)
  deriving DecidableEq, Repr

/-- The conditions of a trigger, the category condition first. -/
def Trigger.conditions (follower leader : WakeClass) : Trigger → List Fact
  | .sameOrClose r g => [Fact.ofBool (decide (Listed follower leader)), near r g]
  | .crossingDeparture c r w => [Fact.ofBool (decide (CrossingLeader leader)), c, r, w]
  | .vfrCrossing v i => [Fact.ofBool (decide (VfrPair follower leader)), v, i]

/-- Whether the advisory is required: met when every condition holds in every reading, not
applicable when some condition fails in every reading. -/
def Triggered (follower leader : WakeClass) (t : Trigger) (j : Judgment) : Prop :=
  Judged allTrue (t.conditions follower leader) j

/-! ## The advisory -/

/-- The required advisory and its record: given to the follower, about the leader, stating the
wake caution, the leader's position, its altitude, and its direction; whether the controller knew
the altitude; whether the record of communications is complete; and whether the opportunity for
the advisory has closed. -/
structure Advisory where
  toFollower : Fact
  aboutLeader : Fact
  caution : Fact
  position : Fact
  altitude : Fact
  direction : Fact
  altitudeKnown : Fact
  complete : Fact
  closed : Fact
  deriving DecidableEq, Repr

/-- An item given: an advisory to the follower about the leader stating it. -/
def Advisory.given (m : Advisory) (item : Fact) : Fact :=
  m.toFollower.and (m.aboutLeader.and item)

/-- The fact that a trigger's judgment gives: established when met, excluded when not
applicable, conflicting when inconsistent, and unknown otherwise. -/
def Judgment.fact : Judgment → Fact
  | .met => .yes
  | .notApplicable => .no
  | .inconsistent => .conflict
  | _ => .unknown

/-- The four items of the advisory under the applicability `app`: caution, position, altitude
(required only when the controller knew it), and direction. -/
def Advisory.Caution (app : Fact) (m : Advisory) (j : Judgment) : Prop :=
  Judged communication [app, m.given m.caution, m.complete, m.closed] j

def Advisory.Position (app : Fact) (m : Advisory) (j : Judgment) : Prop :=
  Judged communication [app, m.given m.position, m.complete, m.closed] j

def Advisory.Altitude (app : Fact) (m : Advisory) (j : Judgment) : Prop :=
  Judged communication [app.and m.altitudeKnown, m.given m.altitude, m.complete, m.closed] j

def Advisory.Direction (app : Fact) (m : Advisory) (j : Judgment) : Prop :=
  Judged communication [app, m.given m.direction, m.complete, m.closed] j

/-! ## Separation on a crossing runway -/

/-- The interval method of 3-10-4(c) for a pair and the range `[lo, hi]` of seconds known to
hold the actual interval, or no range: not applicable for an unlisted pair; met when every
interval in the range is at least the required one; failed when every one is below it; unknown
when the range straddles it or is missing. -/
def IntervalMethod (follower leader : WakeClass) : Option (Nat × Nat) → Judgment → Prop
  | _, .notApplicable => Required follower leader = none
  | none, .unknown => ∃ s, Required follower leader = some s
  | none, _ => False
  | some (lo, hi), .met => ∃ s, Required follower leader = some s ∧ lo ≤ hi ∧
      ∀ t, lo ≤ t → t ≤ hi → s ≤ t
  | some (lo, hi), .failed => ∃ s, Required follower leader = some s ∧ lo ≤ hi ∧
      ∀ t, lo ≤ t → t ≤ hi → t < s
  | some (lo, hi), .unknown => ∃ s, Required follower leader = some s ∧
      (∃ t, lo ≤ t ∧ t ≤ hi ∧ s ≤ t) ∧ (∃ t, lo ≤ t ∧ t ≤ hi ∧ t < s)
  | some _, _ => False

/-- The radar method: appropriate radar separation established, pending while the opportunity is
open. -/
def radarRule : List Bool → Judgment
  | [applies, radar, closed] =>
    if !applies then .notApplicable else if radar then .met else if !closed then .pending
    else .failed
  | _ => .unknown

/-- The interval method where the duty applies. -/
def intervalRule (iv : Judgment) : List Bool → Judgment
  | [applies] => if applies then iv else .notApplicable
  | _ => .unknown

/-- The duty: appropriate radar separation or the required interval.  An unknown interval may
meet the duty, so without radar separation the duty is unknown, open or closed; an interval that
fails or does not apply leaves radar separation as the only method, pending while open. -/
def separationRule (iv : Judgment) : List Bool → Judgment
  | [applies, radar, closed] =>
    if !applies then .notApplicable else if radar || iv == .met then .met
    else if iv == .unknown then .unknown else if !closed then .pending else .failed
  | _ => .unknown

/-- An arrival landing on a crossing runway that flies through the airborne path behind a
departure (`applies`), with appropriate radar separation established (`radar`), whether the
opportunity has closed (`closed`), the categories, and the host's range of seconds known to hold
the interval that 3-10-4(c) measures, whose ending events the host fixes; before the arrival
reaches the point, the range's high end bounds the interval that can still arise.  For an unlisted
pair the interval method is not applicable, so where the duty applies only radar separation meets
it. -/
structure Separation where
  applies : Fact
  radar : Fact
  closed : Fact
  follower : WakeClass
  leader : WakeClass
  range : Option (Nat × Nat)
  deriving DecidableEq, Repr

def Separation.Radar (s : Separation) (j : Judgment) : Prop :=
  Judged radarRule [s.applies, s.radar, s.closed] j

def Separation.Interval (s : Separation) (j : Judgment) : Prop :=
  ∃ iv, IntervalMethod s.follower s.leader s.range iv ∧ Judged (intervalRule iv) [s.applies] j

def Separation.Duty (s : Separation) (j : Judgment) : Prop :=
  ∃ iv, IntervalMethod s.follower s.leader s.range iv ∧
    Judged (separationRule iv) [s.applies, s.radar, s.closed] j

/-! ## Visual separation -/

/-- The tower applies visual separation in the situation of 3-10-4(a) (`applies`), with the
appropriate instructions and the traffic advisories that protect a possible go-around or missed
approach from traffic on the other runway, as external facts. -/
structure Visual where
  applies : Fact
  instructions : Fact
  advisories : Fact
  complete : Fact
  closed : Fact
  deriving DecidableEq, Repr

def Visual.Instructions (v : Visual) (j : Judgment) : Prop :=
  Judged communication [v.applies, v.instructions, v.complete, v.closed] j

def Visual.Advisories (v : Visual) (j : Judgment) : Prop :=
  Judged communication [v.applies, v.advisories, v.complete, v.closed] j

/-! ## Runway and wind on a military clearance -/

/-- The addressed instruction. -/
inductive Kind where
  | unknown | land | touchAndGo | stopAndGo | lowApproach | option | continue | other
  deriving DecidableEq, Repr

/-- 3-10-5(g) applies to a clearance to land, touch and go, stop and go, low approach, or the
option, and not to an instruction to continue. -/
def Kind.listed : Kind → Fact
  | .unknown => .unknown
  | .land | .touchAndGo | .stopAndGo | .lowApproach | .option => .yes
  | .continue | .other => .no

/-- The clearance of 3-10-5(g): issued by an Army, Navy, or Air Force controller (`military`), its
kind, addressed to the visit's aircraft (`addressed`), the items it states, whether it stated a
calm wind, the host's interpretation whether a calm wind states direction and velocity
(`calmCounts`), and whether the record is complete. -/
structure Wind where
  military : Fact
  kind : Kind
  addressed : Fact
  runway : Fact
  direction : Fact
  velocity : Fact
  calm : Fact
  calmCounts : Fact
  complete : Fact
  deriving DecidableEq, Repr

def Wind.required (w : Wind) : Fact := w.military.and (w.kind.listed.and w.addressed)

def Wind.calmWind (w : Wind) : Fact := w.calm.and w.calmCounts

/-- The items are judged on the issued clearance, so the opportunity has closed. -/
def Wind.Runway (w : Wind) (j : Judgment) : Prop :=
  Judged communication [w.required, w.runway, w.complete, .yes] j

def Wind.Direction (w : Wind) (j : Judgment) : Prop :=
  Judged communication [w.required, w.direction.or w.calmWind, w.complete, .yes] j

def Wind.Velocity (w : Wind) (j : Judgment) : Prop :=
  Judged communication [w.required, w.velocity.or w.calmWind, w.complete, .yes] j

/-! ## Assistance while withholding a landing clearance -/

/-- 3-10-8: while withholding a landing clearance, assist the pilot to the extent possible.  Met
when the extent of available assistance is known and complete and all of it was provided; failed
when the opportunity has closed, the extent is known, and some of it was not; unknown when it has
closed and the extent is not known; pending while it is open. -/
def assistRule : List Bool → Judgment
  | [withholding, extent, provided, closed] =>
    if !withholding then .notApplicable else if extent && provided then .met
    else if !closed then .pending else if extent then .failed else .unknown
  | _ => .unknown

/-- Withholding a landing clearance (`withholding`), the extent of available assistance known and
complete (`extent`), all of it provided (`provided`), whether the opportunity has closed, and an
apparent violation by the pilot (`violation`), which excuses nothing. -/
structure Assist where
  withholding : Fact
  extent : Fact
  provided : Fact
  closed : Fact
  violation : Fact
  deriving DecidableEq, Repr

def Assist.Duty (a : Assist) (j : Judgment) : Prop :=
  Judged assistRule [a.withholding, a.extent, a.provided, a.closed] j

/-! ## Decision procedures -/

instance (f l : WakeClass) (t : Trigger) (j : Judgment) : Decidable (Triggered f l t j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (a : Fact) (m : Advisory) (j : Judgment) : Decidable (m.Caution a j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (a : Fact) (m : Advisory) (j : Judgment) : Decidable (m.Position a j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (a : Fact) (m : Advisory) (j : Judgment) : Decidable (m.Altitude a j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (a : Fact) (m : Advisory) (j : Judgment) : Decidable (m.Direction a j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (s : Separation) (j : Judgment) : Decidable (s.Radar j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (v : Visual) (j : Judgment) : Decidable (v.Instructions j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (v : Visual) (j : Judgment) : Decidable (v.Advisories j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (w : Wind) (j : Judgment) : Decidable (w.Runway j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (w : Wind) (j : Judgment) : Decidable (w.Direction j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (w : Wind) (j : Judgment) : Decidable (w.Velocity j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

instance (a : Assist) (j : Judgment) : Decidable (a.Duty j) :=
  inferInstanceAs (Decidable (Judged _ _ _))

end Demos.ATC.ArrivalDuty
