module

public import LeanExe.Base

@[expose] public section

/-! Facility procedures for runway use, a project model for simulation.  It follows FAA JO
7210.3EE Change 3, paragraph 10-3-8 (line up and wait, LUAW) with Notice JO 7210.979, effective
November 24, 2026, which amends 10-3-8(a)(4) and (a)(6), and paragraph 10-1-7 (use of active
runways).  Each provision is a separate test of one applicable question at the stated time: a
manager's directive or submission, a supervisor's review, or a controller's or position's
arrangement at an operation.  A met test issues no movement authority, and no test infers
actual authorization from a document or from an earlier assignment.  The reporting, approval,
and real-time tests are distinct, and no test claims that an operation is permitted overall.  The
host separately forbids simultaneous grants.

Every input is complete: a Boolean of the host, a finite code, or a natural number.  Some tests
take the condition under which their provision applies, such as a crossing purpose, a count and
the time of day, a due review, an instrumented airport, an applicable item, a night intersection,
a proposed change, or an exit beyond which an aircraft needs another taxiway, runway, or ramp to
clear.  When that condition does not arise, the provision imposes nothing and the test is met.
The other tests take no such condition, and the host calls them only for an operation or a
facility to which their provision applies.

* `LocalPermitted`, 10-3-8(a)(4): local control stands alone or is combined with another local
  position, local assist, or local monitor, or with a Class B or helicopter position that is
  established and has defined control tower airspace.  Every other combination fails, a combination
  with watch supervision included.
* `StandAlone`, 10-3-8(a)(6): the watch supervision position (operations supervisor or
  controller-in-charge) is staffed and combined with no other position.
* `Assisted`, 10-3-8(a)(5): when two or more aircraft line up and wait on the same runway at once
  between sunrise and sunset, local assist or local monitor is staffed.
* `Basis`, 10-3-8(a)(1) to (3): the operational need exists, the configuration and local conditions
  were reviewed beforehand, and the directive prescribes local procedures, methods to maintain
  position awareness, and consolidation and staffing.
* `LandingConditions`, 10-3-8(a)(3): when the directive permits landing clearance with an aircraft
  holding in position, it requires a full core alert runway configuration, a reported ceiling of
  at least 800 feet, and a reported visibility of at least 2 miles.  The test reads the directive's
  requirements, not the weather, and applies the same conditional inclusion test as the items of
  (e) to (i).
* `ItemCovered`, 10-3-8(a)(3)(e) to (i): an applicable item (geometry, weather and time, fleet mix,
  traffic volume and complexity, or visibility restrictions) is included in the directive.
* `SupervisorReview`, 10-3-8(a)(7): the operations supervisor or controller-in-charge reviewed
  2-6-1(a) with emphasis on situational awareness and on managing distractions.
* `NightIntersection`, 10-3-8(a)(8): an operation at an intersection between sunset and sunrise uses
  a departure-only runway, and no second aircraft lines up and waits on the same runway at once.
* `DailyEntry`, 10-3-8(a)(8): the daily record holds the entry of the change, effect or suspension.
  The entry records the change and gives no authority to use the operation.
* `Submitted`, 10-3-8(a)(8): the local directive was submitted for approval to the proper director,
  on a day that precedes the planned implementation by 90 days or more, 90 included.
* `ChangesNotified`, 10-3-8(a)(8): a proposed operational change is notified separately.
* `ApprovalRetained`, 10-3-8(b): the operational need and the directive were submitted to that
  director for approval, the director is the proper one, the approval is in evidence, and the
  correspondence is retained.
* `AnnualReview`, 10-3-8(c): a due annual review was done, and its results were forwarded to the
  director and archived there.
* `RunwayDirective`, 10-1-7(a) and (d): the directive provides for efficient use, for positive
  control and coordination, and for position awareness at local and at ground.
* `Authorized`, 10-1-7(a) and (d): an authorization to taxi or proceed on or along an active runway
  for a purpose other than crossing is by direct communication, on the local frequency, or on the
  ground frequency after completed coordination with local for an operation that the directive
  specifically describes.
* `AidUse`, 10-1-7(b) and (c): the use of an applicable required memory aid is prescribed at the
  appropriate positions, and the aid is from the toolbox, or outside it approved by the Director of
  Strategic Operations through the Service Area Director of Air Traffic Operations, who coordinated
  with Runway Safety.
* `ExceptionApproved`, 10-1-7(e): a proposed prearranged coordination exception has director
  approval, equivalent safeguards, a complex location with a demonstrated extraordinary need that
  standard procedures do not meet, and a directive of responsibilities and safeguards against
  inadvertent simultaneous use, and the safeguards do not rely solely on sight.
* `CoordinatorAuthority`, 10-1-7(e)(2) and (3): a cab coordinator who authorizes a crossing works
  under restraints against unanticipated action by local, coordinates with local beforehand when the
  crossing is in front of an aircraft on the runway awaiting takeoff, has direct knowledge of
  current local traffic, has a separate directive of function, authority, and accountability with
  prior director approval, and does more than relay information.
* `CoordinatorPerformance`, 10-1-7(e): at performance, the coordinated operation is timely, and any
  necessary prevention is done.  The suggested restraints for arrivals are guidance and are not
  modeled.
* `DiagramReview`, 10-1-7(f): at an instrumented towered airport, a due annual review checked the
  diagrams for current centerline headings and the compatibility of departures.
* `ExitDirective`, 10-1-7(g): where an exiting aircraft needs another taxiway, runway, or ramp
  beyond the exit to clear the runway, a local and ground coordination directive exists.

The trusted inputs, which no test establishes, are these.

1. The host supplies every fact at the stated time: the applicable provisions and items, the
   assignments and combinations of positions, staffing, the time of day relative to sunrise and
   sunset, the number of aircraft lining up and waiting on a runway, frequencies, coordination,
   and the events of the daily record.
2. The host identifies the annual period and when a review is due, the competent persons, the
   proper director and approval evidence, the contents of the documents, and every other
   requirement, including the controller approval of 3-9-4(f).
3. Local assist and local monitor count as staffed for 10-3-8(a)(5) only when a person works the
   position apart from local control.  The local frequency of 10-1-7 is the appropriate local
   control frequency for the operation; any other frequency, another local position's included,
   is the code of another frequency.
4. A directive's ceiling and visibility are the minima that it requires, in feet and in
   hundredths of a statute mile, 0 when it states none.  Days count from a common epoch.
5. The tests compare the supplied facts.  That the facts describe the facility is a separate
   assumption. -/

namespace Demos.ATC.RunwayUse

/-! ## Enumerations and their words -/

/-- The position with which local control is combined, if any. -/
inductive Combination where
  | alone
  | otherLocal
  | assist
  | monitor
  | classB
  | watch
  | nonLocal
  deriving DecidableEq, Repr, Inhabited

/-- The conditional items of 10-3-8(a)(3)(e) through (i). -/
inductive Item where
  | geometry
  | weatherTime
  | fleetMix
  | volume
  | visibility
  deriving DecidableEq, Repr, Inhabited

/-- A change of the night intersection operation that the daily record must show. -/
inductive Change where
  | effect
  | suspension
  deriving DecidableEq, Repr, Inhabited

/-- The entry of the daily record. -/
inductive Entry where
  | effect
  | suspension
  | absent
  deriving DecidableEq, Repr, Inhabited

/-- The frequency of an authorization. -/
inductive Frequency where
  /-- The appropriate local control frequency for the operation. -/
  | localControl
  | groundControl
  /-- Any other frequency, another local position's included. -/
  | other
  deriving DecidableEq, Repr, Inhabited

/-- The memory aids of 10-1-7(b). -/
inductive Aid where
  | closed
  | crossing
  | vehicle
  | holdShort
  | lineUp
  | landing
  deriving DecidableEq, Repr, Inhabited

def combinationWord : Combination → UInt64
  | .alone => 0 | .otherLocal => 1 | .assist => 2 | .monitor => 3 | .classB => 4 | .watch => 5
  | .nonLocal => 6

def itemWord : Item → UInt64
  | .geometry => 0 | .weatherTime => 1 | .fleetMix => 2 | .volume => 3 | .visibility => 4

def changeWord : Change → UInt64
  | .effect => 0 | .suspension => 1

def entryWord : Entry → UInt64
  | .effect => 0 | .suspension => 1 | .absent => 2

def frequencyWord : Frequency → UInt64
  | .localControl => 0 | .groundControl => 1 | .other => 2

def aidWord : Aid → UInt64
  | .closed => 0 | .crossing => 1 | .vehicle => 2 | .holdShort => 3 | .lineUp => 4
  | .landing => 5

/-! ## Valid words -/

/-- A Boolean word: 0 for false, 1 for true. -/
def IsFlag (w : UInt64) : Prop := w = 0 ∨ w = 1

def IsCombination (w : UInt64) : Prop := ∃ c, combinationWord c = w
def IsItem (w : UInt64) : Prop := ∃ x, itemWord x = w
def IsChange (w : UInt64) : Prop := ∃ x, changeWord x = w
def IsEntry (w : UInt64) : Prop := ∃ x, entryWord x = w
def IsFrequency (w : UInt64) : Prop := ∃ x, frequencyWord x = w
def IsAid (w : UInt64) : Prop := ∃ x, aidWord x = w

/-! ## The provisions -/

/-- 10-3-8(a)(4): the combination of local control is permitted. -/
def LocalPermitted (c : Combination) (established defined : Prop) : Prop :=
  c = .alone ∨ c = .otherLocal ∨ c = .assist ∨ c = .monitor ∨
    (c = .classB ∧ established ∧ defined)

/-- 10-3-8(a)(6): a stand-alone watch supervision position. -/
def StandAlone (staffed combined : Prop) : Prop := staffed ∧ ¬ combined

/-- 10-3-8(a)(5): `count` aircraft line up and wait on the same runway at once. -/
def Assisted (count : Nat) (daytime assist monitor : Prop) : Prop :=
  2 ≤ count ∧ daytime → assist ∨ monitor

/-- 10-3-8(a)(1) to (3). -/
def Basis (need reviewed procedures awareness staffing : Prop) : Prop :=
  need ∧ reviewed ∧ procedures ∧ awareness ∧ staffing

/-- 10-3-8(a)(3): a directive that permits landing clearance with an aircraft holding in position
requires the core alert configuration, a ceiling in feet, and a visibility in hundredths of a
statute mile. -/
def LandingConditions (permitted coreAlert : Prop) (ceiling visibility : Nat) : Prop :=
  permitted → coreAlert ∧ 800 ≤ ceiling ∧ 200 ≤ visibility

/-- 10-3-8(a)(3)(e) to (i): an applicable item is included. -/
def ItemCovered (applicable included : Prop) : Prop := applicable → included

/-- 10-3-8(a)(7). -/
def SupervisorReview (reviewed awareness distractions : Prop) : Prop :=
  reviewed ∧ awareness ∧ distractions

/-- 10-3-8(a)(8): an intersection between sunset and sunrise. -/
def NightIntersection (intersection night departureOnly another : Prop) : Prop :=
  intersection ∧ night → departureOnly ∧ ¬ another

/-- 10-3-8(a)(8): the daily record holds the entry of the change. -/
def DailyEntry (c : Change) (e : Entry) : Prop :=
  (c = .effect ∧ e = .effect) ∨ (c = .suspension ∧ e = .suspension)

/-- 10-3-8(a)(8): the submission precedes the planned implementation, by 90 days or more. -/
def Submitted (submitted proper : Prop) (submitDay implementDay : Nat) : Prop :=
  submitted ∧ proper ∧ submitDay ≤ implementDay ∧ 90 ≤ implementDay - submitDay

/-- 10-3-8(a)(8): a proposed operational change is notified separately. -/
def ChangesNotified (proposed notified : Prop) : Prop := proposed → notified

/-- 10-3-8(b). -/
def ApprovalRetained (need directive proper approved retained : Prop) : Prop :=
  need ∧ directive ∧ proper ∧ approved ∧ retained

/-- 10-3-8(c). -/
def AnnualReview (due reviewed forwarded archived : Prop) : Prop :=
  due → reviewed ∧ forwarded ∧ archived

/-- 10-1-7(a) and (d): the directive for the use of active runways. -/
def RunwayDirective (efficient control localAwareness groundAwareness : Prop) : Prop :=
  efficient ∧ control ∧ localAwareness ∧ groundAwareness

/-- 10-1-7(a) and (d): an authorization to taxi or proceed on or along an active runway. -/
def Authorized (crossing direct : Prop) (f : Frequency) (coordinated described : Prop) : Prop :=
  crossing ∨ (direct ∧ (f = .localControl ∨ (f = .groundControl ∧ coordinated ∧ described)))

/-- 10-1-7(b) and (c): an applicable required memory aid. -/
def AidUse (prescribed toolbox director serviceArea runwaySafety : Prop) : Prop :=
  prescribed ∧ (toolbox ∨ (director ∧ serviceArea ∧ runwaySafety))

/-- 10-1-7(e): a proposed prearranged coordination exception. -/
def ExceptionApproved (approved equivalent complex need directive visualOnly : Prop) : Prop :=
  approved ∧ equivalent ∧ complex ∧ need ∧ directive ∧ ¬ visualOnly

/-- 10-1-7(e)(2) and (3): a cab coordinator's authority for a crossing. -/
def CoordinatorAuthority (restraints inFront coordinated knowledge directive approved
    relayOnly : Prop) : Prop :=
  restraints ∧ (inFront → coordinated) ∧ knowledge ∧ directive ∧ approved ∧ ¬ relayOnly

/-- 10-1-7(e): the coordinated operation at performance. -/
def CoordinatorPerformance (timely needed prevented : Prop) : Prop :=
  timely ∧ (needed → prevented)

/-- 10-1-7(f). -/
def DiagramReview (instrumented due diagrams compatibility : Prop) : Prop :=
  instrumented ∧ due → diagrams ∧ compatibility

/-- 10-1-7(g). -/
def ExitDirective (beyond directive : Prop) : Prop := beyond → directive

/-! ## Replies -/

/-- The exact meaning of a reply `r`: 1 exactly when the words are valid and the provision holds,
2 exactly when they are valid and it fails, and 0 exactly when a word is malformed. -/
structure Exact (valid holds : Prop) (r : UInt64) : Prop where
  met : r = 1 ↔ valid ∧ holds
  failed : r = 2 ↔ valid ∧ ¬ holds
  malformed : r = 0 ↔ ¬ valid

/-! The reply of each export to its words.  A Boolean word `w` stands for `w = 1`, and a number
word for its value. -/

/-- The reply of `combination`. -/
def CombinationReply (k e d r : UInt64) : Prop :=
  Exact (IsCombination k ∧ IsFlag e ∧ IsFlag d)
    (∃ c, combinationWord c = k ∧ LocalPermitted c (e = 1) (d = 1)) r

def SupervisionReply (s c r : UInt64) : Prop :=
  Exact (IsFlag s ∧ IsFlag c) (StandAlone (s = 1) (c = 1)) r

def SimultaneousReply (n t a m r : UInt64) : Prop :=
  Exact (IsFlag t ∧ IsFlag a ∧ IsFlag m) (Assisted n.toNat (t = 1) (a = 1) (m = 1)) r

def BasisReply (n v p a s r : UInt64) : Prop :=
  Exact (IsFlag n ∧ IsFlag v ∧ IsFlag p ∧ IsFlag a ∧ IsFlag s)
    (Basis (n = 1) (v = 1) (p = 1) (a = 1) (s = 1)) r

def LandingReply (p a c v r : UInt64) : Prop :=
  Exact (IsFlag p ∧ IsFlag a) (LandingConditions (p = 1) (a = 1) c.toNat v.toNat) r

def ItemReply (x a i r : UInt64) : Prop :=
  Exact (IsItem x ∧ IsFlag a ∧ IsFlag i) (ItemCovered (a = 1) (i = 1)) r

def ReviewReply (v a d r : UInt64) : Prop :=
  Exact (IsFlag v ∧ IsFlag a ∧ IsFlag d) (SupervisorReview (v = 1) (a = 1) (d = 1)) r

def NightReply (i n o a r : UInt64) : Prop :=
  Exact (IsFlag i ∧ IsFlag n ∧ IsFlag o ∧ IsFlag a)
    (NightIntersection (i = 1) (n = 1) (o = 1) (a = 1)) r

def EntryReply (c e r : UInt64) : Prop :=
  Exact (IsChange c ∧ IsEntry e)
    (∃ x y, changeWord x = c ∧ entryWord y = e ∧ DailyEntry x y) r

def SubmissionReply (s p d i r : UInt64) : Prop :=
  Exact (IsFlag s ∧ IsFlag p) (Submitted (s = 1) (p = 1) d.toNat i.toNat) r

def ChangeReply (p n r : UInt64) : Prop :=
  Exact (IsFlag p ∧ IsFlag n) (ChangesNotified (p = 1) (n = 1)) r

def ApprovalReply (n d p a t r : UInt64) : Prop :=
  Exact (IsFlag n ∧ IsFlag d ∧ IsFlag p ∧ IsFlag a ∧ IsFlag t)
    (ApprovalRetained (n = 1) (d = 1) (p = 1) (a = 1) (t = 1)) r

def AnnualReply (d v f a r : UInt64) : Prop :=
  Exact (IsFlag d ∧ IsFlag v ∧ IsFlag f ∧ IsFlag a)
    (AnnualReview (d = 1) (v = 1) (f = 1) (a = 1)) r

def DirectiveReply (e c l g r : UInt64) : Prop :=
  Exact (IsFlag e ∧ IsFlag c ∧ IsFlag l ∧ IsFlag g)
    (RunwayDirective (e = 1) (c = 1) (l = 1) (g = 1)) r

def AuthorizationReply (x d f c s r : UInt64) : Prop :=
  Exact (IsFlag x ∧ IsFlag d ∧ IsFrequency f ∧ IsFlag c ∧ IsFlag s)
    (∃ q, frequencyWord q = f ∧ Authorized (x = 1) (d = 1) q (c = 1) (s = 1)) r

def AidReply (k p t d s w r : UInt64) : Prop :=
  Exact (IsAid k ∧ IsFlag p ∧ IsFlag t ∧ IsFlag d ∧ IsFlag s ∧ IsFlag w)
    (AidUse (p = 1) (t = 1) (d = 1) (s = 1) (w = 1)) r

def ExceptionReply (a q c n d v r : UInt64) : Prop :=
  Exact (IsFlag a ∧ IsFlag q ∧ IsFlag c ∧ IsFlag n ∧ IsFlag d ∧ IsFlag v)
    (ExceptionApproved (a = 1) (q = 1) (c = 1) (n = 1) (d = 1) (v = 1)) r

def CoordinatorReply (t f c k d a o r : UInt64) : Prop :=
  Exact (IsFlag t ∧ IsFlag f ∧ IsFlag c ∧ IsFlag k ∧ IsFlag d ∧ IsFlag a ∧ IsFlag o)
    (CoordinatorAuthority (t = 1) (f = 1) (c = 1) (k = 1) (d = 1) (a = 1) (o = 1)) r

def PerformanceReply (t n p r : UInt64) : Prop :=
  Exact (IsFlag t ∧ IsFlag n ∧ IsFlag p) (CoordinatorPerformance (t = 1) (n = 1) (p = 1)) r

def DiagramReply (i d g c r : UInt64) : Prop :=
  Exact (IsFlag i ∧ IsFlag d ∧ IsFlag g ∧ IsFlag c)
    (DiagramReview (i = 1) (d = 1) (g = 1) (c = 1)) r

def ExitReply (b d r : UInt64) : Prop :=
  Exact (IsFlag b ∧ IsFlag d) (ExitDirective (b = 1) (d = 1)) r

/-! ## Decisions of the predicates, for tests -/

instance (c : Combination) (e d : Prop) [Decidable e] [Decidable d] :
    Decidable (LocalPermitted c e d) := by unfold LocalPermitted; infer_instance
instance (s c : Prop) [Decidable s] [Decidable c] : Decidable (StandAlone s c) := by
  unfold StandAlone; infer_instance
instance (n : Nat) (t a m : Prop) [Decidable t] [Decidable a] [Decidable m] :
    Decidable (Assisted n t a m) := by unfold Assisted; infer_instance
instance (n v p a s : Prop) [Decidable n] [Decidable v] [Decidable p] [Decidable a]
    [Decidable s] : Decidable (Basis n v p a s) := by unfold Basis; infer_instance
instance (p a : Prop) (c v : Nat) [Decidable p] [Decidable a] :
    Decidable (LandingConditions p a c v) := by unfold LandingConditions; infer_instance
instance (a i : Prop) [Decidable a] [Decidable i] : Decidable (ItemCovered a i) := by
  unfold ItemCovered; infer_instance
instance (v a d : Prop) [Decidable v] [Decidable a] [Decidable d] :
    Decidable (SupervisorReview v a d) := by unfold SupervisorReview; infer_instance
instance (i n o a : Prop) [Decidable i] [Decidable n] [Decidable o] [Decidable a] :
    Decidable (NightIntersection i n o a) := by unfold NightIntersection; infer_instance
instance (c : Change) (e : Entry) : Decidable (DailyEntry c e) := by
  unfold DailyEntry; infer_instance
instance (s p : Prop) (d i : Nat) [Decidable s] [Decidable p] :
    Decidable (Submitted s p d i) := by unfold Submitted; infer_instance
instance (p n : Prop) [Decidable p] [Decidable n] : Decidable (ChangesNotified p n) := by
  unfold ChangesNotified; infer_instance
instance (n d p a t : Prop) [Decidable n] [Decidable d] [Decidable p] [Decidable a]
    [Decidable t] : Decidable (ApprovalRetained n d p a t) := by
  unfold ApprovalRetained; infer_instance
instance (d v f a : Prop) [Decidable d] [Decidable v] [Decidable f] [Decidable a] :
    Decidable (AnnualReview d v f a) := by unfold AnnualReview; infer_instance
instance (e c l g : Prop) [Decidable e] [Decidable c] [Decidable l] [Decidable g] :
    Decidable (RunwayDirective e c l g) := by unfold RunwayDirective; infer_instance
instance (x d : Prop) (f : Frequency) (c s : Prop) [Decidable x] [Decidable d] [Decidable c]
    [Decidable s] : Decidable (Authorized x d f c s) := by unfold Authorized; infer_instance
instance (p t d s w : Prop) [Decidable p] [Decidable t] [Decidable d] [Decidable s]
    [Decidable w] : Decidable (AidUse p t d s w) := by unfold AidUse; infer_instance
instance (a q c n d v : Prop) [Decidable a] [Decidable q] [Decidable c] [Decidable n]
    [Decidable d] [Decidable v] : Decidable (ExceptionApproved a q c n d v) := by
  unfold ExceptionApproved; infer_instance
instance (t f c k d a o : Prop) [Decidable t] [Decidable f] [Decidable c] [Decidable k]
    [Decidable d] [Decidable a] [Decidable o] :
    Decidable (CoordinatorAuthority t f c k d a o) := by unfold CoordinatorAuthority; infer_instance
instance (t n p : Prop) [Decidable t] [Decidable n] [Decidable p] :
    Decidable (CoordinatorPerformance t n p) := by unfold CoordinatorPerformance; infer_instance
instance (i d g c : Prop) [Decidable i] [Decidable d] [Decidable g] [Decidable c] :
    Decidable (DiagramReview i d g c) := by unfold DiagramReview; infer_instance
instance (b d : Prop) [Decidable b] [Decidable d] : Decidable (ExitDirective b d) := by
  unfold ExitDirective; infer_instance

end Demos.ATC.RunwayUse
