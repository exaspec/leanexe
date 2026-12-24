module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Instruction

/-! JO 7110.65BB.  The host identifies the addressed movement, runway, intersection, and applicable phases.  A finding about an instruction never substitutes for the physical and authority checks.  The civil procedures assume no waiver.  The host supplies the meaning, order, and timing of the words and the applicability of any agreement. -/

/-- 3-1-3(a,b).  Approval before a ground authorization on an active runway and the specific verbal
    crossing instruction to the other controller. -/
def Authority (approved matchedPoint crossing verbal startsCross matchedRunway : Prop) : Prop :=
  approved ∧ matchedPoint ∧ (crossing → verbal ∧ startsCross ∧ matchedRunway)

/-- 3-1-3(c).  Advice of completion from ground to local. -/
def Completion (verbal visual directive : Prop) : Prop :=
  verbal ∨ (visual ∧ directive)

/-- 3-1-3(d).  Civil noncrossing use of an active runway. -/
def Frequency (directLocal ground coordinated directed : Prop) : Prop :=
  directLocal ∨ (ground ∧ coordinated ∧ directed)

/-- 3-1-3(e).  Use of a runway not previously designated active. -/
def Activation (alreadyActive coordinated : Prop) : Prop :=
  ¬alreadyActive → coordinated

/-- 3-1-4.  Identification, applicable location information and method on a required exchange.  Method 1
    verbal, 2 flight progress strip, 3 other writing, 4 automated display. -/
def Exchange (identified locations intersection : Prop) (method : Nat) : Prop :=
  identified ∧ locations ∧ (intersection → method = 1 ∨ method = 2)

/-- 3-7-1.  Specific movement approval or disapproval, unless an agreement applies. -/
def Method (agreement specific radio light : Prop) : Prop :=
  agreement ∨ (specific ∧ (radio ∨ light))

/-- 3-7-1(a), 3-7-2(d).  An instruction to follow traffic.  A required crossing needs its own clearance
    or a hold short instruction. -/
def Follow (observed complying unambiguous crossing clearance held : Prop) : Prop :=
  observed ∧ complying ∧ unambiguous ∧ (crossing → clearance ∨ held)

/-- 3-7-1(a).  Exclude dependence on either protected movement. -/
def Condition (arrivalMovement departureRoll : Prop) : Prop :=
  ¬arrivalMovement ∧ ¬departureRoll

/-- 3-7-1(b).  Airfield checks and other operations on a runway or taxiway. -/
def Checks (specific unrestricted holdRequired holdGiven : Prop) : Prop :=
  specific ∧ ¬unrestricted ∧ (holdRequired → holdGiven)

/-- 3-7-1(b,c).  Proposed movement prefix.  Codes 1 taxi, 2 proceed, 3 hold, 4 cleared, 5 nonspecific
    proceed as requested.  The caller checks that the prefix fits the intended instruction. -/
def PrefixType (aircraft runway : Prop) (wordCode : Nat) (appropriate : Prop) : Prop :=
  appropriate ∧ ((aircraft ∧ wordCode = 1) ∨ wordCode = 2 ∨ wordCode = 3 ∨ (¬aircraft ∧ ¬runway ∧
    wordCode = 5))

/-- 3-7-1(d).  An applicable military directive can exempt the military duty.  A pilot request still
    requires the measured distance. -/
def LengthDue (requested military applicableDirective givenLength : Prop) : Prop :=
  requested ∨ (military ∧ ¬applicableDirective) → givenLength

/-- 3-7-1(d).  Floor the measured remaining length in feet to a multiple of fifty.  A declared distance
    is not a substitute. -/
def Distance (measured announced : Nat) (actualMeasurement : Prop) : Prop :=
  actualMeasurement ∧ announced = measured / 50 * 50

/-- 3-7-1(e).  Use of the full length description. -/
def FullLength (temporary permanent published : Prop) : Prop :=
  ¬temporary ∧ (permanent → published)

/-- 3-7-2(a,b).  Assignment and route for an aircraft or vehicle.  The caller identifies the permitted
    omission of a connecting taxiway at the approach end. -/
def Route (aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies : Prop) :
    Prop :=
  (aircraftToRunway → runwayFirst ∧ assignmentConfirmed) ∧ specific ∧ (omitted → aircraftToRunway ∧
    exceptionApplies)

/-- 3-7-2(a,b).  Required hold and extent of the route issued. -/
def Limit (runway toPoint fullRoute thenHold instructed : Prop) : Prop :=
  instructed ∧ (toPoint ∨ (¬runway ∧ fullRoute ∧ thenHold))

/-- 3-7-2(a).  Location in the crossing instruction and continuation of the route. -/
def AfterCrossing (specificPoint previouslyIssued issuedAfter : Prop) : Prop :=
  specificPoint ∧ (previouslyIssued ∨ issuedAfter)

/-- 3-7-2(i).  Each trigger independently requires progressive instruction. -/
def Progressive (requested conditions reducedVisibility provided : Prop) : Prop :=
  requested ∨ conditions ∨ reducedVisibility → provided

/-- 3-7-2(j).  Check an instruction to expedite, with required traffic information. -/
def Urgency (withoutDelay trafficNeeded trafficGiven : Prop) : Prop :=
  withoutDelay ∧ (trafficNeeded → trafficGiven)

/-- 3-7-2(k).  Check the runway and area in a required approach or departure hold. -/
def ApproachHold (hold namedRunway namedArea : Prop) : Prop :=
  hold ∧ namedRunway ∧ namedArea

/-- 3-7-3(a).  Avoid requiring excess taxi power from a super or heavy aircraft. -/
def Power (heavy excess : Prop) : Prop :=
  ¬(heavy ∧ excess)

/-- 3-7-3(b).  Avoid proximity to taxiing or hover-taxi helicopters for small aircraft or helicopters. -/
def Wash (susceptible close taxiing : Prop) : Prop :=
  ¬(susceptible ∧ close ∧ taxiing)

/-- 3-7-4.  Clear of a runway by a specific hold instruction with necessary traffic information. -/
def Proximity (holdRunway holdPoint trafficNeeded trafficGiven : Prop) : Prop :=
  (holdRunway ∨ holdPoint) ∧ (trafficNeeded → trafficGiven)

end Demos.ATC.Instruction
