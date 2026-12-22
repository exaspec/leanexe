module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Pilot

/-! Selected pilot and operator provisions for terminal operations.  These predicates
assume the host supplies applicability, legally controlling authorizations, the complete set of
current clearances, and evidence of receipt.  A finding for an exception concerns only the
cited provision.  No test here exercises pilot judgment or issues a controller instruction. -/

structure Request where
  aircraft : UInt64
  operation : UInt64
  location : UInt64
  sequence : UInt64

def Received (r : Request) (xs : List Request) : Prop :=
  ∃ x ∈ xs, r.aircraft = x.aircraft ∧ r.operation = x.operation ∧
    r.location = x.location ∧ r.sequence = x.sequence

/-- 14 CFR 91.129(i).  Match one reported clearance to this aircraft, operation, location and visit.  The
    host assigns stable keys and accounts for all terms of the instruction. -/
def Identifies (tail kind place visit toTail forKind atPlace onVisit : Nat) (valid : Prop) : Prop :=
  tail = toTail ∧ kind = forKind ∧ place = atPlace ∧ visit = onVisit ∧ valid

/-- 91.129(i).  Ordinary case for operation on a runway or taxiway, takeoff, or landing.  Any specific
    authorized deviation requires separate evidence. -/
def Clearance (tower applicable received appropriate : Prop) : Prop :=
  tower ∧ applicable → received ∧ appropriate

/-- 91.123(a).  Pilot in command.  Departure from an existing clearance, with an applicable amendment,
    emergency or response to a resolution advisory. -/
def Deviation (obtained differs amended emergency advisory : Prop) : Prop :=
  obtained ∧ differs → amended ∨ emergency ∨ advisory

/-- 91.123(a).  Pilot uncertain of an ATC clearance. -/
def Clarify (uncertain requested immediate : Prop) : Prop :=
  uncertain → requested ∧ immediate

/-- 91.123(b).  Operation contrary to an ATC instruction where ATC is exercised. -/
def Instruction (controlled contrary emergency : Prop) : Prop :=
  controlled ∧ contrary → emergency

/-- 91.123(c).  A clearance or instruction deviation in an emergency or in response to a resolution
    advisory. -/
def Notify (deviated emergency advisory notified asap : Prop) : Prop :=
  deviated ∧ (emergency ∨ advisory) → notified ∧ asap

/-- 91.123(d).  Emergency priority.  Submit a requested detailed report to the facility manager.  The
    host supplies elapsed seconds from the applicable origin. -/
def Priority (priorityGiven requested detailed manager : Prop) (elapsed : Nat) : Prop :=
  priorityGiven ∧ requested → detailed ∧ manager ∧ elapsed ≤ 172800

/-- 91.123(e).  Using a radar ATC clearance or instruction issued to another pilot. -/
def Radar (other uses radarPurpose authorized : Prop) : Prop :=
  other ∧ uses ∧ radarPurpose → authorized

/-- 91.123(a).  Permission to cancel IFR under this provision. -/
def CancelPlan (classA vfrWeather : Prop) : Prop :=
  ¬classA ∧ vfrWeather

/-- 91.3(b).  Scope of an emergency deviation under this provision. -/
def Immediate (inFlight emergency urgent necessary : Prop) : Prop :=
  inFlight ∧ emergency ∧ urgent ∧ necessary

/-- 91.3(c).  Report of a deviation under paragraph (b) requested by the Administrator. -/
def Written (deviated requested writtenReport sentAdministrator : Prop) : Prop :=
  deviated ∧ requested → writtenReport ∧ sentAdministrator

/-- 91.13.  Navigation or a covered use on a commercial airport surface.  The host supplies the
    judgments. -/
def Care (navigation commercialSurface careless reckless endangers : Prop) : Prop :=
  (navigation ∨ commercialSurface) → ¬((careless ∨ reckless) ∧ endangers)

/-- 91.103.  Before flight.  The weather, fuel, alternatives, and notified delay tests apply to IFR and
    to operations beyond the vicinity. -/
def Preflight (ifr beyond allInformation weather fuel alternatives delays lengths : Prop) : Prop :=
  allInformation ∧ lengths ∧ (ifr ∨ beyond → weather ∧ fuel ∧ alternatives ∧ delays)

/-- 91.103(b).  Civil aircraft takeoff and landing data for intended airports. -/
def Distance (manualRequired usedManual reliable elevation slope weight wind temperature : Prop) : Prop
    :=
  (manualRequired → usedManual) ∧ (¬manualRequired → reliable ∧ elevation ∧ slope ∧ weight ∧ wind ∧
    temperature)

/-- 121.542(a,c).  Taxi is movement under the airplane's own power.  This test covers ground operations
    involving taxi, takeoff or landing. -/
def Duties (taxi takeoff landing requiredByCarrier performed essential : Prop) : Prop :=
  (taxi ∨ takeoff ∨ landing) ∧ (requiredByCarrier ∨ performed) → essential

/-- 121.542(b,c).  Each ground activity during taxi, takeoff or landing. -/
def Distraction (taxi takeoff landing distracting interferes engaged permitted : Prop) : Prop :=
  (taxi ∨ takeoff ∨ landing) ∧ (distracting ∨ interferes) → ¬engaged ∧ ¬permitted

/-- 121.542(d).  Covered personal wireless device or laptop.  Flight time and duty station are distinct
    from the critical phase. -/
def Devices (flightTime atStation used allowed operations emergency safety employment approved : Prop) :
    Prop :=
  flightTime ∧ atStation ∧ (used ∨ allowed) → (operations ∨ emergency ∨ safety ∨ employment) ∧ approved

end Demos.ATC.Pilot
