module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Service

/-! JO 7110.65BB.  Area keys name physical regions for one airport and time interval.
The caller covers all ground and airborne conflicts, including interference from nearby traffic.
Only a complete inventory and a complete assessment justify a positive result.
The caller supplies operational judgments and applicable local instructions.  Separate checks
apply to the authority for a movement, timing, and any other restriction. -/

def DisjointAreas (areas effects : List UInt64) : Prop :=
  ∀ x ∈ areas, x ∉ effects

/-- 10-1-6(a).  One pair of protected and affected areas.  A prior conflict persists. -/
def Avoid (prior : Prop) (area affected : Nat) : Prop :=
  prior ∧ area ≠ affected

/-- 10-1-6(a).  Include airport routes to and from an emergency off the airport. -/
def Emergency (onAirport routeNeeded protectedArea : Prop) : Prop :=
  (onAirport ∨ routeNeeded) → protectedArea

/-- 10-1-6(b).  Workload qualification on monitoring emergency vehicles. -/
def Monitoring (permitted observed : Prop) : Prop :=
  permitted → observed

/-- 10-1-6(b).  Necessary assistance with available information. -/
def Assist (needed available provided : Prop) : Prop :=
  needed ∧ available → provided

/-- 3-1-1.  The source for each component is observation or knowledge. -/
def Basis (trafficKnown airportKnown : Prop) : Prop :=
  trafficKnown ∧ airportKnown

/-- 3-1-2.  Eligibility for preventive control and any intervention.  The caller checks the applicable
    agreement or military equivalent. -/
def Preventive (agreement intervened corrective : Prop) : Prop :=
  agreement ∧ (intervened → corrective)

/-- 3-1-6.  Describe ground objects so pilots can recognize them.  Give an understandable relative
    position or use the applicable radar advisory format with a certified display. -/
def Traffic (groundObject recognizable clearPosition radarFormat displayUsed : Prop) : Prop :=
  (groundObject → recognizable) ∧ ((radarFormat ∧ displayUsed) ∨ (¬radarFormat ∧ clearPosition))

/-- 3-1-10.  Notice of observed abnormal conditions. -/
def Abnormal (observed requested necessary informed : Prop) : Prop :=
  observed ∧ (requested ∨ necessary) → informed

/-- 3-1-11(a).  Class C or D speed request.  A minimum speed above 250 knots must be communicated by the
    pilot to permit such approval. -/
def Speed (trafficPermits : Prop) (knots : Nat) (higherMinimum approved : Prop) : Prop :=
  (trafficPermits ∧ (knots ≤ 250 ∨ higherMinimum) → approved) ∧ (approved → knots ≤ 250 ∨ higherMinimum)

/-- 3-1-11(b).  An unusual maneuver requested by ATC or approved by ATC.  The aerobatic exception applies
    only to a pilot request. -/
def Maneuver (essential pilotRequest aerobatic agreement noHarm noReduction : Prop) : Prop :=
  essential ∨ (pilotRequest ∧ aerobatic ∧ agreement ∧ noHarm ∧ noReduction)

/-- 3-1-11(a).  Response to a request to cross a Class C or D surface area. -/
def Crossing (trafficPermits approved : Prop) : Prop :=
  trafficPermits → approved

/-- 3-1-13.  Class D entry, including a standby response identifying the aircraft.  A remain-outside
    instruction must have ended before entry. -/
def Contact (twoWay standby identified outside : Prop) : Prop :=
  (twoWay ∨ (standby ∧ identified)) ∧ ¬outside

/-- 3-1-13.  Controller action when immediate service is unavailable. -/
def Outside (serviceAvailable toldOutside : Prop) : Prop :=
  ¬serviceAvailable → toldOutside

/-- 3-1-14.  Apply the feasibility test to taxi stops and rolling departures separately. -/
def Ash (present feasible departure requiredStop rolling : Prop) : Prop :=
  present ∧ feasible → (departure → rolling) ∧ (¬departure → ¬requiredStop)

/-- 3-1-15.  The pilot in command has requested return under the tarmac rule.  The host supplies
    facility-specific disruption evidence. -/
def Tarmac (provided firstPractical disruption unableAdvised : Prop) : Prop :=
  (provided ∧ firstPractical) ∨ (disruption ∧ unableAdvised)

end Demos.ATC.Service
