module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Fleet

/-! Aircraft rescue and firefighting under Part 139.  Each check concerns one stated alternative
or duty.  The caller supplies applicability, the measured inventory, a designated set of distinct
vehicles for one alternative, and evidence for each qualification of each vehicle.  The checks on
quantities use the specified units without rounding.  A witness for one alternative establishes
that alternative only.  The caller checks all required vehicles and provides the applicable
authorization for departures from the regular requirements.  These findings describe airport
capability and do not authorize a movement. -/

/-- 139.5.  Timestamps in seconds on a common time axis for one air carrier takeoff or landing.  The
    included interval extends 15 minutes on both sides.  Check all covered operations. -/
def CarrierPeriod (movement sample : Nat) : Prop :=
  movement - 900 ≤ sample ∧ sample ≤ movement + 900

/-- 139.315(b).  A through E are groups 1 through 5.  Length is in thousandths of a foot. -/
def LengthGroup (feet group : Nat) : Prop :=
  (group = 1 ↔ feet < 90000) ∧ (group = 2 ↔ 90000 ≤ feet ∧ feet < 126000) ∧ (group = 3 ↔ 126000 ≤ feet ∧
    feet < 159000) ∧ (group = 4 ↔ 159000 ≤ feet ∧ feet < 200000) ∧ (group = 5 ↔ 200000 ≤ feet)

/-- 139.5 and 139.315(c).  Scheduled departures in the busiest three consecutive calendar months of the
    immediately preceding 12, divided by the number of days in those months.  Test whether the average
    reaches five. -/
def Average (departures days : Nat) : Prop :=
  5 ≤ departures / days

/-- 139.315(c–d), Order 5280.5D, 4.16.1.  The caller identifies the longest group serving the airport.
    Frequent means that group meets the average test.  Check its ordinary index before any authorized
    alternative or temporary reduction. -/
def Ordinary (group : Nat) (frequent : Prop) (index : Nat) : Prop :=
  (frequent → index = group) ∧ (¬frequent → index = max 1 (group - 1))

/-- 139.315(e).  Class III alternative, including the items in the Airport Certification Manual.
    Training covers both responding services and both subjects. -/
def ClassThree (comparable authorized manual agreements alerts equipment familiarization communications :
    Prop) : Prop :=
  comparable ∧ authorized ∧ manual ∧ agreements ∧ alerts ∧ equipment ∧ familiarization ∧ communications

/-- 139.317(a).  One vehicle.  The first agent amount is for one of the listed agents in (a)(1).  The
    alternative uses potassium-based dry chemical, the matching foam and water amount, and simultaneous
    application. -/
def GroupA (primary potassium : Nat) (matching : Prop) (total : Nat) (simultaneous : Prop) : Prop :=
  500 ≤ primary ∨ (450 ≤ potassium ∧ matching ∧ 100 ≤ total ∧ simultaneous)

/-- 139.317(b)(1).  One vehicle.  The primary agent is one of the listed alternatives in (a)(1).  Amounts
    are in pounds and gallons. -/
def GroupB (primary water : Nat) (matching : Prop) : Prop :=
  500 ≤ primary ∧ 1500 ≤ water ∧ matching

/-- 139.317(a–e).  One proposed complement with the first vehicle qualifying under (a) or (b)(1), and
    each required additional vehicle contributing water with a matching foam quantity.  Water is the sum
    in gallons over the selected vehicles. -/
def Complement (index vehicles : Nat) (firstA firstB second third : Prop) (water : Nat) : Prop :=
  (index = 1 → vehicles = 1 ∧ firstA) ∧ (index = 2 → (vehicles = 1 ∧ firstB) ∨ (vehicles = 2 ∧ firstA ∧
    second ∧ 1500 ≤ water)) ∧ (index = 3 → ((vehicles = 2 ∧ firstB ∧ second) ∨ (vehicles = 3 ∧ firstA ∧
    second ∧ third)) ∧ 3000 ≤ water) ∧ (index = 4 → vehicles = 3 ∧ firstA ∧ second ∧ third ∧ 4000 ≤
    water) ∧ (index = 5 → vehicles = 3 ∧ firstA ∧ second ∧ third ∧ 6000 ≤ water)

/-- 139.317(f).  Index B through E.  Water capacity and minimum-rated tank capacity are in gallons,
    turret rate in gallons per minute.  The caller checks each required vehicle. -/
def Turret (capacity rated : Nat) (fitted : Prop) (rate : Nat) : Prop :=
  (500 ≤ capacity → fitted) ∧ (500 ≤ rated ∧ rated < 2000 → fitted ∧ 500 ≤ rate ∧ rate ≤ 1000) ∧ (2000 ≤
    rated → fitted ∧ 600 ≤ rate ∧ rate ≤ 1200)

/-- 139.317(g).  Vehicle required to carry a listed agent.  Inputs give hand line and turret rates, in
    pounds per second, for installed equipment. -/
def AgentRate (hand turretRate : Nat) : Prop :=
  5 ≤ hand ∨ 16 ≤ turretRate

/-- 139.317(h).  Substitution for the listed agent. -/
def Substitution (authorized equivalent : Prop) : Prop :=
  authorized ∧ equivalent

/-- 139.317(i).  Each vehicle required to carry AFFF.  Capacity is the amount of water in gallons that
    the foam can mix with at the proper concentration.  The requirement concerns assigned water,
    independent of any excess load. -/
def Foam (requiredWater capacity : Nat) : Prop :=
  requiredWater * 2 ≤ capacity

/-- 139.319(e).  Check each required vehicle.  CTAF applies with no operating tower. -/
def Communications (otherVehicles towerPresent towerContact towerOperating advisory stations : Prop) :
    Prop :=
  otherVehicles ∧ (towerPresent → towerContact) ∧ (¬towerOperating ∨ ¬towerPresent → advisory) ∧ stations

/-- 139.319(f).  Check each required vehicle.  The beacon flashes or rotates. -/
def Identification (beacon contrast daytime nighttime : Prop) : Prop :=
  beacon ∧ contrast ∧ daytime ∧ nighttime

/-- 139.319(g)(1–2).  The location test concerns prolonged temperatures below 33 degrees Fahrenheit. -/
def Readiness (capable freezing protectedEquipment : Prop) : Prop :=
  capable ∧ (freezing → protectedEquipment)

/-- FAA CertAlert 24-11.  Initial F3 transition evidence for each index vehicle.  The caller supplies the
    checks on the initial input test and on the required outputs.  The reference input test must follow
    output verification. -/
def Transition (initialInput requiredOutputs referenceAfter : Prop) : Prop :=
  initialInput ∧ requiredOutputs ∧ referenceAfter

/-- FAA CertAlert 24-11.  Percentage in basis points for one required turret at the output test. -/
def OutputTest (basisPoints : Nat) : Prop :=
  280 ≤ basisPoints ∧ basisPoints ≤ 350

/-- FAA CertAlert 24-11.  Test whether input-based testing alone remains available after verification.
    Both change indicators measure change since that verification. -/
def AgentChange (verified formulation pressureAdjustment : Prop) : Prop :=
  verified ∧ ¬formulation ∧ ¬pressureAdjustment

/-- 139.319(j).  Each responding vehicle has access to the named guidebook or similar guidance. -/
def Guidance (onBoard directLink : Prop) : Prop :=
  onBoard ∨ directLink

/-- 139.319(k).  Each designated emergency access road. -/
def Roads (maintained supportsVehicles allWeather : Prop) : Prop :=
  maintained ∧ supportsVehicles ∧ allWeather

end Demos.ATC.Fleet
