module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Special

/-! Selected operations under JO 7110.65BB Change 3, 3-11 and 3-12.  The caller supplies\nthe site and traffic classification, observation bounds, and applicability of instructions. -/

/-- 3-11-1(a–c).  Modes 1, 2, and 3 denote surface taxi, hover taxi, and air taxi. -/
def Taxi (mode : Nat) (wheeled required groundTerms hoverTerms airTerms route destination avoidance
    heightNeeded limitGiven : Prop) : Prop :=
  (mode = 1 → wheeled ∧ groundTerms) ∧
    (mode = 2 → required ∧ hoverTerms) ∧
    (mode = 3 → required ∧ airTerms ∧ route ∧ destination ∧ avoidance ∧
      (heightNeeded → limitGiven))

/-- 3-11-1(d).  The caller identifies a small aircraft or helicopter and the nearby helicopter. -/
def Proximity (small helicopter taxiing hover close : Prop) : Prop :=
  small ∨ helicopter → taxiing ∨ hover → ¬close

/-- 3-11-2(a,b), 3-11-6(a,b).  Ordinary active-runway operations use runway rules. -/
def Permission (movement authorized airport active diverse requested reasonable clearance ownRisk caution
    : Prop) : Prop :=
  (movement ∧ authorized ∧ airport ∧ (¬active ∨ diverse) ∧ clearance ∧ ¬ownRisk ∨
    ¬(movement ∧ authorized ∧ airport) ∧ requested ∧ reasonable ∧ ownRisk ∧ ¬clearance) ∧ caution

/-- 3-11-2(c), 3-11-6(c).  Tenths of a knot.  A request must specify point and direction. -/
def Downwind (tail : Nat) (agreed requested point direction : Prop) : Prop :=
  50 < tail → agreed ∨ requested ∧ point ∧ direction

/-- 3-11-3, 3-11-4.  Test at takeoff or landing for the stated pair. -/
def Pad (landing priorArrival stopped taxiedOff departedClear : Prop) : Prop :=
  (priorArrival → taxiedOff ∨ landing ∧ stopped) ∧ (¬priorArrival → departedClear)

/-- 3-11-5.  Two takeoffs or two landings.  The host supplies the point distances in feet. -/
def Simultaneous (feet : Nat) (conflict markings instructed : Prop) : Prop :=
  (markings ∨ instructed) ∧ 200 ≤ feet ∧ ¬conflict

/-- 3-12-2 and 3-12-3(b).  Departure ahead of either a departure or an arrival. -/
def WaterDeparture (lead following feet : Nat) (airborne beyond turned landmarks : Prop) : Prop :=
  airborne ∧ (beyond ∨ turned ∨ landmarks ∧
    (lead = 1 ∧ following = 1 ∧ 1500 ≤ feet ∨
     lead ≤ 2 ∧ following ≤ 2 ∧ 3000 ≤ feet ∨ 6000 ≤ feet))

/-- 3-12-2 and 3-12-3(a).  Arrival ahead.  Distances refer to the landing threshold. -/
def WaterArrival (lead following feet : Nat) (landing landed clear day landmarks : Prop) : Prop :=
  landed ∧ (clear ∨ landing ∧ day ∧ landmarks ∧ (lead = 1 ∨ lead = 2) ∧
    (following = 1 ∧ 2000 ≤ feet ∨ following = 2 ∧ 2500 ≤ feet))

end Demos.ATC.Special
