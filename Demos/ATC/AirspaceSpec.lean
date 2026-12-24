module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Airspace

/-! Selected airport operating rules from 14 CFR 91.126–131.  The caller selects all applicable
    provisions, including incorporated provisions, and supplies evidence for any exception.
    Each result concerns one test.  A communications or airspace clearance finding grants no
    runway authority.  For 91.131(a)(3), use Pattern for applicable training procedures.
    The caller supplies the required procedures, equipment assessments, qualifications,
    jurisdiction, flight phase, and condition of each instrument. -/

/-- 14 CFR 91.129(c)(1), 91.130(c)(1).  Class D or C arrival or through flight.  The host supplies any
    applicable deviation. -/
def Inbound (prior maintained : Prop) : Prop :=
  prior ∧ maintained

/-- 91.129(c)(2), 91.130(c)(2).  Primary or towered satellite departure versus other satellite. -/
def Outbound (primary operatingTower withTower asInstructed withFacility asSoon : Prop) : Prop :=
  ((primary ∨ operatingTower) → withTower ∧ asInstructed) ∧ (¬primary ∧ ¬operatingTower → withFacility ∧
    asSoon)

/-- 91.126(d), 91.127(c).  Applicable normal tower rule.  Height in feet AGL at the four-mile boundary.
    Check communications failure separately. -/
def TowerContact (operation tower : Prop) (height : Nat) (prior maintained otherInstruction : Prop) :
    Prop :=
  operation ∧ tower ∧ ¬otherInstruction → maintained ∧ (height ≤ 2500 → prior)

/-- 91.129(d)(2).  VFR in-flight radio failure.  Test permission to continue and land under this
    provision. -/
def Lost (flight vfr weather visual clearance : Prop) : Prop :=
  flight ∧ vfr ∧ weather ∧ visual ∧ clearance

/-- 91.129(d)(1), 91.185(a,b).  IFR communication failure in flight.  The host supplies paragraph (c)
    compliance in instrument conditions. -/
def Instrument (otherwiseAuthorized visualConditions continuedVFR soon otherCompliance : Prop) : Prop :=
  ¬otherwiseAuthorized → (visualConditions → continuedVFR ∧ soon) ∧ (¬visualConditions → otherCompliance)

/-- 91.126(b).  Airport without operating tower.  Powered fixed-wing turns or other powered aircraft
    avoiding the flow. -/
def Untowered (fixed rightIndicated allRight allLeft avoids : Prop) : Prop :=
  (fixed → ((rightIndicated → allRight) ∧ (¬rightIndicated → allLeft))) ∧ (¬fixed → avoids)

/-- 91.126(c).  Civil turbojet.  Final certified setting for the applicable conditions. -/
def Flaps (training certification safety minimumSetting : Prop) : Prop :=
  ¬training ∧ ¬certification ∧ ¬safety → minimumSetting

/-- 91.127(b), 91.130(b).  Compliance where a traffic pattern is prescribed for these operations.  Host
    supplies applicable exceptions. -/
def Pattern (applicable prescribed follows : Prop) : Prop :=
  applicable ∧ prescribed → follows

/-- 91.129(e)(1).  Large or turbine-powered airplane.  Altitude in feet above airport elevation. -/
def AirplaneEntry (clouds : Prop) (height : Nat) (maintainedUntilSafe : Prop) : Prop :=
  ¬clouds → 1500 ≤ height ∧ maintainedUntilSafe

/-- 91.129(e)(2,4).  Large or turbine-powered airplane with vertical guidance.  Required segment ends at
    DA or DH. -/
def Glide (served equipped closer fromFix fromIntercept onlyBracketing : Prop) : Prop :=
  served ∧ equipped → onlyBracketing ∨ ((closer → fromIntercept) ∧ (¬closer → fromFix))

/-- 91.129(e)(3,4).  Airplane on a runway served by a visual approach slope indicator. -/
def Slope (maintained onlyBracketing : Prop) : Prop :=
  maintained ∨ onlyBracketing

/-- 91.129(f).  Airplane or helicopter.  Exclude Part 97 circling or contrary ATC requirement. -/
def Approach (airplane circling otherRequired left avoids : Prop) : Prop :=
  ¬circling ∧ ¬otherRequired → ((airplane → left) ∧ (¬airplane → avoids))

/-- 91.129(g).  Compliance with established procedures and climb to 1500 feet above the surface as
    rapidly as practicable for a large or turbine-powered airplane. -/
def Climb (procedures covered otherProcedure clouds climbed : Prop) : Prop :=
  procedures ∧ (covered ∧ ¬otherProcedure ∧ ¬clouds → climbed)

/-- 91.129(h).  Large or turbine-powered airplane under a formal runway use program.  A pilot request and
    an ATC assignment differ. -/
def Noise (assigned used safetyRequest reassigned usedNew : Prop) : Prop :=
  assigned → used ∨ (safetyRequest ∧ reassigned ∧ usedNew)

/-- 91.129(b).  ATC authorization covering the specific deviation, flight, and period. -/
def Deviation (jurisdiction authorized covers effective : Prop) : Prop :=
  jurisdiction ∧ authorized ∧ covers ∧ effective

/-- 91.131(a)(1).  Clearance for operation in the area, received before operation. -/
def Bravo (jurisdiction areaClearance received prior : Prop) : Prop :=
  jurisdiction ∧ areaClearance ∧ received ∧ prior

/-- 91.131(a)(2).  Unless otherwise authorized, a large turbine airplane to or from a primary airport
    within the lateral limits must stay at or above the designated floors. -/
def FloorRule (large turbine primary withinLimits otherAuthorization aboveOrAt : Prop) : Prop :=
  large ∧ turbine ∧ primary ∧ withinLimits ∧ ¬otherAuthorization → aboveOrAt

/-- 91.131(b).  Civil aircraft in Class B.  Alternate qualifications include the applicable Part 61
    requirements.  The listed-airport restriction applies at takeoff and landing. -/
def Pilot (listed takeoffOrLanding privateOrHigher recreational sport student : Prop) : Prop :=
  (privateOrHigher ∨ recreational ∨ sport ∨ student) ∧ (listed ∧ takeoffOrLanding → privateOrHigher)

/-- 91.131(c)(1).  Class B IFR navigation equipment, unless ATC authorizes otherwise. -/
def Navigation (ifr authorized vor tacan suitableRnav : Prop) : Prop :=
  ifr ∧ ¬authorized → vor ∨ tacan ∨ suitableRnav

/-- 91.131(c)(2).  Class B radio capability for the frequencies of the area. -/
def Radio (authorized operable twoWay frequencies : Prop) : Prop :=
  ¬authorized → operable ∧ twoWay ∧ frequencies

/-- 91.130(d), 91.131(d).  For each equipment requirement after January 1, 2020, use the applicable
    provision of 91.215 or 91.225, including its exceptions.  The Class C authorization applies only to
    the Class C requirement. -/
def Surveillance (classC areaAuthorization complies : Prop) : Prop :=
  ¬(classC ∧ areaAuthorization) → complies

end Demos.ATC.Airspace
