module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Lahso

/-! Selected requirements in JO 7110.118C and JO 7110.65BB Change 3.  The caller supplies the
applicable approved configuration, independent traffic evidence, and pilot responses. -/

/-- JO 7110.118C, Table 1.  Row zero represents a type with no group.
Group 10 requires an aircraft-specific distance from Flight Standards. -/
def table : List (List Nat) :=
  [[], [2500, 2550, 2600, 2650, 2700, 2750, 2800, 2850],
   [3000, 3050, 3100, 3150, 3200, 3250, 3300, 3500],
   [3500, 3550, 3600, 3650, 3700, 3750, 3800, 3850],
   [4000, 4050, 4100, 4150, 4200, 4250, 4300, 4350],
   [4500, 4550, 4600, 4650, 4700, 4750, 4800, 4850],
   [5000, 5100, 5200, 5300, 5400, 5500, 5600, 5700],
   [6000, 6100, 6200, 6300, 6400, 6500, 6600, 6700],
   [7000, 7100, 7200, 7300, 7400, 7500, 7600, 7700],
   [8000, 8100, 8200, 8300, 8400, 8500, 8600, 8700]]

def minimum (g b : Nat) : Nat := (table.getD g []).getD b 0

def need (g e specific : Nat) : Nat :=
  if g = 10 then specific else minimum g (min 7 (e / 1000))

/-- 10(a,b) and 14.  A published LDA caps the measured distance.  All lengths are feet. -/
def LengthTest (g e specific measured : Nat) (published : Prop) (lda : Nat) : Prop :=
  g ≠ 0 ∧ (g = 10 → 8000 < specific) ∧
    let required := max 2500 (need g e specific)
    required ≤ measured ∧ (published → required ≤ min measured lda)

/-- 10(c).  Letter of authorization for distances above 8000 feet. -/
def LongDistance (g e specific : Nat) (letter : Prop) : Prop :=
  8000 < need g e specific → letter

/-- 9(b), 17(b), 18.  Reviewed authorization of the configuration and operator. -/
def Configuration (approved listed agreement eligible adverse : Prop) : Prop :=
  approved ∧ listed ∧ agreement ∧ eligible ∧ ¬adverse

/-- 10(d).  Full-length runway distance in an air-carrier operation. -/
def Geometry (departure : Prop) (distance : Nat) (procedure : Prop) : Prop :=
  (departure ∧ distance < 2000) ∨ (¬departure ∧ 3000 < distance) ∨ procedure

/-- 11(a)(1–2).  The caller supplies reports for the available landing distance. -/
def Condition (dry clean belowGood : Prop) : Prop :=
  dry ∧ clean ∧ ¬belowGood

/-- 11(a)(3).  Magnitude of the along-runway component in tenths of a knot. -/
def Wind (tail : Prop) (tenths : Nat) : Prop :=
  tail → tenths < 30

/-- 11(a)(4).  Seconds since the latest report or indication and the current ATIS. -/
def Resume (reported : Prop) (elapsed : Nat) (broadcast removed : Prop) : Prop :=
  reported → 1200 ≤ elapsed ∧ (broadcast → removed)

/-- 11(c)(1–2).  Operating PAPI or VASI for the visual alternative. -/
def Guidance (carrier night electronic visual : Prop) : Prop :=
  carrier → (electronic ∨ visual) ∧ (night → visual)

/-- 11(b,c).  Feet AGL and thousandths of a mile.  Approved procedure minima where applicable. -/
def Weather (carrier visual special : Prop) (ceiling visibility ceilingMin visibilityMin : Nat) : Prop :=
  (¬carrier → 1000 ≤ ceiling ∧ 3000 ≤ visibility) ∧
    (carrier ∧ special → ceilingMin ≤ ceiling ∧ visibilityMin ≤ visibility) ∧
    (carrier ∧ ¬special ∧ visual → 1000 ≤ ceiling ∧ 3000 ≤ visibility) ∧
    (carrier ∧ ¬special ∧ ¬visual → 1500 ≤ ceiling ∧ 5000 ≤ visibility)

/-- 12.  Markings, signs, and the one-sign exception while awaiting repair. -/
def Point (points : Nat) (markings bothInstalled : Prop) (working : Nat) (lights : Prop) : Prop :=
  points = 1 ∧ markings ∧ bothInstalled ∧ (working = 2 ∨ working = 1 ∧ lights)

/-- 13(b,d).  Test for an operation that requires illuminated hold-short lights. -/
def Bar (carrier night signOut on : Prop) (failed : Nat) : Prop :=
  carrier ∨ night ∨ signOut → on ∧ failed ≤ 1

/-- 13(c).  A generic announcement covers all points.  A specific one covers those named. -/
def Broadcast (mode : Nat) (named on : Prop) : Prop :=
  mode = 1 ∨ (mode = 2 ∧ named) → on

/-- 14(a), 15(a).  The pilot reports student or experimental status. -/
def Crew (student experimental helicopter requested : Prop) : Prop :=
  ¬student ∧ ¬experimental ∧ (helicopter → requested)

/-- 16(a–c).  Without ATIS a previous notice suffices in closed traffic. -/
def Announcement (atis announced closed previous timely : Prop) : Prop :=
  (atis → announced) ∧ (¬atis → timely ∨ closed ∧ previous)

/-- 3-10-4(b)(1).  The lighter aircraft receives the restriction where applicable. -/
def Lesser (simultaneous known noLoss lighter : Prop) : Prop :=
  simultaneous ∧ known ∧ noLoss → lighter

/-- 3-10-4(b).  Both pilots must have time to choose another action. -/
def Traffic (directed first second ackFirst ackSecond time byClearance : Prop) : Prop :=
  directed ∧ first ∧ second ∧ ackFirst ∧ ackSecond ∧ time ∧ byClearance

/-- 17(a).  An intended movement beyond the point must be a crossing. -/
def Crossing (cross beyond informed acknowledged : Prop) : Prop :=
  beyond ∧ cross ∧ informed ∧ acknowledged

end Demos.ATC.Lahso
