module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Operator

/-! Personnel and traffic indicators under 14 CFR 139.303 and 139.323.  Each predicate uses
complete evidence for one applicable requirement.  The host supplies coverage and the applicable
calendar intervals.  Separate programs address the other record and vehicle requirements. -/

/-- 14 CFR 139.303(a,b).  Authorized means, personnel and resources of a covered operator. -/
def Staffing (authorized sufficient qualified resources : Prop) : Prop :=
  authorized ∧ sufficient ∧ qualified ∧ resources

/-- 139.303(c).  Covered duties.  Longest completed run of applicable calendar months with no qualifying
    training, including past gaps. -/
def Training (beforeFirst : Prop) (gap : Nat) : Prop :=
  beforeFirst ∧ gap < 12

/-- 139.303(c)(1–5).  One course, initial or recurrent.  The measures cover all required subjects in each
    category. -/
def Curriculum (familiarization areaProcedures communications manualDuties otherSubjects : Prop) : Prop
    :=
  familiarization ∧ areaProcedures ∧ communications ∧ manualDuties ∧ otherSubjects

/-- 139.303(c)(3).  Instruction in the three procedures, including the tower-out alternative. -/
def Communications (towerRadio advisoryFrequency unsafeReport : Prop) : Prop :=
  towerRadio ∧ advisoryFrequency ∧ unsafeReport

/-- 139.303(e).  Each argument covers all applicable training under the respective paragraph, including a
    determination of inapplicability. -/
def Specialties (rescue fuels inspections vehicles wildlife reporting safetySystem : Prop) : Prop :=
  rescue ∧ fuels ∧ inspections ∧ vehicles ∧ wildlife ∧ reporting ∧ safetySystem

/-- 139.303(d).  One training completion after June 9, 2004.  The caller measures consecutive calendar
    months retained from completion.  ThroughNow means uninterrupted custody through the query. -/
def TrainingRecord (dated described : Prop) (kept : Nat) (throughNow : Prop) : Prop :=
  dated ∧ described ∧ (throughNow ∨ kept ≥ 24)

/-- 139.303(f).  Use of an independent organization or designee. -/
def Delegation (authorized manualAssignment sufficientRecords : Prop) : Prop :=
  authorized ∧ manualAssignment ∧ sufficientRecords

/-- 139.323(a).  Airport wind cone.  Night means open for air carrier operations at night. -/
def MainCone (approved maintained visible night lighted : Prop) : Prop :=
  approved ∧ maintained ∧ visible ∧ (night → lighted)

/-- 139.323(a).  One runway available for air carrier use.  Visibility on final and before takeoff
    concerns the same installation. -/
def Supplement (approved maintained atEnd onFinal beforeTakeoff night lighted : Prop) : Prop :=
  approved ∧ maintained ∧ (atEnd ∨ onFinal ∧ beforeTakeoff) ∧ (night → lighted)

/-- 139.323(b).  One runway.  Airport service includes any air carrier operation without an operating
    tower. -/
def PatternMarkers (servesUntowered rightTraffic approved maintained aroundCone circle strip pattern :
    Prop) : Prop :=
  servesUntowered ∧ rightTraffic → approved ∧ maintained ∧ aroundCone ∧ circle ∧ strip ∧ pattern

end Demos.ATC.Operator
