module

public import Demos.ATC.Operator

@[expose] public section

namespace Demos.ATC.Operator

theorem staffing_exact (authorized sufficient qualified resources : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ sufficient ≤ 1 ∧ qualified ≤ 1 ∧ resources ≤ 1)
      (Staffing (authorized = 1) (sufficient = 1) (qualified = 1) (resources = 1))
      (staffing authorized sufficient qualified resources) := by
  unfold staffing Staffing
  apply Assessment.evaluate
  intro hv
  rfl

theorem training_exact (beforeFirst gap : UInt64) :
    Assessment.Reply (beforeFirst ≤ 1)
      (Training (beforeFirst = 1) gap.toNat)
      (training beforeFirst gap) := by
  unfold training Training
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem curriculum_exact (familiarization areaProcedures communications manualDuties otherSubjects :
        UInt64) :
    Assessment.Reply (familiarization ≤ 1 ∧ areaProcedures ≤ 1 ∧ communications ≤ 1 ∧ manualDuties ≤ 1 ∧
        otherSubjects ≤ 1)
      (Curriculum (familiarization = 1) (areaProcedures = 1) (communications = 1) (manualDuties = 1)
        (otherSubjects = 1))
      (curriculum familiarization areaProcedures communications manualDuties otherSubjects) := by
  unfold curriculum Curriculum
  apply Assessment.evaluate
  intro hv
  rfl

theorem communications_exact (towerRadio advisoryFrequency unsafeReport : UInt64) :
    Assessment.Reply (towerRadio ≤ 1 ∧ advisoryFrequency ≤ 1 ∧ unsafeReport ≤ 1)
      (Communications (towerRadio = 1) (advisoryFrequency = 1) (unsafeReport = 1))
      (communications towerRadio advisoryFrequency unsafeReport) := by
  unfold communications Communications
  apply Assessment.evaluate
  intro hv
  rfl

theorem specialties_exact (rescue fuels inspections vehicles wildlife reporting safetySystem : UInt64) :
    Assessment.Reply (rescue ≤ 1 ∧ fuels ≤ 1 ∧ inspections ≤ 1 ∧ vehicles ≤ 1 ∧ wildlife ≤ 1 ∧ reporting
        ≤ 1 ∧ safetySystem ≤ 1)
      (Specialties (rescue = 1) (fuels = 1) (inspections = 1) (vehicles = 1) (wildlife = 1) (reporting =
        1) (safetySystem = 1))
      (specialties rescue fuels inspections vehicles wildlife reporting safetySystem) := by
  unfold specialties Specialties
  apply Assessment.evaluate
  intro hv
  rfl

theorem trainingRecord_exact (dated described kept throughNow : UInt64) :
    Assessment.Reply (dated ≤ 1 ∧ described ≤ 1 ∧ throughNow ≤ 1)
      (TrainingRecord (dated = 1) (described = 1) kept.toNat (throughNow = 1))
      (trainingRecord dated described kept throughNow) := by
  unfold trainingRecord TrainingRecord
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem delegation_exact (authorized manualAssignment sufficientRecords : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ manualAssignment ≤ 1 ∧ sufficientRecords ≤ 1)
      (Delegation (authorized = 1) (manualAssignment = 1) (sufficientRecords = 1))
      (delegation authorized manualAssignment sufficientRecords) := by
  unfold delegation Delegation
  apply Assessment.evaluate
  intro hv
  rfl

theorem mainCone_exact (approved maintained visible night lighted : UInt64) :
    Assessment.Reply (approved ≤ 1 ∧ maintained ≤ 1 ∧ visible ≤ 1 ∧ night ≤ 1 ∧ lighted ≤ 1)
      (MainCone (approved = 1) (maintained = 1) (visible = 1) (night = 1) (lighted = 1))
      (mainCone approved maintained visible night lighted) := by
  unfold mainCone MainCone
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem supplement_exact (approved maintained atEnd onFinal beforeTakeoff night lighted : UInt64) :
    Assessment.Reply (approved ≤ 1 ∧ maintained ≤ 1 ∧ atEnd ≤ 1 ∧ onFinal ≤ 1 ∧ beforeTakeoff ≤ 1 ∧ night
        ≤ 1 ∧ lighted ≤ 1)
      (Supplement (approved = 1) (maintained = 1) (atEnd = 1) (onFinal = 1) (beforeTakeoff = 1) (night =
        1) (lighted = 1))
      (supplement approved maintained atEnd onFinal beforeTakeoff night lighted) := by
  unfold supplement Supplement
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem patternMarkers_exact (servesUntowered rightTraffic approved maintained aroundCone circle strip
        pattern : UInt64) :
    Assessment.Reply (servesUntowered ≤ 1 ∧ rightTraffic ≤ 1 ∧ approved ≤ 1 ∧ maintained ≤ 1 ∧ aroundCone
        ≤ 1 ∧ circle ≤ 1 ∧ strip ≤ 1 ∧ pattern ≤ 1)
      (PatternMarkers (servesUntowered = 1) (rightTraffic = 1) (approved = 1) (maintained = 1)
        (aroundCone = 1) (circle = 1) (strip = 1) (pattern = 1))
      (patternMarkers servesUntowered rightTraffic approved maintained aroundCone circle strip pattern)
        := by
  unfold patternMarkers PatternMarkers
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Operator
