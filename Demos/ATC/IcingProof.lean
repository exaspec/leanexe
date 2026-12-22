module

public import Demos.ATC.Icing

@[expose] public section

namespace Demos.ATC.Icing

theorem hazard_exact (domesticFlag pilotAdverse dispatcherAdverse : UInt64) :
    Assessment.Reply (domesticFlag ≤ 1 ∧ pilotAdverse ≤ 1 ∧ dispatcherAdverse ≤ 1)
      (Hazard (domesticFlag = 1) (pilotAdverse = 1) (dispatcherAdverse = 1))
      (hazard domesticFlag pilotAdverse dispatcherAdverse) := by
  unfold hazard Hazard
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem adhering_exact (other tankFrost authorized : UInt64) :
    Assessment.Reply (other ≤ 1 ∧ tankFrost ≤ 1 ∧ authorized ≤ 1)
      (Adhering (other = 1) (tankFrost = 1) (authorized = 1))
      (adhering other tankFrost authorized) := by
  unfold adhering Adhering
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem route_exact (expected usesProgram opsApproval compliant outsideClause : UInt64) :
    Assessment.Reply (expected ≤ 1 ∧ usesProgram ≤ 1 ∧ opsApproval ≤ 1 ∧ compliant ≤ 1 ∧ outsideClause ≤
        1)
      (Route (expected = 1) (usesProgram = 1) (opsApproval = 1) (compliant = 1) (outsideClause = 1))
      (route expected usesProgram opsApproval compliant outsideClause) := by
  unfold route Route
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem program_exact (criteria responsible activation duties timetable support adjustments options
        treatment regular contamination : UInt64) :
    Assessment.Reply (criteria ≤ 1 ∧ responsible ≤ 1 ∧ activation ≤ 1 ∧ duties ≤ 1 ∧ timetable ≤ 1 ∧
        support ≤ 1 ∧ adjustments ≤ 1 ∧ options ≤ 1 ∧ treatment ≤ 1 ∧ regular ≤ 1 ∧ contamination ≤ 1)
      (Program (criteria = 1) (responsible = 1) (activation = 1) (duties = 1) (timetable = 1) (support =
        1) (adjustments = 1) (options = 1) (treatment = 1) (regular = 1) (contamination = 1))
      (program criteria responsible activation duties timetable support adjustments options treatment
        regular contamination) := by
  unfold program Program
  apply Assessment.evaluate
  intro hv
  rfl

theorem personnel_exact (flightCrew initial annual qualified times procedures communications effects
        fluids preflight recognition : UInt64) :
    Assessment.Reply (flightCrew ≤ 1 ∧ initial ≤ 1 ∧ annual ≤ 1 ∧ qualified ≤ 1 ∧ times ≤ 1 ∧ procedures
        ≤ 1 ∧ communications ≤ 1 ∧ effects ≤ 1 ∧ fluids ≤ 1 ∧ preflight ≤ 1 ∧ recognition ≤ 1)
      (Personnel (flightCrew = 1) (initial = 1) (annual = 1) (qualified = 1) (times = 1) (procedures = 1)
        (communications = 1) (effects = 1) (fluids = 1) (preflight = 1) (recognition = 1))
      (personnel flightCrew initial annual qualified times procedures communications effects fluids
        preflight recognition) := by
  unfold personnel Personnel
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem ordinary_exact (wings representative forContaminants withinTime effective : UInt64) :
    Assessment.Reply (wings ≤ 1 ∧ representative ≤ 1 ∧ forContaminants ≤ 1 ∧ withinTime ≤ 1 ∧ effective ≤
        1)
      (Ordinary (wings = 1) (representative = 1) (forContaminants = 1) (withinTime = 1) (effective = 1))
      (ordinary wings representative forContaminants withinTime effective) := by
  unfold ordinary Ordinary
  apply Assessment.evaluate
  intro hv
  rfl

theorem inspection_exact (usesProgram preceding age outside permittedInside complete clean : UInt64) :
    Assessment.Reply (usesProgram ≤ 1 ∧ preceding ≤ 1 ∧ outside ≤ 1 ∧ permittedInside ≤ 1 ∧ complete ≤ 1
        ∧ clean ≤ 1)
      (Inspection (usesProgram = 1) (preceding = 1) age.toNat (outside = 1) (permittedInside = 1)
        (complete = 1) (clean = 1))
      (inspection usesProgram preceding age outside permittedInside complete clean) := by
  unfold inspection Inspection
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem maximum_exact (elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime :
        UInt64) :
    Assessment.Reply (inspected ≤ 1 ∧ approvedAlternate ≤ 1 ∧ clearAlternate ≤ 1 ∧ treatedAgain ≤ 1 ∧
        newTime ≤ 1)
      (Maximum elapsed.toNat limit.toNat (inspected = 1) (approvedAlternate = 1) (clearAlternate = 1)
        (treatedAgain = 1) (newTime = 1))
      (maximum elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime) := by
  unfold maximum Maximum
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Icing
