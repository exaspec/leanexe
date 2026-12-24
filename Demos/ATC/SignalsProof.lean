module

public import Demos.ATC.Signals

@[expose] public section

namespace Demos.ATC.Signals

theorem meaningOf_exact (audience signal meaning : UInt64) :
    Assessment.Reply (1 ≤ audience ∧ audience ≤ 3 ∧ 1 ≤ signal ∧ signal ≤ 6 ∧ 1 ≤ meaning ∧ meaning ≤ 12)
      (MeaningOf audience.toNat signal.toNat meaning.toNat)
      (meaningOf audience signal meaning) := by
  unfold meaningOf MeaningOf
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem communication_exact (noRadio byLight : UInt64) :
    Assessment.Reply (noRadio ≤ 1 ∧ byLight ≤ 1)
      (Communication (noRadio = 1) (byLight = 1))
      (communication noRadio byLight) := by
  unfold communication Communication
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem warning_exact (converging collision mechanical unaware other warned : UInt64) :
    Assessment.Reply (converging ≤ 1 ∧ collision ≤ 1 ∧ mechanical ≤ 1 ∧ unaware ≤ 1 ∧ other ≤ 1 ∧ warned
        ≤ 1)
      (Warning (converging = 1) (collision = 1) (mechanical = 1) (unaware = 1) (other = 1) (warned = 1))
      (warning converging collision mechanical unaware other warned) := by
  unfold warning Warning
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem acknowledge_exact (kind night gesture : UInt64) :
    Assessment.Reply (1 ≤ kind ∧ kind ≤ 4 ∧ night ≤ 1 ∧ 1 ≤ gesture ∧ gesture ≤ 8)
      (Acknowledge kind.toNat (night = 1) gesture.toNat)
      (acknowledge kind night gesture) := by
  unfold acknowledge Acknowledge
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem position_exact (visual impossible operatorReport asde : UInt64) :
    Assessment.Reply (visual ≤ 1 ∧ impossible ≤ 1 ∧ operatorReport ≤ 1 ∧ asde ≤ 1)
      (Position (visual = 1) (impossible = 1) (operatorReport = 1) (asde = 1))
      (position visual impossible operatorReport asde) := by
  unfold position Position
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem scan_exact (isLocal maxScan assisted : UInt64) :
    Assessment.Reply (isLocal ≤ 1 ∧ maxScan ≤ 1 ∧ assisted ≤ 1)
      (Scan (isLocal = 1) (maxScan = 1) (assisted = 1))
      (scan isLocal maxScan assisted) := by
  unfold scan Scan
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem designation_exact (supervisor inCharge : UInt64) :
    Assessment.Reply (supervisor ≤ 1 ∧ inCharge ≤ 1)
      (Designation (supervisor = 1) (inCharge = 1))
      (designation supervisor inCharge) := by
  unfold designation Designation
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem alignment_exact (speed aligned calmRunway advantage program : UInt64) :
    Assessment.Reply (aligned ≤ 1 ∧ calmRunway ≤ 1 ∧ advantage ≤ 1 ∧ program ≤ 1)
      (Alignment speed.toNat (aligned = 1) (calmRunway = 1) (advantage = 1) (program = 1))
      (alignment speed aligned calmRunway advantage program) := by
  unfold alignment Alignment
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem priority_exact (windYieldsToDelay windYieldsToCapacity windYieldsToNoise : UInt64) :
    Assessment.Reply (windYieldsToDelay ≤ 1 ∧ windYieldsToCapacity ≤ 1 ∧ windYieldsToNoise ≤ 1)
      (Priority (windYieldsToDelay = 1) (windYieldsToCapacity = 1) (windYieldsToNoise = 1))
      (priority windYieldsToDelay windYieldsToCapacity windYieldsToNoise) := by
  unfold priority Priority
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem preference_exact (honored practicable sensitive advised : UInt64) :
    Assessment.Reply (honored ≤ 1 ∧ practicable ≤ 1 ∧ sensitive ≤ 1 ∧ advised ≤ 1)
      (Preference (honored = 1) (practicable = 1) (sensitive = 1) (advised = 1))
      (preference honored practicable sensitive advised) := by
  unfold preference Preference
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem stol_exact (requested agreement : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ agreement ≤ 1)
      (Stol (requested = 1) (agreement = 1))
      (stol requested agreement) := by
  unfold stol Stol
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem lengthReport_exact (requested issued : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ issued ≤ 1)
      (LengthReport (requested = 1) (issued = 1))
      (lengthReport requested issued) := by
  unfold lengthReport LengthReport
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem tailwind_exact (direction velocity calm : UInt64) :
    Assessment.Reply (direction ≤ 1 ∧ velocity ≤ 1 ∧ calm ≤ 1)
      (Tailwind (direction = 1) (velocity = 1) (calm = 1))
      (tailwind direction velocity calm) := by
  unfold tailwind Tailwind
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Signals
