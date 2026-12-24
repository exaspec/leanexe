module

public import Demos.ATC.Display

@[expose] public section

namespace Demos.ATC.Display

theorem overlap_exact (conflict mode ceiling visibility : UInt64) :
    Assessment.Reply (conflict ≤ 1 ∧ mode ≤ 2)
      (Overlap (conflict = 1) mode.toNat ceiling.toNat visibility.toNat)
      (overlap conflict mode ceiling visibility) := by
  unfold overlap Overlap
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem indicator_exact (outage cooperative enabled : UInt64) :
    Assessment.Reply (outage ≤ 1 ∧ cooperative ≤ 1 ∧ enabled ≤ 1)
      (Indicator (outage = 1) (cooperative = 1) (enabled = 1))
      (indicator outage cooperative enabled) := by
  unfold indicator Indicator
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem purpose_exact (certified use reviewed authorized : UInt64) :
    Assessment.Reply (certified ≤ 1 ∧ use ≤ 5 ∧ reviewed ≤ 1 ∧ authorized ≤ 1)
      (Purpose (certified = 1) use.toNat (reviewed = 1) (authorized = 1))
      (purpose certified use reviewed authorized) := by
  unfold purpose Purpose
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem brief_exact (during promptly : UInt64) :
    Assessment.Reply (during ≤ 1 ∧ promptly ≤ 1)
      (Brief (during = 1) (promptly = 1))
      (brief during promptly) := by
  unfold brief Brief
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem augment_exact (used : UInt64) :
    Assessment.Reply (used ≤ 1)
      (Augment (used = 1))
      (augment used) := by
  unfold augment Augment
  apply Assessment.evaluate
  intro hv
  exact Iff.rfl

theorem continuous_exact (running : UInt64) :
    Assessment.Reply (running ≤ 1)
      (Continuous (running = 1))
      (continuous running) := by
  unfold continuous Continuous
  apply Assessment.evaluate
  intro hv
  exact Iff.rfl

theorem identify_exact (reported visual identified : UInt64) :
    Assessment.Reply (reported ≤ 1 ∧ visual ≤ 1 ∧ identified ≤ 1)
      (Identify (reported = 1) (visual = 1) (identified = 1))
      (identify reported visual identified) := by
  unfold identify Identify
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem spurious_exact (visible tower vehicle pilot : UInt64) :
    Assessment.Reply (visible ≤ 1 ∧ tower ≤ 1 ∧ vehicle ≤ 1 ∧ pilot ≤ 1)
      (Spurious (visible = 1) (tower = 1) (vehicle = 1) (pilot = 1))
      (spurious visible tower vehicle pilot) := by
  unfold spurious Spurious
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem suppress_exact (reported visual verified : UInt64) :
    Assessment.Reply (reported ≤ 1 ∧ visual ≤ 1 ∧ verified ≤ 1)
      (Suppress (reported = 1) (visual = 1) (verified = 1))
      (suppress reported visual verified) := by
  unfold suppress Suppress
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem recorded_exact (dropped entry : UInt64) :
    Assessment.Reply (dropped ≤ 1 ∧ entry ≤ 1)
      (Recorded (dropped = 1) (entry = 1))
      (recorded dropped entry) := by
  unfold recorded Recorded
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem heading_exact (exact emergency agreed : UInt64) :
    Assessment.Reply (exact ≤ 1 ∧ emergency ≤ 1 ∧ agreed ≤ 1)
      (Heading (exact = 1) (emergency = 1) (agreed = 1))
      (heading exact emergency agreed) := by
  unfold heading Heading
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem unidentified_exact (unknownTarget : UInt64) :
    Assessment.Reply (unknownTarget ≤ 1)
      (Unidentified (unknownTarget = 1))
      (unidentified unknownTarget) := by
  unfold unidentified Unidentified
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem assess_exact (immediate visual display : UInt64) :
    Assessment.Reply (immediate ≤ 1 ∧ visual ≤ 1 ∧ display ≤ 1)
      (Assess (immediate = 1) (visual = 1) (display = 1))
      (assess immediate visual display) := by
  unfold assess Assess
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem airborne_exact (formation crossing acceptable goAround diversion : UInt64) :
    Assessment.Reply (formation ≤ 1 ∧ crossing ≤ 1 ∧ acceptable ≤ 1 ∧ goAround ≤ 1 ∧ diversion ≤ 1)
      (Airborne (formation = 1) (crossing = 1) (acceptable = 1) (goAround = 1) (diversion = 1))
      (airborne formation crossing acceptable goAround diversion) := by
  unfold airborne Airborne
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem taxiway_exact (goAround : UInt64) :
    Assessment.Reply (goAround ≤ 1)
      (Taxiway (goAround = 1))
      (taxiway goAround) := by
  unfold taxiway Taxiway
  apply Assessment.evaluate
  intro hv
  exact Iff.rfl

theorem paired_exact (goAround separated : UInt64) :
    Assessment.Reply (goAround ≤ 1 ∧ separated ≤ 1)
      (Paired (goAround = 1) (separated = 1))
      (paired goAround separated) := by
  unfold paired Paired
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem response_exact (issued judged : UInt64) :
    Assessment.Reply (issued ≤ 1 ∧ judged ≤ 1)
      (Response (issued = 1) (judged = 1))
      (response issued judged) := by
  unfold response Response
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Display
