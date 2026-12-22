module

public import Demos.ATC.Protection

@[expose] public section

namespace Demos.ATC.Protection

theorem power_exact (superHeavy abnormal : UInt64) :
    Assessment.Reply (superHeavy ≤ 1 ∧ abnormal ≤ 1)
      (Power (superHeavy = 1) (abnormal = 1))
      (power superHeavy abnormal) := by
  unfold power Power
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem hold_exact (runway point : UInt64) :
    Assessment.Reply (runway ≤ 1 ∧ point ≤ 1)
      (Hold (runway = 1) (point = 1))
      (hold runway point) := by
  unfold hold Hold
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem traffic_exact (needed issued : UInt64) :
    Assessment.Reply (needed ≤ 1 ∧ issued ≤ 1)
      (Traffic (needed = 1) (issued = 1))
      (traffic needed issued) := by
  unfold traffic Traffic
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem integrity_exact (ceiling vis controlled : UInt64) :
    Assessment.Reply (controlled ≤ 1)
      (Integrity ceiling.toNat vis.toNat (controlled = 1))
      (integrity ceiling vis controlled) := by
  unfold integrity Integrity
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem glide_exact (ceiling vis outer sight circle : UInt64) :
    Assessment.Reply (outer ≤ 1 ∧ sight ≤ 1 ∧ circle ≤ 1)
      (Glide ceiling.toNat vis.toNat (outer = 1) (sight = 1) (circle = 1))
      (glide ceiling vis outer sight circle) := by
  unfold glide Glide
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem localizer_exact (ceiling vis outer preceding generalApplies : UInt64) :
    Assessment.Reply (outer ≤ 1 ∧ preceding ≤ 3 ∧ generalApplies ≤ 1)
      (Localizer ceiling.toNat vis.toNat (outer = 1) preceding.toNat (generalApplies = 1))
      (localizer ceiling vis outer preceding generalApplies) := by
  unfold localizer Localizer
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem inner_exact (ceiling rvr atLimit marker inside distance : UInt64) :
    Assessment.Reply (atLimit ≤ 1 ∧ marker ≤ 1 ∧ inside ≤ 1)
      (Inner ceiling.toNat rvr.toNat (atLimit = 1) (marker = 1) (inside = 1) distance.toNat)
      (inner ceiling rvr atLimit marker inside distance) := by
  unfold inner Inner
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem advisory_exact (ceiling vis announced protectedArea prompt : UInt64) :
    Assessment.Reply (announced ≤ 1 ∧ protectedArea ≤ 1 ∧ prompt ≤ 1)
      (Advisory ceiling.toNat vis.toNat (announced = 1) (protectedArea = 1) (prompt = 1))
      (advisory ceiling vis announced protectedArea prompt) := by
  unfold advisory Advisory
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem axis_exact (bounded furthest line : UInt64) :
    Assessment.Reply (bounded ≤ 1)
      (Axis (bounded = 1) furthest.toNat line.toNat)
      (axis bounded furthest line) := by
  unfold axis Axis
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem pofz_exact (verticalApproach distance ceiling vis vehicle vertical : UInt64) :
    Assessment.Reply (verticalApproach ≤ 1 ∧ vehicle ≤ 1 ∧ vertical ≤ 1)
      (Pofz (verticalApproach = 1) distance.toNat ceiling.toNat vis.toNat (vehicle = 1) (vertical = 1))
      (pofz verticalApproach distance ceiling vis vehicle vertical) := by
  unfold pofz Pofz
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem ocs_exact (verticalApproach distance ceiling vis penetrates vehicle height maintenance outside :
        UInt64) :
    Assessment.Reply (verticalApproach ≤ 1 ∧ penetrates ≤ 1 ∧ vehicle ≤ 1 ∧ maintenance ≤ 1 ∧ outside ≤
        1)
      (Ocs (verticalApproach = 1) distance.toNat ceiling.toNat vis.toNat (penetrates = 1) (vehicle = 1)
        height.toNat (maintenance = 1) (outside = 1))
      (ocs verticalApproach distance ceiling vis penetrates vehicle height maintenance outside) := by
  unfold ocs Ocs
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem missed_exact (verticalApproach ceiling vis zoneBlocked ocsBlocked issued : UInt64) :
    Assessment.Reply (verticalApproach ≤ 1 ∧ zoneBlocked ≤ 1 ∧ ocsBlocked ≤ 1 ∧ issued ≤ 1)
      (Missed (verticalApproach = 1) ceiling.toNat vis.toNat (zoneBlocked = 1) (ocsBlocked = 1) (issued =
        1))
      (missed verticalApproach ceiling vis zoneBlocked ocsBlocked issued) := by
  unfold missed Missed
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

/-- Civil localizer access under 3-7-5(a)(1) with the exception list and strict
visual range threshold in AIM 1-1-9(k)(2).  The host supplies the official
observation, marker locations, and class of the proposed movement. -/
theorem civil_localizer (ceiling vis rvr outer preceding controlled marker inside distance : UInt64) :
    (integrity ceiling vis controlled = 1 ∧
      localizer ceiling vis outer preceding 0 = 1 ∧
      inner ceiling rvr 0 marker inside distance = 1) ↔
    (controlled ≤ 1 ∧ ((ceiling.toNat < 800 ∨ vis.toNat < 2000) → controlled = 1)) ∧
    ((outer ≤ 1 ∧ preceding ≤ 3) ∧
      (outer = 1 ∧ (ceiling.toNat < 800 ∨ vis.toNat < 2000) →
        preceding.toNat = 1 ∨ preceding.toNat = 2 ∨ preceding.toNat = 3)) ∧
    ((marker ≤ 1 ∧ inside ≤ 1) ∧
      ((ceiling.toNat < 200 ∨ rvr.toNat < 2000) →
        ¬ ((marker = 1 ∧ inside = 1) ∨ (marker ≠ 1 ∧ distance.toNat < 500)))) := by
  rw [(integrity_exact ceiling vis controlled).2.1,
    (localizer_exact ceiling vis outer preceding 0).2.1,
    (inner_exact ceiling rvr 0 marker inside distance).2.1]
  simp [Integrity, Localizer, Inner, show (0 : UInt64) ≠ 1 by decide, show (0 : UInt64) ≤ 1 by decide]

theorem civil_examples :
    localizer 720 2000 1 0 0 = 2 ∧ localizer 720 2000 1 1 0 = 1 ∧
    inner 200 2000 0 1 1 410 = 1 ∧ inner 200 1999 0 1 1 410 = 2 ∧
    inner 199 2000 0 1 1 410 = 2 ∧ glide 720 2000 1 1 0 = 1 ∧ glide 720 2000 1 0 1 = 1 := by
  decide

end Demos.ATC.Protection
