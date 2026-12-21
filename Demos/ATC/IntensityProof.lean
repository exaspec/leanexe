module

public import Demos.ATC.Intensity

@[expose] public section

namespace Demos.ATC.Intensity

theorem three_exact (night vis level : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 3)
      (Three (night = 1) vis.toNat level.toNat)
      (three night vis level) := by
  unfold three Three
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem slope_exact (threeStep period level : UInt64) :
    Assessment.Reply (threeStep ≤ 1 ∧ period ≤ 2 ∧ 1 ≤ level ∧ level ≤ 3)
      (Slope (threeStep = 1) period.toNat level.toNat)
      (slope threeStep period level) := by
  unfold slope Slope
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem path_exact (night level : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5)
      (Path (night = 1) level.toNat)
      (path night level) := by
  unfold path Path
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem als_exact (night vis hasRvr rvr level : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ hasRvr ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5)
      (Als (night = 1) vis.toNat (hasRvr = 1) rvr.toNat level.toNat)
      (als night vis hasRvr rvr level) := by
  unfold als Als
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem rail_exact (night vis high fitted railOn : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ high ≤ 1 ∧ fitted ≤ 1 ∧ railOn ≤ 1)
      (Rail (night = 1) vis.toNat (high = 1) (fitted = 1) (railOn = 1))
      (rail night vis high fitted railOn) := by
  unfold rail Rail
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem unstaffed_exact (threeStep linkAvailable activated level : UInt64) :
    Assessment.Reply (threeStep ≤ 1 ∧ linkAvailable ≤ 1 ∧ activated ≤ 1 ∧ 1 ≤ level ∧ level ≤ 3)
      (Unstaffed (threeStep = 1) (linkAvailable = 1) (activated = 1) level.toNat)
      (unstaffed threeStep linkAvailable activated level) := by
  unfold unstaffed Unstaffed
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem high_exact (night vis level : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5)
      (High (night = 1) vis.toNat level.toNat)
      (high night vis level) := by
  unfold high High
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem medium_exact (night vis level : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 3)
      (Medium (night = 1) vis.toNat level.toNat)
      (medium night vis level) := by
  unfold medium Medium
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem taxi_exact (kind night vis level : UInt64) :
    Assessment.Reply (1 ≤ kind ∧ kind ≤ 3 ∧ night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5)
      (Taxi kind.toNat (night = 1) vis.toNat level.toNat)
      (taxi kind night vis level) := by
  unfold taxi Taxi
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem exceptional_exact (table night level directive requested necessary contrary : UInt64) :
    Assessment.Reply (1 ≤ table ∧ table ≤ 13 ∧ night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5 ∧ directive ≤ 1 ∧
        requested ≤ 1 ∧ necessary ≤ 1 ∧ contrary ≤ 1)
      (Exceptional table.toNat (night = 1) level.toNat (directive = 1) (requested = 1) (necessary = 1)
        (contrary = 1))
      (exceptional table night level directive requested necessary contrary) := by
  unfold exceptional Exceptional
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Intensity
