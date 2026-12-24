module

public import Demos.ATC.Equipment

@[expose] public section

namespace Demos.ATC.Equipment

theorem raised_exact (normal requested jetLanding failure indication exempt mayRemain up : UInt64) :
    Assessment.Reply (normal ≤ 1 ∧ requested ≤ 1 ∧ jetLanding ≤ 1 ∧ failure ≤ 1 ∧ indication ≤ 1 ∧ exempt
        ≤ 1 ∧ mayRemain ≤ 1 ∧ up ≤ 1)
      (Raised (normal = 1) (requested = 1) (jetLanding = 1) (failure = 1) (indication = 1) (exempt = 1)
        (mayRemain = 1) (up = 1))
      (raised normal requested jetLanding failure indication exempt mayRemain up) := by
  unfold raised Raised
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem endChoice_exact (approachRequested approachSelected : UInt64) :
    Assessment.Reply (approachRequested ≤ 1 ∧ approachSelected ≤ 1)
      (EndChoice (approachRequested = 1) (approachSelected = 1))
      (endChoice approachRequested approachSelected) := by
  unfold endChoice EndChoice
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem remain_exact (usaf senior departure transient military freezing malfunction advised : UInt64) :
    Assessment.Reply (usaf ≤ 1 ∧ senior ≤ 1 ∧ departure ≤ 1 ∧ transient ≤ 1 ∧ military ≤ 1 ∧ freezing ≤ 1
        ∧ malfunction ≤ 1 ∧ advised ≤ 1)
      (Remain (usaf = 1) (senior = 1) (departure = 1) (transient = 1) (military = 1) (freezing = 1)
        (malfunction = 1) (advised = 1))
      (remain usaf senior departure transient military freezing malfunction advised) := by
  unfold remain Remain
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem cable_exact (civil army published informed distance : UInt64) :
    Assessment.Reply (civil ≤ 1 ∧ army ≤ 1 ∧ published ≤ 1 ∧ informed ≤ 1 ∧ distance ≤ 1)
      (Cable (civil = 1) (army = 1) (published = 1) (informed = 1) (distance = 1))
      (cable civil army published informed distance) := by
  unfold cable Cable
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem indication_exact (requested pilotTold : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ pilotTold ≤ 1)
      (Indication (requested = 1) (pilotTold = 1))
      (indication requested pilotTold) := by
  unfold indication Indication
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem availability_exact (requested timePermits advised : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ timePermits ≤ 1 ∧ advised ≤ 1)
      (Availability (requested = 1) (timePermits = 1) (advised = 1))
      (availability requested timePermits advised) := by
  unfold availability Availability
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem alarm_exact (practice emergency notifications localProcedure immediate : UInt64) :
    Assessment.Reply (practice ≤ 1 ∧ emergency ≤ 1 ∧ notifications ≤ 1 ∧ localProcedure ≤ 1 ∧ immediate ≤
        1)
      (Alarm (practice = 1) (emergency = 1) (notifications = 1) (localProcedure = 1) (immediate = 1))
      (alarm practice emergency notifications localProcedure immediate) := by
  unfold alarm Alarm
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem monitor_exact (below operational : UInt64) :
    Assessment.Reply (below ≤ 1 ∧ operational ≤ 1)
      (Monitor (below = 1) (operational = 1))
      (monitor below operational) := by
  unfold monitor Monitor
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem visible_exact (whenAlarm middle checked : UInt64) :
    Assessment.Reply (checked ≤ 1)
      (Visible whenAlarm.toNat middle.toNat (checked = 1))
      (visible whenAlarm middle checked) := by
  unfold visible Visible
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem unreliable_exact (whenAlarm middle inner resolved clearedAt advised immediate : UInt64) :
    Assessment.Reply (resolved ≤ 1 ∧ advised ≤ 1 ∧ immediate ≤ 1)
      (Unreliable whenAlarm.toNat middle.toNat inner.toNat (resolved = 1) clearedAt.toNat (advised = 1)
        (immediate = 1))
      (unreliable whenAlarm middle inner resolved clearedAt advised immediate) := by
  unfold unreliable Unreliable
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Equipment
