module

public import Demos.ATC.Landing

@[expose] public section

namespace Demos.ATC.Landing

theorem threshold_exact (lead following feet arriving landed airborne clear beyond day landmarks rotor
        visual : UInt64) :
    Assessment.Reply (1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ arriving ≤ 1 ∧ landed ≤ 1 ∧
        airborne ≤ 1 ∧ clear ≤ 1 ∧ beyond ≤ 1 ∧ day ≤ 1 ∧ landmarks ≤ 1 ∧ rotor ≤ 1 ∧ visual ≤ 1)
      (Threshold lead.toNat following.toNat feet.toNat (arriving = 1) (landed = 1) (airborne = 1) (clear
        = 1) (beyond = 1) (day = 1) (landmarks = 1) (rotor = 1) (visual = 1))
      (threshold lead following feet arriving landed airborne clear beyond day landmarks rotor visual) :=
        by
  unfold threshold Threshold
  apply Assessment.evaluate
  intro hv
  have hcat : 1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 :=
    ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1⟩
  unfold Enough
  rw [Spacing.distance_iff hcat feet]
  simp only [ne_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢
  omega

theorem intersecting_exact (arriving departed past airborne turning clear roll willHold : UInt64) :
    Assessment.Reply (arriving ≤ 1 ∧ departed ≤ 1 ∧ past ≤ 1 ∧ airborne ≤ 1 ∧ turning ≤ 1 ∧ clear ≤ 1 ∧
        roll ≤ 1 ∧ willHold ≤ 1)
      (Intersecting (arriving = 1) (departed = 1) (past = 1) (airborne = 1) (turning = 1) (clear = 1)
        (roll = 1) (willHold = 1))
      (intersecting arriving departed past airborne turning clear roll willHold) := by
  unfold intersecting Intersecting
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem anticipate_exact (separated observed expected lineup exceptionMet : UInt64) :
    Assessment.Reply (separated ≤ 1 ∧ observed ≤ 1 ∧ expected ≤ 1 ∧ lineup ≤ 1 ∧ exceptionMet ≤ 1)
      (Anticipate (separated = 1) (observed = 1) (expected = 1) (lineup = 1) (exceptionMet = 1))
      (anticipate separated observed expected lineup exceptionMet) := by
  unfold anticipate Anticipate
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem inform_exact (priorUnreported departureBefore lineup announced : UInt64) :
    Assessment.Reply (priorUnreported ≤ 1 ∧ departureBefore ≤ 1 ∧ lineup ≤ 1 ∧ announced ≤ 1)
      (Inform (priorUnreported = 1) (departureBefore = 1) (lineup = 1) (announced = 1))
      (inform priorUnreported departureBefore lineup announced) := by
  unfold inform Inform
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem alignment_exact (wrong notified instruction timePermits verified needed : UInt64) :
    Assessment.Reply (wrong ≤ 1 ∧ notified ≤ 1 ∧ instruction ≤ 1 ∧ timePermits ≤ 1 ∧ verified ≤ 1 ∧
        needed ≤ 1)
      (Alignment (wrong = 1) (notified = 1) (instruction = 1) (timePermits = 1) (verified = 1) (needed =
        1))
      (alignment wrong notified instruction timePermits verified needed) := by
  unfold alignment Alignment
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem unseen_exact (applicable notified restated : UInt64) :
    Assessment.Reply (applicable ≤ 1 ∧ notified ≤ 1 ∧ restated ≤ 1)
      (Unseen (applicable = 1) (notified = 1) (restated = 1))
      (unseen applicable notified restated) := by
  unfold unseen Unseen
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem turnoff_exact (appropriate issued conflict hold : UInt64) :
    Assessment.Reply (appropriate ≤ 1 ∧ issued ≤ 1 ∧ conflict ≤ 1 ∧ hold ≤ 1)
      (Turnoff (appropriate = 1) (issued = 1) (conflict = 1) (hold = 1))
      (turnoff appropriate issued conflict hold) := by
  unfold turnoff Turnoff
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem localTaxi_exact (beforeHandoff entry instructions : UInt64) :
    Assessment.Reply (beforeHandoff ≤ 1 ∧ entry ≤ 1 ∧ instructions ≤ 1)
      (LocalTaxi (beforeHandoff = 1) (entry = 1) (instructions = 1))
      (localTaxi beforeHandoff entry instructions) := by
  unfold localTaxi LocalTaxi
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem junction_exact (required ground tower : UInt64) :
    Assessment.Reply (required ≤ 1 ∧ ground ≤ 1 ∧ tower ≤ 1)
      (Junction (required = 1) (ground = 1) (tower = 1))
      (junction required ground tower) := by
  unfold junction Junction
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem request_exact (issued readback requested : UInt64) :
    Assessment.Reply (issued ≤ 1 ∧ readback ≤ 1 ∧ requested ≤ 1)
      (Request (issued = 1) (readback = 1) (requested = 1))
      (request issued readback requested) := by
  unfold request Request
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem low_exact (height holding departing people advised : UInt64) :
    Assessment.Reply (holding ≤ 1 ∧ departing ≤ 1 ∧ people ≤ 1 ∧ advised ≤ 1)
      (Low height.toNat (holding = 1) (departing = 1) (people = 1) (advised = 1))
      (low height holding departing people advised) := by
  unfold low Low
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Landing
