module

public import Demos.ATC.Special

@[expose] public section

namespace Demos.ATC.Special

theorem taxi_exact (mode wheeled required groundTerms hoverTerms airTerms route destination avoidance
        heightNeeded limitGiven : UInt64) :
    Assessment.Reply (1 ≤ mode ∧ mode ≤ 3 ∧ wheeled ≤ 1 ∧ required ≤ 1 ∧ groundTerms ≤ 1 ∧ hoverTerms ≤ 1
        ∧ airTerms ≤ 1 ∧ route ≤ 1 ∧ destination ≤ 1 ∧ avoidance ≤ 1 ∧ heightNeeded ≤ 1 ∧ limitGiven ≤ 1)
      (Taxi mode.toNat (wheeled = 1) (required = 1) (groundTerms = 1) (hoverTerms = 1) (airTerms = 1)
        (route = 1) (destination = 1) (avoidance = 1) (heightNeeded = 1) (limitGiven = 1))
      (taxi mode wheeled required groundTerms hoverTerms airTerms route destination avoidance
        heightNeeded limitGiven) := by
  unfold taxi Taxi
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem proximity_exact (small helicopter taxiing hover close : UInt64) :
    Assessment.Reply (small ≤ 1 ∧ helicopter ≤ 1 ∧ taxiing ≤ 1 ∧ hover ≤ 1 ∧ close ≤ 1)
      (Proximity (small = 1) (helicopter = 1) (taxiing = 1) (hover = 1) (close = 1))
      (proximity small helicopter taxiing hover close) := by
  unfold proximity Proximity
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem permission_exact (movement authorized airport active diverse requested reasonable clearance
        ownRisk caution : UInt64) :
    Assessment.Reply (movement ≤ 1 ∧ authorized ≤ 1 ∧ airport ≤ 1 ∧ active ≤ 1 ∧ diverse ≤ 1 ∧ requested
        ≤ 1 ∧ reasonable ≤ 1 ∧ clearance ≤ 1 ∧ ownRisk ≤ 1 ∧ caution ≤ 1)
      (Permission (movement = 1) (authorized = 1) (airport = 1) (active = 1) (diverse = 1) (requested =
        1) (reasonable = 1) (clearance = 1) (ownRisk = 1) (caution = 1))
      (permission movement authorized airport active diverse requested reasonable clearance ownRisk
        caution) := by
  unfold permission Permission
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem downwind_exact (tail agreed requested point direction : UInt64) :
    Assessment.Reply (agreed ≤ 1 ∧ requested ≤ 1 ∧ point ≤ 1 ∧ direction ≤ 1)
      (Downwind tail.toNat (agreed = 1) (requested = 1) (point = 1) (direction = 1))
      (downwind tail agreed requested point direction) := by
  unfold downwind Downwind
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem pad_exact (landing priorArrival stopped taxiedOff departedClear : UInt64) :
    Assessment.Reply (landing ≤ 1 ∧ priorArrival ≤ 1 ∧ stopped ≤ 1 ∧ taxiedOff ≤ 1 ∧ departedClear ≤ 1)
      (Pad (landing = 1) (priorArrival = 1) (stopped = 1) (taxiedOff = 1) (departedClear = 1))
      (pad landing priorArrival stopped taxiedOff departedClear) := by
  unfold pad Pad
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem simultaneous_exact (feet conflict markings instructed : UInt64) :
    Assessment.Reply (conflict ≤ 1 ∧ markings ≤ 1 ∧ instructed ≤ 1)
      (Simultaneous feet.toNat (conflict = 1) (markings = 1) (instructed = 1))
      (simultaneous feet conflict markings instructed) := by
  unfold simultaneous Simultaneous
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem waterDeparture_exact (lead following feet airborne beyond turned landmarks : UInt64) :
    Assessment.Reply (1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ airborne ≤ 1 ∧ beyond ≤ 1 ∧
        turned ≤ 1 ∧ landmarks ≤ 1)
      (WaterDeparture lead.toNat following.toNat feet.toNat (airborne = 1) (beyond = 1) (turned = 1)
        (landmarks = 1))
      (waterDeparture lead following feet airborne beyond turned landmarks) := by
  unfold waterDeparture WaterDeparture
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem waterArrival_exact (lead following feet landing landed clear day landmarks : UInt64) :
    Assessment.Reply (1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ landing ≤ 1 ∧ landed ≤ 1 ∧
        clear ≤ 1 ∧ day ≤ 1 ∧ landmarks ≤ 1)
      (WaterArrival lead.toNat following.toNat feet.toNat (landing = 1) (landed = 1) (clear = 1) (day =
        1) (landmarks = 1))
      (waterArrival lead following feet landing landed clear day landmarks) := by
  unfold waterArrival WaterArrival
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Special
