module

public import Demos.ATC.Airspace

@[expose] public section

namespace Demos.ATC.Airspace

theorem inbound_exact (prior maintained : UInt64) :
    Assessment.Reply (prior ≤ 1 ∧ maintained ≤ 1)
      (Inbound (prior = 1) (maintained = 1))
      (inbound prior maintained) := by
  unfold inbound Inbound
  apply Assessment.evaluate
  intro hv
  rfl

theorem outbound_exact (primary operatingTower withTower asInstructed withFacility asSoon : UInt64) :
    Assessment.Reply (primary ≤ 1 ∧ operatingTower ≤ 1 ∧ withTower ≤ 1 ∧ asInstructed ≤ 1 ∧ withFacility
        ≤ 1 ∧ asSoon ≤ 1)
      (Outbound (primary = 1) (operatingTower = 1) (withTower = 1) (asInstructed = 1) (withFacility = 1)
        (asSoon = 1))
      (outbound primary operatingTower withTower asInstructed withFacility asSoon) := by
  unfold outbound Outbound
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem towerContact_exact (operation tower height prior maintained otherInstruction : UInt64) :
    Assessment.Reply (operation ≤ 1 ∧ tower ≤ 1 ∧ prior ≤ 1 ∧ maintained ≤ 1 ∧ otherInstruction ≤ 1)
      (TowerContact (operation = 1) (tower = 1) height.toNat (prior = 1) (maintained = 1)
        (otherInstruction = 1))
      (towerContact operation tower height prior maintained otherInstruction) := by
  unfold towerContact TowerContact
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem lost_exact (flight vfr weather visual clearance : UInt64) :
    Assessment.Reply (flight ≤ 1 ∧ vfr ≤ 1 ∧ weather ≤ 1 ∧ visual ≤ 1 ∧ clearance ≤ 1)
      (Lost (flight = 1) (vfr = 1) (weather = 1) (visual = 1) (clearance = 1))
      (lost flight vfr weather visual clearance) := by
  unfold lost Lost
  apply Assessment.evaluate
  intro hv
  rfl

theorem instrument_exact (otherwiseAuthorized visualConditions continuedVFR soon otherCompliance :
        UInt64) :
    Assessment.Reply (otherwiseAuthorized ≤ 1 ∧ visualConditions ≤ 1 ∧ continuedVFR ≤ 1 ∧ soon ≤ 1 ∧
        otherCompliance ≤ 1)
      (Instrument (otherwiseAuthorized = 1) (visualConditions = 1) (continuedVFR = 1) (soon = 1)
        (otherCompliance = 1))
      (instrument otherwiseAuthorized visualConditions continuedVFR soon otherCompliance) := by
  unfold instrument Instrument
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem untowered_exact (fixed rightIndicated allRight allLeft avoids : UInt64) :
    Assessment.Reply (fixed ≤ 1 ∧ rightIndicated ≤ 1 ∧ allRight ≤ 1 ∧ allLeft ≤ 1 ∧ avoids ≤ 1)
      (Untowered (fixed = 1) (rightIndicated = 1) (allRight = 1) (allLeft = 1) (avoids = 1))
      (untowered fixed rightIndicated allRight allLeft avoids) := by
  unfold untowered Untowered
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem flaps_exact (training certification safety minimumSetting : UInt64) :
    Assessment.Reply (training ≤ 1 ∧ certification ≤ 1 ∧ safety ≤ 1 ∧ minimumSetting ≤ 1)
      (Flaps (training = 1) (certification = 1) (safety = 1) (minimumSetting = 1))
      (flaps training certification safety minimumSetting) := by
  unfold flaps Flaps
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem pattern_exact (applicable prescribed follows : UInt64) :
    Assessment.Reply (applicable ≤ 1 ∧ prescribed ≤ 1 ∧ follows ≤ 1)
      (Pattern (applicable = 1) (prescribed = 1) (follows = 1))
      (pattern applicable prescribed follows) := by
  unfold pattern Pattern
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem airplaneEntry_exact (clouds height maintainedUntilSafe : UInt64) :
    Assessment.Reply (clouds ≤ 1 ∧ maintainedUntilSafe ≤ 1)
      (AirplaneEntry (clouds = 1) height.toNat (maintainedUntilSafe = 1))
      (airplaneEntry clouds height maintainedUntilSafe) := by
  unfold airplaneEntry AirplaneEntry
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem glide_exact (served equipped closer fromFix fromIntercept onlyBracketing : UInt64) :
    Assessment.Reply (served ≤ 1 ∧ equipped ≤ 1 ∧ closer ≤ 1 ∧ fromFix ≤ 1 ∧ fromIntercept ≤ 1 ∧
        onlyBracketing ≤ 1)
      (Glide (served = 1) (equipped = 1) (closer = 1) (fromFix = 1) (fromIntercept = 1) (onlyBracketing =
        1))
      (glide served equipped closer fromFix fromIntercept onlyBracketing) := by
  unfold glide Glide
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem slope_exact (maintained onlyBracketing : UInt64) :
    Assessment.Reply (maintained ≤ 1 ∧ onlyBracketing ≤ 1)
      (Slope (maintained = 1) (onlyBracketing = 1))
      (slope maintained onlyBracketing) := by
  unfold slope Slope
  apply Assessment.evaluate
  intro hv
  rfl

theorem approach_exact (airplane circling otherRequired left avoids : UInt64) :
    Assessment.Reply (airplane ≤ 1 ∧ circling ≤ 1 ∧ otherRequired ≤ 1 ∧ left ≤ 1 ∧ avoids ≤ 1)
      (Approach (airplane = 1) (circling = 1) (otherRequired = 1) (left = 1) (avoids = 1))
      (approach airplane circling otherRequired left avoids) := by
  unfold approach Approach
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem climb_exact (procedures covered otherProcedure clouds climbed : UInt64) :
    Assessment.Reply (procedures ≤ 1 ∧ covered ≤ 1 ∧ otherProcedure ≤ 1 ∧ clouds ≤ 1 ∧ climbed ≤ 1)
      (Climb (procedures = 1) (covered = 1) (otherProcedure = 1) (clouds = 1) (climbed = 1))
      (climb procedures covered otherProcedure clouds climbed) := by
  unfold climb Climb
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem noise_exact (assigned used safetyRequest reassigned usedNew : UInt64) :
    Assessment.Reply (assigned ≤ 1 ∧ used ≤ 1 ∧ safetyRequest ≤ 1 ∧ reassigned ≤ 1 ∧ usedNew ≤ 1)
      (Noise (assigned = 1) (used = 1) (safetyRequest = 1) (reassigned = 1) (usedNew = 1))
      (noise assigned used safetyRequest reassigned usedNew) := by
  unfold noise Noise
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem deviation_exact (jurisdiction authorized covers effective : UInt64) :
    Assessment.Reply (jurisdiction ≤ 1 ∧ authorized ≤ 1 ∧ covers ≤ 1 ∧ effective ≤ 1)
      (Deviation (jurisdiction = 1) (authorized = 1) (covers = 1) (effective = 1))
      (deviation jurisdiction authorized covers effective) := by
  unfold deviation Deviation
  apply Assessment.evaluate
  intro hv
  rfl

theorem bravo_exact (jurisdiction areaClearance received prior : UInt64) :
    Assessment.Reply (jurisdiction ≤ 1 ∧ areaClearance ≤ 1 ∧ received ≤ 1 ∧ prior ≤ 1)
      (Bravo (jurisdiction = 1) (areaClearance = 1) (received = 1) (prior = 1))
      (bravo jurisdiction areaClearance received prior) := by
  unfold bravo Bravo
  apply Assessment.evaluate
  intro hv
  rfl

theorem floorRule_exact (large turbine primary withinLimits otherAuthorization aboveOrAt : UInt64) :
    Assessment.Reply (large ≤ 1 ∧ turbine ≤ 1 ∧ primary ≤ 1 ∧ withinLimits ≤ 1 ∧ otherAuthorization ≤ 1 ∧
        aboveOrAt ≤ 1)
      (FloorRule (large = 1) (turbine = 1) (primary = 1) (withinLimits = 1) (otherAuthorization = 1)
        (aboveOrAt = 1))
      (floorRule large turbine primary withinLimits otherAuthorization aboveOrAt) := by
  unfold floorRule FloorRule
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem pilot_exact (listed takeoffOrLanding privateOrHigher recreational sport student : UInt64) :
    Assessment.Reply (listed ≤ 1 ∧ takeoffOrLanding ≤ 1 ∧ privateOrHigher ≤ 1 ∧ recreational ≤ 1 ∧ sport
        ≤ 1 ∧ student ≤ 1)
      (Pilot (listed = 1) (takeoffOrLanding = 1) (privateOrHigher = 1) (recreational = 1) (sport = 1)
        (student = 1))
      (pilot listed takeoffOrLanding privateOrHigher recreational sport student) := by
  unfold pilot Pilot
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem navigation_exact (ifr authorized vor tacan suitableRnav : UInt64) :
    Assessment.Reply (ifr ≤ 1 ∧ authorized ≤ 1 ∧ vor ≤ 1 ∧ tacan ≤ 1 ∧ suitableRnav ≤ 1)
      (Navigation (ifr = 1) (authorized = 1) (vor = 1) (tacan = 1) (suitableRnav = 1))
      (navigation ifr authorized vor tacan suitableRnav) := by
  unfold navigation Navigation
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem radio_exact (authorized operable twoWay frequencies : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ operable ≤ 1 ∧ twoWay ≤ 1 ∧ frequencies ≤ 1)
      (Radio (authorized = 1) (operable = 1) (twoWay = 1) (frequencies = 1))
      (radio authorized operable twoWay frequencies) := by
  unfold radio Radio
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem surveillance_exact (classC areaAuthorization complies : UInt64) :
    Assessment.Reply (classC ≤ 1 ∧ areaAuthorization ≤ 1 ∧ complies ≤ 1)
      (Surveillance (classC = 1) (areaAuthorization = 1) (complies = 1))
      (surveillance classC areaAuthorization complies) := by
  unfold surveillance Surveillance
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Airspace
