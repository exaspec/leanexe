module

public import Demos.ATC.Fleet

@[expose] public section

namespace Demos.ATC.Fleet

theorem carrierPeriod_exact (movement sample : UInt64) :
    Assessment.Reply (movement ≤ 9223372036854775807 ∧ sample ≤ 9223372036854775807)
      (CarrierPeriod movement.toNat sample.toNat)
      (carrierPeriod movement sample) := by
  unfold carrierPeriod CarrierPeriod
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add] at hv ⊢
  simp at hv ⊢ <;> omega

theorem lengthGroup_exact (feet group : UInt64) :
    Assessment.Reply (1 ≤ feet ∧ feet ≤ 4294967295 ∧ 1 ≤ group ∧ group ≤ 5)
      (LengthGroup feet.toNat group.toNat)
      (lengthGroup feet group) := by
  unfold lengthGroup LengthGroup
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem average_exact (departures days : UInt64) :
    Assessment.Reply (89 ≤ days ∧ days ≤ 92)
      (Average departures.toNat days.toNat)
      (average departures days) := by
  unfold average Average
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_mul] at hv ⊢
  simp at hv ⊢
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

theorem ordinary_exact (group frequent index : UInt64) :
    Assessment.Reply (1 ≤ group ∧ group ≤ 5 ∧ frequent ≤ 1 ∧ 1 ≤ index ∧ index ≤ 5)
      (Ordinary group.toNat (frequent = 1) index.toNat)
      (ordinary group frequent index) := by
  unfold ordinary Ordinary
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_add] at hv ⊢
  simp at hv ⊢ <;> omega

theorem classThree_exact (comparable authorized manual agreements alerts equipment familiarization
        communications : UInt64) :
    Assessment.Reply (comparable ≤ 1 ∧ authorized ≤ 1 ∧ manual ≤ 1 ∧ agreements ≤ 1 ∧ alerts ≤ 1 ∧
        equipment ≤ 1 ∧ familiarization ≤ 1 ∧ communications ≤ 1)
      (ClassThree (comparable = 1) (authorized = 1) (manual = 1) (agreements = 1) (alerts = 1) (equipment
        = 1) (familiarization = 1) (communications = 1))
      (classThree comparable authorized manual agreements alerts equipment familiarization
        communications) := by
  unfold classThree ClassThree
  apply Assessment.evaluate
  intro hv
  rfl

theorem groupA_exact (primary potassium matching total simultaneous : UInt64) :
    Assessment.Reply (matching ≤ 1 ∧ simultaneous ≤ 1)
      (GroupA primary.toNat potassium.toNat (matching = 1) total.toNat (simultaneous = 1))
      (groupA primary potassium matching total simultaneous) := by
  unfold groupA GroupA
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem groupB_exact (primary water matching : UInt64) :
    Assessment.Reply (matching ≤ 1)
      (GroupB primary.toNat water.toNat (matching = 1))
      (groupB primary water matching) := by
  unfold groupB GroupB
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem complement_exact (index vehicles firstA firstB second third water : UInt64) :
    Assessment.Reply (1 ≤ index ∧ index ≤ 5 ∧ 1 ≤ vehicles ∧ vehicles ≤ 3 ∧ firstA ≤ 1 ∧ firstB ≤ 1 ∧
        second ≤ 1 ∧ third ≤ 1)
      (Complement index.toNat vehicles.toNat (firstA = 1) (firstB = 1) (second = 1) (third = 1)
        water.toNat)
      (complement index vehicles firstA firstB second third water) := by
  unfold complement Complement
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem turret_exact (capacity rated fitted rate : UInt64) :
    Assessment.Reply (fitted ≤ 1)
      (Turret capacity.toNat rated.toNat (fitted = 1) rate.toNat)
      (turret capacity rated fitted rate) := by
  unfold turret Turret
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem agentRate_exact (hand turretRate : UInt64) :
    Assessment.Reply (turretRate ≤ 4294967295)
      (AgentRate hand.toNat turretRate.toNat)
      (agentRate hand turretRate) := by
  unfold agentRate AgentRate
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le] at hv ⊢
  simp at hv ⊢ <;> omega

theorem substitution_exact (authorized equivalent : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ equivalent ≤ 1)
      (Substitution (authorized = 1) (equivalent = 1))
      (substitution authorized equivalent) := by
  unfold substitution Substitution
  apply Assessment.evaluate
  intro hv
  rfl

theorem foam_exact (requiredWater capacity : UInt64) :
    Assessment.Reply (requiredWater ≤ 4294967295)
      (Foam requiredWater.toNat capacity.toNat)
      (foam requiredWater capacity) := by
  unfold foam Foam
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_mul] at hv ⊢
  simp at hv ⊢ <;> omega

theorem communications_exact (otherVehicles towerPresent towerContact towerOperating advisory stations :
        UInt64) :
    Assessment.Reply (otherVehicles ≤ 1 ∧ towerPresent ≤ 1 ∧ towerContact ≤ 1 ∧ towerOperating ≤ 1 ∧
        advisory ≤ 1 ∧ stations ≤ 1)
      (Communications (otherVehicles = 1) (towerPresent = 1) (towerContact = 1) (towerOperating = 1)
        (advisory = 1) (stations = 1))
      (communications otherVehicles towerPresent towerContact towerOperating advisory stations) := by
  unfold communications Communications
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem identification_exact (beacon contrast daytime nighttime : UInt64) :
    Assessment.Reply (beacon ≤ 1 ∧ contrast ≤ 1 ∧ daytime ≤ 1 ∧ nighttime ≤ 1)
      (Identification (beacon = 1) (contrast = 1) (daytime = 1) (nighttime = 1))
      (identification beacon contrast daytime nighttime) := by
  unfold identification Identification
  apply Assessment.evaluate
  intro hv
  rfl

theorem readiness_exact (capable freezing protectedEquipment : UInt64) :
    Assessment.Reply (capable ≤ 1 ∧ freezing ≤ 1 ∧ protectedEquipment ≤ 1)
      (Readiness (capable = 1) (freezing = 1) (protectedEquipment = 1))
      (readiness capable freezing protectedEquipment) := by
  unfold readiness Readiness
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem transition_exact (initialInput requiredOutputs referenceAfter : UInt64) :
    Assessment.Reply (initialInput ≤ 1 ∧ requiredOutputs ≤ 1 ∧ referenceAfter ≤ 1)
      (Transition (initialInput = 1) (requiredOutputs = 1) (referenceAfter = 1))
      (transition initialInput requiredOutputs referenceAfter) := by
  unfold transition Transition
  apply Assessment.evaluate
  intro hv
  rfl

theorem outputTest_exact (basisPoints : UInt64) :
    Assessment.Reply (basisPoints ≤ 10000)
      (OutputTest basisPoints.toNat)
      (outputTest basisPoints) := by
  unfold outputTest OutputTest
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le] at hv ⊢
  simp at hv ⊢ <;> omega

theorem agentChange_exact (verified formulation pressureAdjustment : UInt64) :
    Assessment.Reply (verified ≤ 1 ∧ formulation ≤ 1 ∧ pressureAdjustment ≤ 1)
      (AgentChange (verified = 1) (formulation = 1) (pressureAdjustment = 1))
      (agentChange verified formulation pressureAdjustment) := by
  unfold agentChange AgentChange
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem guidance_exact (onBoard directLink : UInt64) :
    Assessment.Reply (onBoard ≤ 1 ∧ directLink ≤ 1)
      (Guidance (onBoard = 1) (directLink = 1))
      (guidance onBoard directLink) := by
  unfold guidance Guidance
  apply Assessment.evaluate
  intro hv
  rfl

theorem roads_exact (maintained supportsVehicles allWeather : UInt64) :
    Assessment.Reply (maintained ≤ 1 ∧ supportsVehicles ≤ 1 ∧ allWeather ≤ 1)
      (Roads (maintained = 1) (supportsVehicles = 1) (allWeather = 1))
      (roads maintained supportsVehicles allWeather) := by
  unfold roads Roads
  apply Assessment.evaluate
  intro hv
  rfl

theorem schedule (g departures days i : UInt64) (xs : List Nat)
    (hg : 1 ≤ g ∧ g ≤ 5) (hd : 89 ≤ days ∧ days ≤ 92) (hi : 1 ≤ i ∧ i ≤ 5)
    (hcount : departures.toNat = xs.count g.toNat) :
    (ordinary g (if average departures days = 1 then 1 else 0) i = 1 ↔
      i.toNat = if xs.count g.toNat / days.toNat ≥ 5 then g.toNat else max 1 (g.toNat - 1)) := by
  have ha := (average_exact departures days).2.1
  simp only [hd, true_and, Average, hcount] at ha
  by_cases h : average departures days = 1
  · rw [ite_eq_left h, ite_eq_left (ha.mp h), (ordinary_exact _ _ _).2.1]
    simp [Ordinary, hg.1, hg.2, hi.1, hi.2]
  · rw [ite_eq_right h, ite_eq_right (mt ha.mpr h), (ordinary_exact _ _ _).2.1]
    simp [Ordinary, hg.1, hg.2, hi.1, hi.2]

theorem smaller_departures (g : Nat) (xs ys : List Nat) (h : ∀ x ∈ ys, x < g) :
    (xs ++ ys).count g = xs.count g := by
  have hn : g ∉ ys := fun hx => Nat.lt_irrefl _ (h _ hx)
  simp [List.count_append, List.count_eq_zero_of_not_mem hn]

end Demos.ATC.Fleet
