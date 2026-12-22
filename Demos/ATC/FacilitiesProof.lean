module

public import Demos.ATC.Facilities

@[expose] public section

namespace Demos.ATC.Facilities

theorem care_exact (approved maintained promptRepair : UInt64) :
    Assessment.Reply (approved ≤ 1 ∧ maintained ≤ 1 ∧ promptRepair ≤ 1)
      (Care (approved = 1) (maintained = 1) (promptRepair = 1))
      (care approved maintained promptRepair) := by
  unfold care Care
  apply Assessment.evaluate
  intro hv
  rfl

theorem edge_exact (difference : UInt64) :
    Assessment.Reply (difference ≤ 4294967295)
      (Edge difference.toNat)
      (edge difference) := by
  unfold edge Edge
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le] at hv ⊢
  simp at hv ⊢ <;> omega

theorem hole_exact (depth angle diameter : UInt64) :
    Assessment.Reply (angle ≤ 90000)
      (Hole depth.toNat angle.toNat diameter.toNat)
      (hole depth angle diameter) := by
  unfold hole Hole
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at hv ⊢
  simp at hv ⊢ <;> omega

theorem paving_exact (controlSafe noLooseMaterial drained noHazardousPonding : UInt64) :
    Assessment.Reply (controlSafe ≤ 1 ∧ noLooseMaterial ≤ 1 ∧ drained ≤ 1 ∧ noHazardousPonding ≤ 1)
      (Paving (controlSafe = 1) (noLooseMaterial = 1) (drained = 1) (noHazardousPonding = 1))
      (paving controlSafe noLooseMaterial drained noHazardousPonding) := by
  unfold paving Paving
  apply Assessment.evaluate
  intro hv
  rfl

theorem material_exact (winter contaminant prompt practicable solvent soon directions : UInt64) :
    Assessment.Reply (winter ≤ 1 ∧ contaminant ≤ 1 ∧ prompt ≤ 1 ∧ practicable ≤ 1 ∧ solvent ≤ 1 ∧ soon ≤
        1 ∧ directions ≤ 1)
      (Material (winter = 1) (contaminant = 1) (prompt = 1) (practicable = 1) (solvent = 1) (soon = 1)
        (directions = 1))
      (material winter contaminant prompt practicable solvent soon directions) := by
  unfold material Material
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem slope_exact (horizontal descent : UInt64) :
    Assessment.Reply (descent ≤ 4294967295)
      (Slope horizontal.toNat descent.toNat)
      (slope horizontal descent) := by
  unfold slope Slope
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_mul] at hv ⊢
  simp at hv ⊢ <;> omega

theorem unpaved_exact (drainage compacted stable removal : UInt64) :
    Assessment.Reply (drainage ≤ 1 ∧ compacted ≤ 1 ∧ stable ≤ 1 ∧ removal ≤ 1)
      (Unpaved (drainage = 1) (compacted = 1) (stable = 1) (removal = 1))
      (unpaved drainage compacted stable removal) := by
  unfold unpaved Unpaved
  apply Assessment.evaluate
  intro hv
  rfl

theorem depression_exact (depth directional damage : UInt64) :
    Assessment.Reply (directional ≤ 1 ∧ damage ≤ 1)
      (Depression depth.toNat (directional = 1) (damage = 1))
      (depression depth directional damage) := by
  unfold depression Depression
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem dimension_exact (basis old authorized measured : UInt64) :
    Assessment.Reply (1 ≤ basis ∧ basis ≤ 2)
      (Dimension basis.toNat old.toNat authorized.toNat measured.toNat)
      (dimension basis old authorized measured) := by
  unfold dimension Dimension
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem safetyArea_exact (cleared graded freeOfHazards drained snowEquipment fireEquipment
        occasionalPassage : UInt64) :
    Assessment.Reply (cleared ≤ 1 ∧ graded ≤ 1 ∧ freeOfHazards ≤ 1 ∧ drained ≤ 1 ∧ snowEquipment ≤ 1 ∧
        fireEquipment ≤ 1 ∧ occasionalPassage ≤ 1)
      (SafetyArea (cleared = 1) (graded = 1) (freeOfHazards = 1) (drained = 1) (snowEquipment = 1)
        (fireEquipment = 1) (occasionalPassage = 1))
      (safetyArea cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage) :=
        by
  unfold safetyArea SafetyArea
  apply Assessment.evaluate
  intro hv
  rfl

theorem fixture_exact (necessary mounting low point : UInt64) :
    Assessment.Reply (necessary ≤ 1 ∧ mounting ≤ 1 ∧ low ≤ 1)
      (Fixture (necessary = 1) (mounting = 1) (low = 1) point.toNat)
      (fixture necessary mounting low point) := by
  unfold fixture Fixture
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem marking_exact (authorized minima centerline edges holds ils : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ minima ≤ 1 ∧ centerline ≤ 1 ∧ edges ≤ 1 ∧ holds ≤ 1 ∧ ils ≤ 1)
      (Marking (authorized = 1) (minima = 1) (centerline = 1) (edges = 1) (holds = 1) (ils = 1))
      (marking authorized minima centerline edges holds ils) := by
  unfold marking Marking
  apply Assessment.evaluate
  intro hv
  rfl

theorem signs_exact (authorized routes holds ils : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ routes ≤ 1 ∧ holds ≤ 1 ∧ ils ≤ 1)
      (Signs (authorized = 1) (routes = 1) (holds = 1) (ils = 1))
      (signs authorized routes holds ils) := by
  unfold signs Signs
  apply Assessment.evaluate
  intro hv
  rfl

theorem signLight_exact (category route exception internal : UInt64) :
    Assessment.Reply (1 ≤ category ∧ category ≤ 4 ∧ route ≤ 1 ∧ exception ≤ 1 ∧ internal ≤ 1)
      (SignLight category.toNat (route = 1) (exception = 1) (internal = 1))
      (signLight category route exception internal) := by
  unfold signLight SignLight
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem illumination_exact (night belowVFR alaska visible depression system : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ belowVFR ≤ 1 ∧ alaska ≤ 1 ∧ visible ≤ 1 ∧ depression ≤ 90000 ∧ system ≤
        1)
      (Illumination (night = 1) (belowVFR = 1) (alaska = 1) (visible = 1) depression.toNat (system = 1))
      (illumination night belowVFR alaska visible depression system) := by
  unfold illumination Illumination
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem taxiLights_exact (centerLights centerReflectors edgeLights edgeReflectors : UInt64) :
    Assessment.Reply (centerLights ≤ 1 ∧ centerReflectors ≤ 1 ∧ edgeLights ≤ 1 ∧ edgeReflectors ≤ 1)
      (TaxiLights (centerLights = 1) (centerReflectors = 1) (edgeLights = 1) (edgeReflectors = 1))
      (taxiLights centerLights centerReflectors edgeLights edgeReflectors) := by
  unfold taxiLights TaxiLights
  apply Assessment.evaluate
  intro hv
  rfl

theorem lights_exact (authorized runway taxiway beacon approach outside obstructions : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ runway ≤ 1 ∧ taxiway ≤ 1 ∧ beacon ≤ 1 ∧ approach ≤ 1 ∧ outside ≤ 1
        ∧ obstructions ≤ 1)
      (Lights (authorized = 1) (runway = 1) (taxiway = 1) (beacon = 1) (approach = 1) (outside = 1)
        (obstructions = 1))
      (lights authorized runway taxiway beacon approach outside obstructions) := by
  unfold lights Lights
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem upkeep_exact (corrected unobscured visible accurate : UInt64) :
    Assessment.Reply (corrected ≤ 1 ∧ unobscured ≤ 1 ∧ visible ≤ 1 ∧ accurate ≤ 1)
      (Upkeep (corrected = 1) (unobscured = 1) (visible = 1) (accurate = 1))
      (upkeep corrected unobscured visible accurate) := by
  unfold upkeep Upkeep
  apply Assessment.evaluate
  intro hv
  rfl

theorem interference_exact (protectATC protectAircraft : UInt64) :
    Assessment.Reply (protectATC ≤ 1 ∧ protectAircraft ≤ 1)
      (Interference (protectATC = 1) (protectAircraft = 1))
      (interference protectATC protectAircraft) := by
  unfold interference Interference
  apply Assessment.evaluate
  intro hv
  rfl

end Demos.ATC.Facilities
