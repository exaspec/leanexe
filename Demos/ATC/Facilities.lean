module

public import Demos.ATC.FacilitiesSpec

@[expose] public section

namespace Demos.ATC.Facilities

def care (approved maintained promptRepair : UInt64) : UInt64 :=
  if approved ≤ 1 ∧ maintained ≤ 1 ∧ promptRepair ≤ 1 then
    if approved = 1 ∧ maintained = 1 ∧ promptRepair = 1 then 1 else 2
  else 0

def edge (difference : UInt64) : UInt64 :=
  if difference ≤ 4294967295 then
    if difference ≤ 3000 then 1 else 2
  else 0

def hole (depth angle diameter : UInt64) : UInt64 :=
  if angle ≤ 90000 then
    if diameter ≤ 5000 ∨ (depth ≤ 3000 ∧ angle < 45000) then 1 else 2
  else 0

def paving (controlSafe noLooseMaterial drained noHazardousPonding : UInt64) : UInt64 :=
  if controlSafe ≤ 1 ∧ noLooseMaterial ≤ 1 ∧ drained ≤ 1 ∧ noHazardousPonding ≤ 1 then
    if controlSafe = 1 ∧ noLooseMaterial = 1 ∧ drained = 1 ∧ noHazardousPonding = 1 then 1 else 2
  else 0

def material (winter contaminant prompt practicable solvent soon directions : UInt64) : UInt64 :=
  if winter ≤ 1 ∧ contaminant ≤ 1 ∧ prompt ≤ 1 ∧ practicable ≤ 1 ∧ solvent ≤ 1 ∧ soon ≤ 1 ∧ directions ≤
      1 then
    if winter = 1 ∨ ((contaminant = 0 ∨ (prompt = 1 ∧ practicable = 1)) ∧ (solvent = 0 ∨ (soon = 1 ∧
      directions = 1))) then 1 else 2
  else 0

def slope (horizontal descent : UInt64) : UInt64 :=
  if descent ≤ 4294967295 then
    if descent * 2 ≤ horizontal then 1 else 2
  else 0

def unpaved (drainage compacted stable removal : UInt64) : UInt64 :=
  if drainage ≤ 1 ∧ compacted ≤ 1 ∧ stable ≤ 1 ∧ removal ≤ 1 then
    if drainage = 1 ∧ compacted = 1 ∧ stable = 1 ∧ removal = 1 then 1 else 2
  else 0

def depression (depth directional damage : UInt64) : UInt64 :=
  if directional ≤ 1 ∧ damage ≤ 1 then
    if depth ≤ 3000 ∨ (directional = 0 ∧ damage = 0) then 1 else 2
  else 0

def dimension (basis old authorized measured : UInt64) : UInt64 :=
  if 1 ≤ basis ∧ basis ≤ 2 then
    if (basis = 1 ∧ old ≤ measured) ∨ (basis = 2 ∧ authorized ≤ measured) then 1 else 2
  else 0

def safetyArea (cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage :
      UInt64) : UInt64 :=
  if cleared ≤ 1 ∧ graded ≤ 1 ∧ freeOfHazards ≤ 1 ∧ drained ≤ 1 ∧ snowEquipment ≤ 1 ∧ fireEquipment ≤ 1 ∧
      occasionalPassage ≤ 1 then
    if cleared = 1 ∧ graded = 1 ∧ freeOfHazards = 1 ∧ drained = 1 ∧ snowEquipment = 1 ∧ fireEquipment = 1
      ∧ occasionalPassage = 1 then 1 else 2
  else 0

def fixture (necessary mounting low point : UInt64) : UInt64 :=
  if necessary ≤ 1 ∧ mounting ≤ 1 ∧ low ≤ 1 then
    if necessary = 1 ∧ mounting = 1 ∧ low = 1 ∧ point ≤ 3000 then 1 else 2
  else 0

def marking (authorized minima centerline edges holds ils : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ minima ≤ 1 ∧ centerline ≤ 1 ∧ edges ≤ 1 ∧ holds ≤ 1 ∧ ils ≤ 1 then
    if authorized = 1 ∧ minima = 1 ∧ centerline = 1 ∧ edges = 1 ∧ holds = 1 ∧ ils = 1 then 1 else 2
  else 0

def signs (authorized routes holds ils : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ routes ≤ 1 ∧ holds ≤ 1 ∧ ils ≤ 1 then
    if authorized = 1 ∧ routes = 1 ∧ holds = 1 ∧ ils = 1 then 1 else 2
  else 0

def signLight (category route exception internal : UInt64) : UInt64 :=
  if 1 ≤ category ∧ category ≤ 4 ∧ route ≤ 1 ∧ exception ≤ 1 ∧ internal ≤ 1 then
    if exception = 1 ∨ (category = 3 ∧ route = 1) ∨ internal = 1 then 1 else 2
  else 0

def illumination (night belowVFR alaska visible depression system : UInt64) : UInt64 :=
  if night ≤ 1 ∧ belowVFR ≤ 1 ∧ alaska ≤ 1 ∧ visible ≤ 1 ∧ depression ≤ 90000 ∧ system ≤ 1 then
    if system = 1 ∨ (night = 0 ∧ belowVFR = 0 ∧ (alaska = 0 ∨ (visible = 1 ∧ depression ≤ 6000))) then 1
      else 2
  else 0

def taxiLights (centerLights centerReflectors edgeLights edgeReflectors : UInt64) : UInt64 :=
  if centerLights ≤ 1 ∧ centerReflectors ≤ 1 ∧ edgeLights ≤ 1 ∧ edgeReflectors ≤ 1 then
    if centerLights = 1 ∨ centerReflectors = 1 ∨ edgeLights = 1 ∨ edgeReflectors = 1 then 1 else 2
  else 0

def lights (authorized runway taxiway beacon approach outside obstructions : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ runway ≤ 1 ∧ taxiway ≤ 1 ∧ beacon ≤ 1 ∧ approach ≤ 1 ∧ outside ≤ 1 ∧ obstructions ≤
      1 then
    if authorized = 1 ∧ runway = 1 ∧ taxiway = 1 ∧ beacon = 1 ∧ (outside = 1 ∨ approach = 1) ∧
      obstructions = 1 then 1 else 2
  else 0

def upkeep (corrected unobscured visible accurate : UInt64) : UInt64 :=
  if corrected ≤ 1 ∧ unobscured ≤ 1 ∧ visible ≤ 1 ∧ accurate ≤ 1 then
    if corrected = 1 ∧ unobscured = 1 ∧ visible = 1 ∧ accurate = 1 then 1 else 2
  else 0

def interference (protectATC protectAircraft : UInt64) : UInt64 :=
  if protectATC ≤ 1 ∧ protectAircraft ≤ 1 then
    if protectATC = 1 ∧ protectAircraft = 1 then 1 else 2
  else 0

end Demos.ATC.Facilities
