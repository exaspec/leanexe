module

public import Demos.ATC.FleetSpec

@[expose] public section

namespace Demos.ATC.Fleet

def carrierPeriod (movement sample : UInt64) : UInt64 :=
  if movement ≤ 9223372036854775807 ∧ sample ≤ 9223372036854775807 then
    if movement ≤ sample + 900 ∧ sample ≤ movement + 900 then 1 else 2
  else 0

def lengthGroup (feet group : UInt64) : UInt64 :=
  if 1 ≤ feet ∧ feet ≤ 4294967295 ∧ 1 ≤ group ∧ group ≤ 5 then
    if (group = 1 ∧ feet < 90000) ∨ (group = 2 ∧ 90000 ≤ feet ∧ feet < 126000) ∨ (group = 3 ∧ 126000 ≤
      feet ∧ feet < 159000) ∨ (group = 4 ∧ 159000 ≤ feet ∧ feet < 200000) ∨ (group = 5 ∧ 200000 ≤ feet)
      then 1 else 2
  else 0

def average (departures days : UInt64) : UInt64 :=
  if 89 ≤ days ∧ days ≤ 92 then
    if 5 * days ≤ departures then 1 else 2
  else 0

def ordinary (group frequent index : UInt64) : UInt64 :=
  if 1 ≤ group ∧ group ≤ 5 ∧ frequent ≤ 1 ∧ 1 ≤ index ∧ index ≤ 5 then
    if (frequent = 1 ∧ index = group) ∨ (frequent = 0 ∧ ((group = 1 ∧ index = 1) ∨ index + 1 = group))
      then 1 else 2
  else 0

def classThree (comparable authorized manual agreements alerts equipment familiarization communications :
      UInt64) : UInt64 :=
  if comparable ≤ 1 ∧ authorized ≤ 1 ∧ manual ≤ 1 ∧ agreements ≤ 1 ∧ alerts ≤ 1 ∧ equipment ≤ 1 ∧
      familiarization ≤ 1 ∧ communications ≤ 1 then
    if comparable = 1 ∧ authorized = 1 ∧ manual = 1 ∧ agreements = 1 ∧ alerts = 1 ∧ equipment = 1 ∧
      familiarization = 1 ∧ communications = 1 then 1 else 2
  else 0

def groupA (primary potassium matching total simultaneous : UInt64) : UInt64 :=
  if matching ≤ 1 ∧ simultaneous ≤ 1 then
    if 500 ≤ primary ∨ (450 ≤ potassium ∧ 100 ≤ total ∧ matching = 1 ∧ simultaneous = 1) then 1 else 2
  else 0

def groupB (primary water matching : UInt64) : UInt64 :=
  if matching ≤ 1 then
    if 500 ≤ primary ∧ 1500 ≤ water ∧ matching = 1 then 1 else 2
  else 0

def complement (index vehicles firstA firstB second third water : UInt64) : UInt64 :=
  if 1 ≤ index ∧ index ≤ 5 ∧ 1 ≤ vehicles ∧ vehicles ≤ 3 ∧ firstA ≤ 1 ∧ firstB ≤ 1 ∧ second ≤ 1 ∧ third ≤
      1 then
    if (vehicles = 1 ∧ ((index = 1 ∧ firstA = 1) ∨ (index = 2 ∧ firstB = 1))) ∨ (vehicles = 2 ∧ second =
      1 ∧ ((index = 2 ∧ firstA = 1 ∧ 1500 ≤ water) ∨ (index = 3 ∧ firstB = 1 ∧ 3000 ≤ water))) ∨
      (vehicles = 3 ∧ firstA = 1 ∧ second = 1 ∧ third = 1 ∧ ((index = 3 ∧ 3000 ≤ water) ∨ (index = 4 ∧
      4000 ≤ water) ∨ (index = 5 ∧ 6000 ≤ water))) then 1 else 2
  else 0

def turret (capacity rated fitted rate : UInt64) : UInt64 :=
  if fitted ≤ 1 then
    if (capacity < 500 ∨ fitted = 1) ∧ (rated < 500 ∨ (fitted = 1 ∧ ((rated < 2000 ∧ 500 ≤ rate ∧ rate ≤
      1000) ∨ (2000 ≤ rated ∧ 600 ≤ rate ∧ rate ≤ 1200)))) then 1 else 2
  else 0

def agentRate (hand turretRate : UInt64) : UInt64 :=
  if turretRate ≤ 4294967295 then
    if 5 ≤ hand ∨ 16 ≤ turretRate then 1 else 2
  else 0

def substitution (authorized equivalent : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ equivalent ≤ 1 then
    if authorized = 1 ∧ equivalent = 1 then 1 else 2
  else 0

def foam (requiredWater capacity : UInt64) : UInt64 :=
  if requiredWater ≤ 4294967295 then
    if 2 * requiredWater ≤ capacity then 1 else 2
  else 0

def communications (otherVehicles towerPresent towerContact towerOperating advisory stations : UInt64) :
      UInt64 :=
  if otherVehicles ≤ 1 ∧ towerPresent ≤ 1 ∧ towerContact ≤ 1 ∧ towerOperating ≤ 1 ∧ advisory ≤ 1 ∧
      stations ≤ 1 then
    if otherVehicles = 1 ∧ (towerPresent = 0 ∨ towerContact = 1) ∧ ((towerPresent = 1 ∧ towerOperating =
      1) ∨ advisory = 1) ∧ stations = 1 then 1 else 2
  else 0

def identification (beacon contrast daytime nighttime : UInt64) : UInt64 :=
  if beacon ≤ 1 ∧ contrast ≤ 1 ∧ daytime ≤ 1 ∧ nighttime ≤ 1 then
    if beacon = 1 ∧ contrast = 1 ∧ daytime = 1 ∧ nighttime = 1 then 1 else 2
  else 0

def readiness (capable freezing protectedEquipment : UInt64) : UInt64 :=
  if capable ≤ 1 ∧ freezing ≤ 1 ∧ protectedEquipment ≤ 1 then
    if capable = 1 ∧ (freezing = 0 ∨ protectedEquipment = 1) then 1 else 2
  else 0

def transition (initialInput requiredOutputs referenceAfter : UInt64) : UInt64 :=
  if initialInput ≤ 1 ∧ requiredOutputs ≤ 1 ∧ referenceAfter ≤ 1 then
    if initialInput = 1 ∧ requiredOutputs = 1 ∧ referenceAfter = 1 then 1 else 2
  else 0

def outputTest (basisPoints : UInt64) : UInt64 :=
  if basisPoints ≤ 10000 then
    if 280 ≤ basisPoints ∧ basisPoints ≤ 350 then 1 else 2
  else 0

def agentChange (verified formulation pressureAdjustment : UInt64) : UInt64 :=
  if verified ≤ 1 ∧ formulation ≤ 1 ∧ pressureAdjustment ≤ 1 then
    if verified = 1 ∧ formulation = 0 ∧ pressureAdjustment = 0 then 1 else 2
  else 0

def guidance (onBoard directLink : UInt64) : UInt64 :=
  if onBoard ≤ 1 ∧ directLink ≤ 1 then
    if onBoard = 1 ∨ directLink = 1 then 1 else 2
  else 0

def roads (maintained supportsVehicles allWeather : UInt64) : UInt64 :=
  if maintained ≤ 1 ∧ supportsVehicles ≤ 1 ∧ allWeather ≤ 1 then
    if maintained = 1 ∧ supportsVehicles = 1 ∧ allWeather = 1 then 1 else 2
  else 0

end Demos.ATC.Fleet
