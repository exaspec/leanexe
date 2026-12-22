module

public import Demos.ATC.OperatorSpec

@[expose] public section

namespace Demos.ATC.Operator

def staffing (authorized sufficient qualified resources : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ sufficient ≤ 1 ∧ qualified ≤ 1 ∧ resources ≤ 1 then
    if authorized = 1 ∧ sufficient = 1 ∧ qualified = 1 ∧ resources = 1 then 1 else 2
  else 0

def training (beforeFirst gap : UInt64) : UInt64 :=
  if beforeFirst ≤ 1 then
    if beforeFirst = 1 ∧ gap < 12 then 1 else 2
  else 0

def curriculum (familiarization areaProcedures communications manualDuties otherSubjects : UInt64) :
      UInt64 :=
  if familiarization ≤ 1 ∧ areaProcedures ≤ 1 ∧ communications ≤ 1 ∧ manualDuties ≤ 1 ∧ otherSubjects ≤ 1
      then
    if familiarization = 1 ∧ areaProcedures = 1 ∧ communications = 1 ∧ manualDuties = 1 ∧ otherSubjects =
      1 then 1 else 2
  else 0

def communications (towerRadio advisoryFrequency unsafeReport : UInt64) : UInt64 :=
  if towerRadio ≤ 1 ∧ advisoryFrequency ≤ 1 ∧ unsafeReport ≤ 1 then
    if towerRadio = 1 ∧ advisoryFrequency = 1 ∧ unsafeReport = 1 then 1 else 2
  else 0

def specialties (rescue fuels inspections vehicles wildlife reporting safetySystem : UInt64) : UInt64 :=
  if rescue ≤ 1 ∧ fuels ≤ 1 ∧ inspections ≤ 1 ∧ vehicles ≤ 1 ∧ wildlife ≤ 1 ∧ reporting ≤ 1 ∧
      safetySystem ≤ 1 then
    if rescue = 1 ∧ fuels = 1 ∧ inspections = 1 ∧ vehicles = 1 ∧ wildlife = 1 ∧ reporting = 1 ∧
      safetySystem = 1 then 1 else 2
  else 0

def trainingRecord (dated described kept throughNow : UInt64) : UInt64 :=
  if dated ≤ 1 ∧ described ≤ 1 ∧ throughNow ≤ 1 then
    if dated = 1 ∧ described = 1 ∧ (24 ≤ kept ∨ throughNow = 1) then 1 else 2
  else 0

def delegation (authorized manualAssignment sufficientRecords : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ manualAssignment ≤ 1 ∧ sufficientRecords ≤ 1 then
    if authorized = 1 ∧ manualAssignment = 1 ∧ sufficientRecords = 1 then 1 else 2
  else 0

def mainCone (approved maintained visible night lighted : UInt64) : UInt64 :=
  if approved ≤ 1 ∧ maintained ≤ 1 ∧ visible ≤ 1 ∧ night ≤ 1 ∧ lighted ≤ 1 then
    if approved = 1 ∧ maintained = 1 ∧ visible = 1 ∧ (night = 0 ∨ lighted = 1) then 1 else 2
  else 0

def supplement (approved maintained atEnd onFinal beforeTakeoff night lighted : UInt64) : UInt64 :=
  if approved ≤ 1 ∧ maintained ≤ 1 ∧ atEnd ≤ 1 ∧ onFinal ≤ 1 ∧ beforeTakeoff ≤ 1 ∧ night ≤ 1 ∧ lighted ≤
      1 then
    if approved = 1 ∧ maintained = 1 ∧ (atEnd = 1 ∨ (onFinal = 1 ∧ beforeTakeoff = 1)) ∧ (night = 0 ∨
      lighted = 1) then 1 else 2
  else 0

def patternMarkers (servesUntowered rightTraffic approved maintained aroundCone circle strip pattern :
      UInt64) : UInt64 :=
  if servesUntowered ≤ 1 ∧ rightTraffic ≤ 1 ∧ approved ≤ 1 ∧ maintained ≤ 1 ∧ aroundCone ≤ 1 ∧ circle ≤ 1
      ∧ strip ≤ 1 ∧ pattern ≤ 1 then
    if servesUntowered = 0 ∨ rightTraffic = 0 ∨ (approved = 1 ∧ maintained = 1 ∧ aroundCone = 1 ∧ circle
      = 1 ∧ strip = 1 ∧ pattern = 1) then 1 else 2
  else 0

end Demos.ATC.Operator
