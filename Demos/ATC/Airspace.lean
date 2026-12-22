module

public import Demos.ATC.AirspaceSpec

@[expose] public section

namespace Demos.ATC.Airspace

def inbound (prior maintained : UInt64) : UInt64 :=
  if prior ≤ 1 ∧ maintained ≤ 1 then
    if prior = 1 ∧ maintained = 1 then 1 else 2
  else 0

def outbound (primary operatingTower withTower asInstructed withFacility asSoon : UInt64) : UInt64 :=
  if primary ≤ 1 ∧ operatingTower ≤ 1 ∧ withTower ≤ 1 ∧ asInstructed ≤ 1 ∧ withFacility ≤ 1 ∧ asSoon ≤ 1
      then
    if ((primary = 1 ∨ operatingTower = 1) ∧ withTower = 1 ∧ asInstructed = 1) ∨ (primary = 0 ∧
      operatingTower = 0 ∧ withFacility = 1 ∧ asSoon = 1) then 1 else 2
  else 0

def towerContact (operation tower height prior maintained otherInstruction : UInt64) : UInt64 :=
  if operation ≤ 1 ∧ tower ≤ 1 ∧ prior ≤ 1 ∧ maintained ≤ 1 ∧ otherInstruction ≤ 1 then
    if operation = 0 ∨ tower = 0 ∨ otherInstruction = 1 ∨ (maintained = 1 ∧ (2500 < height ∨ prior = 1))
      then 1 else 2
  else 0

def lost (flight vfr weather visual clearance : UInt64) : UInt64 :=
  if flight ≤ 1 ∧ vfr ≤ 1 ∧ weather ≤ 1 ∧ visual ≤ 1 ∧ clearance ≤ 1 then
    if flight = 1 ∧ vfr = 1 ∧ weather = 1 ∧ visual = 1 ∧ clearance = 1 then 1 else 2
  else 0

def instrument (otherwiseAuthorized visualConditions continuedVFR soon otherCompliance : UInt64) : UInt64
      :=
  if otherwiseAuthorized ≤ 1 ∧ visualConditions ≤ 1 ∧ continuedVFR ≤ 1 ∧ soon ≤ 1 ∧ otherCompliance ≤ 1
      then
    if otherwiseAuthorized = 1 ∨ (visualConditions = 1 ∧ continuedVFR = 1 ∧ soon = 1) ∨ (visualConditions
      = 0 ∧ otherCompliance = 1) then 1 else 2
  else 0

def untowered (fixed rightIndicated allRight allLeft avoids : UInt64) : UInt64 :=
  if fixed ≤ 1 ∧ rightIndicated ≤ 1 ∧ allRight ≤ 1 ∧ allLeft ≤ 1 ∧ avoids ≤ 1 then
    if (fixed = 1 ∧ ((rightIndicated = 1 ∧ allRight = 1) ∨ (rightIndicated = 0 ∧ allLeft = 1))) ∨ (fixed
      = 0 ∧ avoids = 1) then 1 else 2
  else 0

def flaps (training certification safety minimumSetting : UInt64) : UInt64 :=
  if training ≤ 1 ∧ certification ≤ 1 ∧ safety ≤ 1 ∧ minimumSetting ≤ 1 then
    if training = 1 ∨ certification = 1 ∨ safety = 1 ∨ minimumSetting = 1 then 1 else 2
  else 0

def pattern (applicable prescribed follows : UInt64) : UInt64 :=
  if applicable ≤ 1 ∧ prescribed ≤ 1 ∧ follows ≤ 1 then
    if applicable = 0 ∨ prescribed = 0 ∨ follows = 1 then 1 else 2
  else 0

def airplaneEntry (clouds height maintainedUntilSafe : UInt64) : UInt64 :=
  if clouds ≤ 1 ∧ maintainedUntilSafe ≤ 1 then
    if clouds = 1 ∨ (1500 ≤ height ∧ maintainedUntilSafe = 1) then 1 else 2
  else 0

def glide (served equipped closer fromFix fromIntercept onlyBracketing : UInt64) : UInt64 :=
  if served ≤ 1 ∧ equipped ≤ 1 ∧ closer ≤ 1 ∧ fromFix ≤ 1 ∧ fromIntercept ≤ 1 ∧ onlyBracketing ≤ 1 then
    if served = 0 ∨ equipped = 0 ∨ onlyBracketing = 1 ∨ (closer = 1 ∧ fromIntercept = 1) ∨ (closer = 0 ∧
      fromFix = 1) then 1 else 2
  else 0

def slope (maintained onlyBracketing : UInt64) : UInt64 :=
  if maintained ≤ 1 ∧ onlyBracketing ≤ 1 then
    if maintained = 1 ∨ onlyBracketing = 1 then 1 else 2
  else 0

def approach (airplane circling otherRequired left avoids : UInt64) : UInt64 :=
  if airplane ≤ 1 ∧ circling ≤ 1 ∧ otherRequired ≤ 1 ∧ left ≤ 1 ∧ avoids ≤ 1 then
    if circling = 1 ∨ otherRequired = 1 ∨ (airplane = 1 ∧ left = 1) ∨ (airplane = 0 ∧ avoids = 1) then 1
      else 2
  else 0

def climb (procedures covered otherProcedure clouds climbed : UInt64) : UInt64 :=
  if procedures ≤ 1 ∧ covered ≤ 1 ∧ otherProcedure ≤ 1 ∧ clouds ≤ 1 ∧ climbed ≤ 1 then
    if procedures = 1 ∧ (covered = 0 ∨ otherProcedure = 1 ∨ clouds = 1 ∨ climbed = 1) then 1 else 2
  else 0

def noise (assigned used safetyRequest reassigned usedNew : UInt64) : UInt64 :=
  if assigned ≤ 1 ∧ used ≤ 1 ∧ safetyRequest ≤ 1 ∧ reassigned ≤ 1 ∧ usedNew ≤ 1 then
    if assigned = 0 ∨ used = 1 ∨ (safetyRequest = 1 ∧ reassigned = 1 ∧ usedNew = 1) then 1 else 2
  else 0

def deviation (jurisdiction authorized covers effective : UInt64) : UInt64 :=
  if jurisdiction ≤ 1 ∧ authorized ≤ 1 ∧ covers ≤ 1 ∧ effective ≤ 1 then
    if jurisdiction = 1 ∧ authorized = 1 ∧ covers = 1 ∧ effective = 1 then 1 else 2
  else 0

def bravo (jurisdiction areaClearance received prior : UInt64) : UInt64 :=
  if jurisdiction ≤ 1 ∧ areaClearance ≤ 1 ∧ received ≤ 1 ∧ prior ≤ 1 then
    if jurisdiction = 1 ∧ areaClearance = 1 ∧ received = 1 ∧ prior = 1 then 1 else 2
  else 0

def floorRule (large turbine primary withinLimits otherAuthorization aboveOrAt : UInt64) : UInt64 :=
  if large ≤ 1 ∧ turbine ≤ 1 ∧ primary ≤ 1 ∧ withinLimits ≤ 1 ∧ otherAuthorization ≤ 1 ∧ aboveOrAt ≤ 1
      then
    if large = 0 ∨ turbine = 0 ∨ primary = 0 ∨ withinLimits = 0 ∨ otherAuthorization = 1 ∨ aboveOrAt = 1
      then 1 else 2
  else 0

def pilot (listed takeoffOrLanding privateOrHigher recreational sport student : UInt64) : UInt64 :=
  if listed ≤ 1 ∧ takeoffOrLanding ≤ 1 ∧ privateOrHigher ≤ 1 ∧ recreational ≤ 1 ∧ sport ≤ 1 ∧ student ≤ 1
      then
    if privateOrHigher = 1 ∨ ((listed = 0 ∨ takeoffOrLanding = 0) ∧ (recreational = 1 ∨ sport = 1 ∨
      student = 1)) then 1 else 2
  else 0

def navigation (ifr authorized vor tacan suitableRnav : UInt64) : UInt64 :=
  if ifr ≤ 1 ∧ authorized ≤ 1 ∧ vor ≤ 1 ∧ tacan ≤ 1 ∧ suitableRnav ≤ 1 then
    if ifr = 0 ∨ authorized = 1 ∨ vor = 1 ∨ tacan = 1 ∨ suitableRnav = 1 then 1 else 2
  else 0

def radio (authorized operable twoWay frequencies : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ operable ≤ 1 ∧ twoWay ≤ 1 ∧ frequencies ≤ 1 then
    if authorized = 1 ∨ (operable = 1 ∧ twoWay = 1 ∧ frequencies = 1) then 1 else 2
  else 0

def surveillance (classC areaAuthorization complies : UInt64) : UInt64 :=
  if classC ≤ 1 ∧ areaAuthorization ≤ 1 ∧ complies ≤ 1 then
    if (classC = 1 ∧ areaAuthorization = 1) ∨ complies = 1 then 1 else 2
  else 0

end Demos.ATC.Airspace
