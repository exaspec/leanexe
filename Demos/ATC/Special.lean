module

public import Demos.ATC.SpecialSpec

@[expose] public section

namespace Demos.ATC.Special

def taxi (mode wheeled required groundTerms hoverTerms airTerms route destination avoidance heightNeeded
      limitGiven : UInt64) : UInt64 :=
  if 1 ≤ mode ∧ mode ≤ 3 ∧ wheeled ≤ 1 ∧ required ≤ 1 ∧ groundTerms ≤ 1 ∧ hoverTerms ≤ 1 ∧ airTerms ≤ 1 ∧
      route ≤ 1 ∧ destination ≤ 1 ∧ avoidance ≤ 1 ∧ heightNeeded ≤ 1 ∧ limitGiven ≤ 1 then
    if (mode = 1 ∧ groundTerms = 1 ∧ wheeled = 1) ∨
      (required = 1 ∧ (mode = 2 ∧ hoverTerms = 1 ∨ mode = 3 ∧ airTerms = 1 ∧ route = 1 ∧
        destination = 1 ∧ avoidance = 1 ∧ (limitGiven = 1 ∨ heightNeeded = 0))) then 1 else 2
  else 0

def proximity (small helicopter taxiing hover close : UInt64) : UInt64 :=
  if small ≤ 1 ∧ helicopter ≤ 1 ∧ taxiing ≤ 1 ∧ hover ≤ 1 ∧ close ≤ 1 then
    if close = 0 ∨ (small = 0 ∧ helicopter = 0) ∨ (taxiing = 0 ∧ hover = 0) then 1 else 2
  else 0

def permission (movement authorized airport active diverse requested reasonable clearance ownRisk caution
      : UInt64) : UInt64 :=
  if movement ≤ 1 ∧ authorized ≤ 1 ∧ airport ≤ 1 ∧ active ≤ 1 ∧ diverse ≤ 1 ∧ requested ≤ 1 ∧ reasonable
      ≤ 1 ∧ clearance ≤ 1 ∧ ownRisk ≤ 1 ∧ caution ≤ 1 then
    if caution = 1 ∧
      ((clearance = 1 ∧ ownRisk = 0 ∧ movement = 1 ∧ airport = 1 ∧ authorized = 1 ∧
        (diverse = 1 ∨ active = 0)) ∨
       (clearance = 0 ∧ ownRisk = 1 ∧ (movement = 0 ∨ authorized = 0 ∨ airport = 0) ∧
        requested = 1 ∧ reasonable = 1)) then 1 else 2
  else 0

def downwind (tail agreed requested point direction : UInt64) : UInt64 :=
  if agreed ≤ 1 ∧ requested ≤ 1 ∧ point ≤ 1 ∧ direction ≤ 1 then
    if tail ≤ 50 ∨ agreed = 1 ∨ (point = 1 ∧ direction = 1 ∧ requested = 1) then 1 else 2
  else 0

def pad (landing priorArrival stopped taxiedOff departedClear : UInt64) : UInt64 :=
  if landing ≤ 1 ∧ priorArrival ≤ 1 ∧ stopped ≤ 1 ∧ taxiedOff ≤ 1 ∧ departedClear ≤ 1 then
    if priorArrival = 0 ∧ departedClear = 1 ∨ priorArrival = 1 ∧ (taxiedOff = 1 ∨ stopped = 1 ∧ landing =
      1) then 1 else 2
  else 0

def simultaneous (feet conflict markings instructed : UInt64) : UInt64 :=
  if conflict ≤ 1 ∧ markings ≤ 1 ∧ instructed ≤ 1 then
    if conflict = 0 ∧ 200 ≤ feet ∧ (instructed = 1 ∨ markings = 1) then 1 else 2
  else 0

def waterDeparture (lead following feet airborne beyond turned landmarks : UInt64) : UInt64 :=
  if 1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ airborne ≤ 1 ∧ beyond ≤ 1 ∧ turned ≤ 1 ∧
      landmarks ≤ 1 then
    if airborne = 1 ∧ (turned = 1 ∨ beyond = 1 ∨ landmarks = 1 ∧ 1500 ≤ feet ∧
      (3000 ≤ feet ∨ lead = 1 ∧ following = 1) ∧
      (6000 ≤ feet ∨ lead < 3 ∧ following < 3)) then 1 else 2
  else 0

def waterArrival (lead following feet landing landed clear day landmarks : UInt64) : UInt64 :=
  if 1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ landing ≤ 1 ∧ landed ≤ 1 ∧ clear ≤ 1 ∧ day ≤ 1
      ∧ landmarks ≤ 1 then
    if landed = 1 ∧ (clear = 1 ∨ (landing = 1 ∧ day = 1 ∧ landmarks = 1 ∧
      lead < 3 ∧ following < 3 ∧ 2000 ≤ feet ∧ (following = 1 ∨ 2500 ≤ feet))) then 1 else 2
  else 0

end Demos.ATC.Special
