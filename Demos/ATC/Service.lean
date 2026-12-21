module

public import Demos.ATC.ServiceSpec

@[expose] public section

namespace Demos.ATC.Service

def avoid (prior area affected : UInt64) : UInt64 :=
  if prior ≤ 1 then
    if area ≠ affected ∧ prior = 1 then 1 else 2
  else 0

def emergency (onAirport routeNeeded protectedArea : UInt64) : UInt64 :=
  if onAirport ≤ 1 ∧ routeNeeded ≤ 1 ∧ protectedArea ≤ 1 then
    if (onAirport = 0 ∧ routeNeeded = 0) ∨ protectedArea = 1 then 1 else 2
  else 0

def monitoring (permitted observed : UInt64) : UInt64 :=
  if permitted ≤ 1 ∧ observed ≤ 1 then
    if permitted = 0 ∨ observed = 1 then 1 else 2
  else 0

def assist (needed available provided : UInt64) : UInt64 :=
  if needed ≤ 1 ∧ available ≤ 1 ∧ provided ≤ 1 then
    if needed = 0 ∨ available = 0 ∨ provided = 1 then 1 else 2
  else 0

def basis (trafficKnown airportKnown : UInt64) : UInt64 :=
  if trafficKnown ≤ 1 ∧ airportKnown ≤ 1 then
    if trafficKnown = 1 ∧ airportKnown = 1 then 1 else 2
  else 0

def preventive (agreement intervened corrective : UInt64) : UInt64 :=
  if agreement ≤ 1 ∧ intervened ≤ 1 ∧ corrective ≤ 1 then
    if agreement = 1 ∧ (intervened = 0 ∨ corrective = 1) then 1 else 2
  else 0

def traffic (groundObject recognizable clearPosition radarFormat displayUsed : UInt64) : UInt64 :=
  if groundObject ≤ 1 ∧ recognizable ≤ 1 ∧ clearPosition ≤ 1 ∧ radarFormat ≤ 1 ∧ displayUsed ≤ 1 then
    if (groundObject = 0 ∨ recognizable = 1) ∧ ((radarFormat = 1 ∧ displayUsed = 1) ∨ (radarFormat = 0 ∧
      clearPosition = 1)) then 1 else 2
  else 0

def abnormal (observed requested necessary informed : UInt64) : UInt64 :=
  if observed ≤ 1 ∧ requested ≤ 1 ∧ necessary ≤ 1 ∧ informed ≤ 1 then
    if observed = 0 ∨ (requested = 0 ∧ necessary = 0) ∨ informed = 1 then 1 else 2
  else 0

def speed (trafficPermits knots higherMinimum approved : UInt64) : UInt64 :=
  if trafficPermits ≤ 1 ∧ higherMinimum ≤ 1 ∧ approved ≤ 1 then
    if (trafficPermits = 0 ∨ (250 < knots ∧ higherMinimum = 0) ∨ approved = 1) ∧ (approved = 0 ∨ knots ≤
      250 ∨ higherMinimum = 1) then 1 else 2
  else 0

def maneuver (essential pilotRequest aerobatic agreement noHarm noReduction : UInt64) : UInt64 :=
  if essential ≤ 1 ∧ pilotRequest ≤ 1 ∧ aerobatic ≤ 1 ∧ agreement ≤ 1 ∧ noHarm ≤ 1 ∧ noReduction ≤ 1 then
    if essential = 1 ∨ (pilotRequest = 1 ∧ aerobatic = 1 ∧ agreement = 1 ∧ noHarm = 1 ∧ noReduction = 1)
      then 1 else 2
  else 0

def crossing (trafficPermits approved : UInt64) : UInt64 :=
  if trafficPermits ≤ 1 ∧ approved ≤ 1 then
    if trafficPermits = 0 ∨ approved = 1 then 1 else 2
  else 0

def contact (twoWay standby identified outside : UInt64) : UInt64 :=
  if twoWay ≤ 1 ∧ standby ≤ 1 ∧ identified ≤ 1 ∧ outside ≤ 1 then
    if outside = 0 ∧ (twoWay = 1 ∨ (standby = 1 ∧ identified = 1)) then 1 else 2
  else 0

def outside (serviceAvailable toldOutside : UInt64) : UInt64 :=
  if serviceAvailable ≤ 1 ∧ toldOutside ≤ 1 then
    if serviceAvailable = 1 ∨ toldOutside = 1 then 1 else 2
  else 0

def ash (present feasible departure requiredStop rolling : UInt64) : UInt64 :=
  if present ≤ 1 ∧ feasible ≤ 1 ∧ departure ≤ 1 ∧ requiredStop ≤ 1 ∧ rolling ≤ 1 then
    if present = 0 ∨ feasible = 0 ∨ (departure = 1 ∧ rolling = 1) ∨ (departure = 0 ∧ requiredStop = 0)
      then 1 else 2
  else 0

def tarmac (provided firstPractical disruption unableAdvised : UInt64) : UInt64 :=
  if provided ≤ 1 ∧ firstPractical ≤ 1 ∧ disruption ≤ 1 ∧ unableAdvised ≤ 1 then
    if (provided = 1 ∧ firstPractical = 1) ∨ (disruption = 1 ∧ unableAdvised = 1) then 1 else 2
  else 0

end Demos.ATC.Service
