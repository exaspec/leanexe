module

public import Demos.ATC.PilotSpec

@[expose] public section

namespace Demos.ATC.Pilot

def identifies (tail kind place visit toTail forKind atPlace onVisit valid : UInt64) : UInt64 :=
  if valid ≤ 1 then
    if tail = toTail ∧ kind = forKind ∧ place = atPlace ∧ visit = onVisit ∧ valid = 1 then 1 else 2
  else 0

def clearance (tower applicable received appropriate : UInt64) : UInt64 :=
  if tower ≤ 1 ∧ applicable ≤ 1 ∧ received ≤ 1 ∧ appropriate ≤ 1 then
    if tower = 0 ∨ applicable = 0 ∨ (received = 1 ∧ appropriate = 1) then 1 else 2
  else 0

def deviation (obtained differs amended emergency advisory : UInt64) : UInt64 :=
  if obtained ≤ 1 ∧ differs ≤ 1 ∧ amended ≤ 1 ∧ emergency ≤ 1 ∧ advisory ≤ 1 then
    if obtained = 0 ∨ differs = 0 ∨ amended = 1 ∨ emergency = 1 ∨ advisory = 1 then 1 else 2
  else 0

def clarify (uncertain requested immediate : UInt64) : UInt64 :=
  if uncertain ≤ 1 ∧ requested ≤ 1 ∧ immediate ≤ 1 then
    if uncertain = 0 ∨ (requested = 1 ∧ immediate = 1) then 1 else 2
  else 0

def instruction (controlled contrary emergency : UInt64) : UInt64 :=
  if controlled ≤ 1 ∧ contrary ≤ 1 ∧ emergency ≤ 1 then
    if controlled = 0 ∨ contrary = 0 ∨ emergency = 1 then 1 else 2
  else 0

def notify (deviated emergency advisory notified asap : UInt64) : UInt64 :=
  if deviated ≤ 1 ∧ emergency ≤ 1 ∧ advisory ≤ 1 ∧ notified ≤ 1 ∧ asap ≤ 1 then
    if deviated = 0 ∨ (emergency = 0 ∧ advisory = 0) ∨ (notified = 1 ∧ asap = 1) then 1 else 2
  else 0

def priority (priorityGiven requested detailed manager elapsed : UInt64) : UInt64 :=
  if priorityGiven ≤ 1 ∧ requested ≤ 1 ∧ detailed ≤ 1 ∧ manager ≤ 1 then
    if priorityGiven = 0 ∨ requested = 0 ∨ (detailed = 1 ∧ manager = 1 ∧ elapsed ≤ 172800) then 1 else 2
  else 0

def radar (other uses radarPurpose authorized : UInt64) : UInt64 :=
  if other ≤ 1 ∧ uses ≤ 1 ∧ radarPurpose ≤ 1 ∧ authorized ≤ 1 then
    if other = 0 ∨ uses = 0 ∨ radarPurpose = 0 ∨ authorized = 1 then 1 else 2
  else 0

def cancelPlan (classA vfrWeather : UInt64) : UInt64 :=
  if classA ≤ 1 ∧ vfrWeather ≤ 1 then
    if classA = 0 ∧ vfrWeather = 1 then 1 else 2
  else 0

def immediate (inFlight emergency urgent necessary : UInt64) : UInt64 :=
  if inFlight ≤ 1 ∧ emergency ≤ 1 ∧ urgent ≤ 1 ∧ necessary ≤ 1 then
    if inFlight = 1 ∧ emergency = 1 ∧ urgent = 1 ∧ necessary = 1 then 1 else 2
  else 0

def written (deviated requested writtenReport sentAdministrator : UInt64) : UInt64 :=
  if deviated ≤ 1 ∧ requested ≤ 1 ∧ writtenReport ≤ 1 ∧ sentAdministrator ≤ 1 then
    if deviated = 0 ∨ requested = 0 ∨ (writtenReport = 1 ∧ sentAdministrator = 1) then 1 else 2
  else 0

def care (navigation commercialSurface careless reckless endangers : UInt64) : UInt64 :=
  if navigation ≤ 1 ∧ commercialSurface ≤ 1 ∧ careless ≤ 1 ∧ reckless ≤ 1 ∧ endangers ≤ 1 then
    if (navigation = 0 ∧ commercialSurface = 0) ∨ (careless = 0 ∧ reckless = 0) ∨ endangers = 0 then 1
      else 2
  else 0

def preflight (ifr beyond allInformation weather fuel alternatives delays lengths : UInt64) : UInt64 :=
  if ifr ≤ 1 ∧ beyond ≤ 1 ∧ allInformation ≤ 1 ∧ weather ≤ 1 ∧ fuel ≤ 1 ∧ alternatives ≤ 1 ∧ delays ≤ 1 ∧
      lengths ≤ 1 then
    if allInformation = 1 ∧ lengths = 1 ∧ ((ifr = 0 ∧ beyond = 0) ∨ (weather = 1 ∧ fuel = 1 ∧
      alternatives = 1 ∧ delays = 1)) then 1 else 2
  else 0

def distance (manualRequired usedManual reliable elevation slope weight wind temperature : UInt64) :
      UInt64 :=
  if manualRequired ≤ 1 ∧ usedManual ≤ 1 ∧ reliable ≤ 1 ∧ elevation ≤ 1 ∧ slope ≤ 1 ∧ weight ≤ 1 ∧ wind ≤
      1 ∧ temperature ≤ 1 then
    if (manualRequired = 1 ∧ usedManual = 1) ∨ (manualRequired = 0 ∧ reliable = 1 ∧ elevation = 1 ∧ slope
      = 1 ∧ weight = 1 ∧ wind = 1 ∧ temperature = 1) then 1 else 2
  else 0

def duties (taxi takeoff landing requiredByCarrier performed essential : UInt64) : UInt64 :=
  if taxi ≤ 1 ∧ takeoff ≤ 1 ∧ landing ≤ 1 ∧ requiredByCarrier ≤ 1 ∧ performed ≤ 1 ∧ essential ≤ 1 then
    if (taxi = 0 ∧ takeoff = 0 ∧ landing = 0) ∨ (requiredByCarrier = 0 ∧ performed = 0) ∨ essential = 1
      then 1 else 2
  else 0

def distraction (taxi takeoff landing distracting interferes engaged permitted : UInt64) : UInt64 :=
  if taxi ≤ 1 ∧ takeoff ≤ 1 ∧ landing ≤ 1 ∧ distracting ≤ 1 ∧ interferes ≤ 1 ∧ engaged ≤ 1 ∧ permitted ≤
      1 then
    if (taxi = 0 ∧ takeoff = 0 ∧ landing = 0) ∨ (distracting = 0 ∧ interferes = 0) ∨ (engaged = 0 ∧
      permitted = 0) then 1 else 2
  else 0

def devices (flightTime atStation used allowed operations emergency safety employment approved : UInt64)
      : UInt64 :=
  if flightTime ≤ 1 ∧ atStation ≤ 1 ∧ used ≤ 1 ∧ allowed ≤ 1 ∧ operations ≤ 1 ∧ emergency ≤ 1 ∧ safety ≤
      1 ∧ employment ≤ 1 ∧ approved ≤ 1 then
    if flightTime = 0 ∨ atStation = 0 ∨ (used = 0 ∧ allowed = 0) ∨ ((operations = 1 ∨ emergency = 1 ∨
      safety = 1 ∨ employment = 1) ∧ approved = 1) then 1 else 2
  else 0

end Demos.ATC.Pilot
