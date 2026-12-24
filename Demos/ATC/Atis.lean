module

public import Demos.ATC.AtisSpec

@[expose] public section

namespace Demos.ATC.Atis

def letter (first last previous gap proposed : UInt64) : UInt64 :=
  if 1 ≤ first ∧ first ≤ 26 ∧ 1 ≤ last ∧ last ≤ 26 ∧ 1 ≤ previous ∧ previous ≤ 26 ∧ 1 ≤ proposed ∧
      proposed ≤ 26 then
    if first ≤ previous ∧ previous ≤ last ∧ (((43200 < gap ∨ previous = last) ∧ proposed = first) ∨ (gap
      ≤ 43200 ∧ previous ≠ last ∧ proposed = previous + 1)) then 1 else 2
  else 0

def recording (starts ends exceptionApplies checked : UInt64) : UInt64 :=
  if starts ≤ 1 ∧ ends ≤ 1 ∧ exceptionApplies ≤ 1 ∧ checked ≤ 1 then
    if checked = 1 ∧ ((starts = 1 ∧ ends = 1) ∨ exceptionApplies = 1) then 1 else 2
  else 0

def replaceMessage (newWeather worseBraking relevantChange replaced : UInt64) : UInt64 :=
  if newWeather ≤ 1 ∧ worseBraking ≤ 1 ∧ relevantChange ≤ 1 ∧ replaced ≤ 1 then
    if (newWeather = 0 ∧ worseBraking = 0 ∧ relevantChange = 0) ∨ replaced = 1 then 1 else 2
  else 0

def update (allFrequencies known included : UInt64) : UInt64 :=
  if allFrequencies ≤ 1 ∧ known ≤ 1 ∧ included ≤ 1 then
    if allFrequencies = 1 ∧ (known = 0 ∨ included = 1) then 1 else 2
  else 0

def confirm (correctCode asked : UInt64) : UInt64 :=
  if correctCode ≤ 1 ∧ asked ≤ 1 then
    if correctCode = 1 ∨ asked = 1 then 1 else 2
  else 0

def direct (weather runway procedures notices conditions : UInt64) : UInt64 :=
  if weather ≤ 1 ∧ runway ≤ 1 ∧ procedures ≤ 1 ∧ notices ≤ 1 ∧ conditions ≤ 1 then
    if weather = 1 ∧ runway = 1 ∧ procedures = 1 ∧ notices = 1 ∧ conditions = 1 then 1 else 2
  else 0

def item (directly rapid basic numbers acknowledged contained current changedBroadcast : UInt64) : UInt64
      :=
  if directly ≤ 1 ∧ rapid ≤ 1 ∧ basic ≤ 1 ∧ numbers ≤ 1 ∧ acknowledged ≤ 1 ∧ contained ≤ 1 ∧ current ≤ 1
      ∧ changedBroadcast ≤ 1 then
    if directly = 1 ∨ (rapid = 0 ∧ ((basic = 1 ∧ numbers = 1) ∨ (acknowledged = 1 ∧ ((contained = 1 ∧
      current = 1) ∨ changedBroadcast = 1)))) then 1 else 2
  else 0

def rapidChange (rapid announced : UInt64) : UInt64 :=
  if rapid ≤ 1 ∧ announced ≤ 1 then
    if rapid = 0 ∨ announced = 1 then 1 else 2
  else 0

def sky (ceiling visibility included : UInt64) : UInt64 :=
  if included ≤ 1 then
    if included = 1 ∨ (5000 < ceiling ∧ 5000 < visibility) then 1 else 2
  else 0

def runways (arrival instrumentMatches landingNamed departureOnly differs departureNamed : UInt64) :
      UInt64 :=
  if arrival ≤ 1 ∧ instrumentMatches ≤ 1 ∧ landingNamed ≤ 1 ∧ departureOnly ≤ 1 ∧ differs ≤ 1 ∧
      departureNamed ≤ 1 then
    if (arrival = 0 ∨ instrumentMatches = 1 ∨ landingNamed = 1) ∧ ((departureNamed = 1 ∧ (departureOnly =
      1 ∨ differs = 1)) ∨ (departureNamed = 0 ∧ departureOnly = 0 ∧ differs = 0)) then 1 else 2
  else 0

def shortened (temporary permanent days published warning word lengthFromNotice : UInt64) : UInt64 :=
  if temporary ≤ 1 ∧ permanent ≤ 1 ∧ published ≤ 1 ∧ warning ≤ 1 ∧ word ≤ 1 ∧ lengthFromNotice ≤ 1 then
    if (temporary = 0 ∧ (permanent = 0 ∨ (30 ≤ days ∧ published = 1))) ∨ (warning = 1 ∧ word = 1 ∧
      lengthFromNotice = 1) then 1 else 2
  else 0

def reminder (days manager noIncrease holdReminder acknowledgment : UInt64) : UInt64 :=
  if manager ≤ 1 ∧ noIncrease ≤ 1 ∧ holdReminder ≤ 1 ∧ acknowledgment ≤ 1 then
    if acknowledgment = 1 ∧ (holdReminder = 1 ∨ (manager = 1 ∧ noIncrease = 1 ∧ 60 ≤ days)) then 1 else 2
  else 0

def issueInfo (identification utc wind weather remarks approach closures notices hazards shear : UInt64)
      : UInt64 :=
  if identification ≤ 1 ∧ utc ≤ 1 ∧ wind ≤ 1 ∧ weather ≤ 1 ∧ remarks ≤ 1 ∧ approach ≤ 1 ∧ closures ≤ 1 ∧
      notices ≤ 1 ∧ hazards ≤ 1 ∧ shear ≤ 1 then
    if identification = 1 ∧ utc = 1 ∧ wind = 1 ∧ weather = 1 ∧ remarks = 1 ∧ approach = 1 ∧ closures = 1
      ∧ notices = 1 ∧ hazards = 1 ∧ shear = 1 then 1 else 2
  else 0

def illumination (elapsed timeAndPlace altitude color direction : UInt64) : UInt64 :=
  if timeAndPlace ≤ 1 ∧ altitude ≤ 1 ∧ color ≤ 1 ∧ direction ≤ 1 then
    if 3600 ≤ elapsed ∨ (timeAndPlace = 1 ∧ altitude = 1 ∧ color = 1 ∧ direction = 1) then 1 else 2
  else 0

def alert (nature location source timeKnown timeGiven diversion : UInt64) : UInt64 :=
  if nature ≤ 1 ∧ location ≤ 1 ∧ source ≤ 1 ∧ timeKnown ≤ 1 ∧ timeGiven ≤ 1 ∧ diversion ≤ 1 then
    if nature = 1 ∧ location = 1 ∧ source = 1 ∧ (timeKnown = 0 ∨ timeGiven = 1) ∧ diversion = 1 then 1
      else 2
  else 0

end Demos.ATC.Atis
