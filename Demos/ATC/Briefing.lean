module

public import Demos.ATC.BriefingSpec

@[expose] public section

namespace Demos.ATC.Briefing

def source (instrument station millibars askedNearest : UInt64) : UInt64 :=
  if instrument ≤ 1 ∧ station ≤ 1 ∧ millibars ≤ 1 ∧ askedNearest ≤ 1 then
    if (instrument = 1 ∨ station = 1) ∧ (millibars = 0 ∨ askedNearest = 1) then 1 else 2
  else 0

def altimeter (military estimated labeled otherAirport identified : UInt64) : UInt64 :=
  if military ≤ 1 ∧ estimated ≤ 1 ∧ labeled ≤ 1 ∧ otherAirport ≤ 1 ∧ identified ≤ 1 then
    if (military = 0 ∨ estimated = 0 ∨ labeled = 1) ∧ (otherAirport = 0 ∨ identified = 1) then 1 else 2
  else 0

def outbound (specificRequest written scheduled givenSetting : UInt64) : UInt64 :=
  if specificRequest ≤ 1 ∧ written ≤ 1 ∧ scheduled ≤ 1 ∧ givenSetting ≤ 1 then
    if givenSetting = 1 ∨ (specificRequest = 0 ∧ (written = 1 ∨ scheduled = 1)) then 1 else 2
  else 0

def inbound (tower sequenced vectors timely : UInt64) : UInt64 :=
  if tower ≤ 1 ∧ sequenced ≤ 1 ∧ vectors ≤ 1 ∧ timely ≤ 1 then
    if timely = 1 ∨ (tower = 1 ∧ (sequenced = 1 ∨ vectors = 1)) then 1 else 2
  else 0

def falling (nonprecision rapid changes practical : UInt64) : UInt64 :=
  if nonprecision ≤ 1 ∧ rapid ≤ 1 ∧ changes ≤ 1 ∧ practical ≤ 1 then
    if nonprecision = 0 ∨ rapid = 0 ∨ changes = 0 ∨ practical = 1 then 1 else 2
  else 0

def obtain (otherSource instructed : UInt64) : UInt64 :=
  if otherSource ≤ 1 ∧ instructed ≤ 1 then
    if otherSource = 0 ∨ instructed = 1 then 1 else 2
  else 0

def windSource (dial shear automated : UInt64) : UInt64 :=
  if dial ≤ 1 ∧ shear ≤ 1 ∧ automated ≤ 1 then
    if dial = 1 ∨ shear = 1 ∨ automated = 1 then 1 else 2
  else 0

def timeRequest (requested provided : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ provided ≤ 1 then
    if requested = 0 ∨ provided = 1 then 1 else 2
  else 0

def outWeather (official ifr belowVfr belowTakeoff ceiling visibility : UInt64) : UInt64 :=
  if official ≤ 1 ∧ ifr ≤ 1 ∧ belowVfr ≤ 1 ∧ belowTakeoff ≤ 1 ∧ ceiling ≤ 1 ∧ visibility ≤ 1 then
    if official = 0 ∨ (belowVfr = 0 ∧ (ifr = 0 ∨ belowTakeoff = 0)) ∨ (ceiling = 1 ∧ visibility = 1) then
      1 else 2
  else 0

def density (usaf applicable advised : UInt64) : UInt64 :=
  if usaf ≤ 1 ∧ applicable ≤ 1 ∧ advised ≤ 1 then
    if applicable = 0 ∨ usaf = 1 ∨ advised = 1 then 1 else 2
  else 0

def taxiRoute (specific concise understandable : UInt64) : UInt64 :=
  if specific ≤ 1 ∧ concise ≤ 1 ∧ understandable ≤ 1 then
    if specific = 1 ∧ concise = 1 ∧ understandable = 1 then 1 else 2
  else 0

def shortNotice (arrival temporary permanent available reported numberAndWord : UInt64) : UInt64 :=
  if arrival ≤ 1 ∧ temporary ≤ 1 ∧ permanent ≤ 1 ∧ available ≤ 1 ∧ reported ≤ 1 ∧ numberAndWord ≤ 1 then
    if numberAndWord = 1 ∨ (arrival = 1 ∧ (reported = 1 ∨ (temporary = 0 ∧ permanent = 0))) ∨ (arrival =
      0 ∧ (temporary = 0 ∨ available = 1)) then 1 else 2
  else 0

def gateTime (applicable expected : UInt64) : UInt64 :=
  if applicable ≤ 1 ∧ expected ≤ 1 then
    if applicable = 0 ∨ expected = 1 then 1 else 2
  else 0

def startup (applicable engines ready : UInt64) : UInt64 :=
  if applicable ≤ 1 ∧ engines ≤ 1 ∧ ready ≤ 1 then
    if applicable = 0 ∨ engines = 1 ∨ ready = 1 then 1 else 2
  else 0

def delayArea (applicable request room traffic approved : UInt64) : UInt64 :=
  if applicable ≤ 1 ∧ request ≤ 1 ∧ room ≤ 1 ∧ traffic ≤ 1 ∧ approved ≤ 1 then
    if applicable = 0 ∨ request = 0 ∨ room = 0 ∨ traffic = 0 ∨ approved = 1 then 1 else 2
  else 0

def ended (applicable allNotified : UInt64) : UInt64 :=
  if applicable ≤ 1 ∧ allNotified ≤ 1 then
    if applicable = 0 ∨ allNotified = 1 then 1 else 2
  else 0

def frequency (sid published issued beacon : UInt64) : UInt64 :=
  if sid ≤ 1 ∧ published ≤ 1 ∧ issued ≤ 1 ∧ beacon ≤ 1 then
    if beacon = 1 ∧ (issued = 1 ∨ (sid = 1 ∧ published = 1)) then 1 else 2
  else 0

def milChange (ifr militaryTurbine transportCargo change : UInt64) : UInt64 :=
  if ifr ≤ 1 ∧ militaryTurbine ≤ 1 ∧ transportCargo ≤ 1 ∧ change ≤ 1 then
    if ifr = 0 ∨ militaryTurbine = 0 ∨ transportCargo = 1 ∨ change = 1 then 1 else 2
  else 0

def urgent (canOverride departure emergency : UInt64) : UInt64 :=
  if canOverride ≤ 1 ∧ departure ≤ 1 ∧ emergency ≤ 1 then
    if (canOverride = 1 ∧ departure = 1) ∨ (canOverride = 0 ∧ emergency = 1) then 1 else 2
  else 0

def formation (usafTower ifr military transportCargo inFormation : UInt64) : UInt64 :=
  if usafTower ≤ 1 ∧ ifr ≤ 1 ∧ military ≤ 1 ∧ transportCargo ≤ 1 ∧ inFormation ≤ 1 then
    if usafTower = 1 ∧ ifr = 1 ∧ military = 1 ∧ transportCargo = 1 ∧ inFormation = 1 then 1 else 2
  else 0

def contact (civil militaryTransportCargo aboutHalf further directed : UInt64) : UInt64 :=
  if civil ≤ 1 ∧ militaryTransportCargo ≤ 1 ∧ aboutHalf ≤ 1 ∧ further ≤ 1 ∧ directed ≤ 1 then
    if (civil = 0 ∧ militaryTransportCargo = 0) ∨ aboutHalf = 0 ∨ further = 1 ∨ directed = 1 then 1 else
      2
  else 0

def radio (transportCargo height radioChange beaconChange : UInt64) : UInt64 :=
  if transportCargo ≤ 1 ∧ radioChange ≤ 1 ∧ beaconChange ≤ 1 then
    if transportCargo = 1 ∨ 2500 ≤ height ∨ (radioChange = 0 ∧ beaconChange = 0) then 1 else 2
  else 0

def clearance (runwayFirst cleared military wind : UInt64) : UInt64 :=
  if runwayFirst ≤ 1 ∧ cleared ≤ 1 ∧ military ≤ 1 ∧ wind ≤ 1 then
    if runwayFirst = 1 ∧ cleared = 1 ∧ (military = 0 ∨ wind = 1) then 1 else 2
  else 0

def finalTraffic (inRange differentFrequency departureAdvised arrivalAdvised : UInt64) : UInt64 :=
  if inRange ≤ 1 ∧ differentFrequency ≤ 1 ∧ departureAdvised ≤ 1 ∧ arrivalAdvised ≤ 1 then
    if inRange = 0 ∨ (departureAdvised = 1 ∧ (differentFrequency = 0 ∨ arrivalAdvised = 1)) then 1 else 2
  else 0

def pattern (leftCircle specific : UInt64) : UInt64 :=
  if leftCircle ≤ 1 ∧ specific ≤ 1 then
    if specific = 1 ∨ leftCircle = 1 then 1 else 2
  else 0

def extraInfo (due supplied : UInt64) : UInt64 :=
  if due ≤ 1 ∧ supplied ≤ 1 then
    if due = 0 ∨ supplied = 1 then 1 else 2
  else 0

def fix (leg prominent recognizable : UInt64) : UInt64 :=
  if leg ≤ 1 ∧ prominent ≤ 1 ∧ recognizable ≤ 1 then
    if leg = 1 ∨ (prominent = 1 ∧ recognizable = 1) then 1 else 2
  else 0

def inWeather (ceilingLow visibilityLow ceiling visibility : UInt64) : UInt64 :=
  if ceilingLow ≤ 1 ∧ visibilityLow ≤ 1 ∧ ceiling ≤ 1 ∧ visibility ≤ 1 then
    if (ceilingLow = 0 ∧ visibilityLow = 0) ∨ (ceiling = 1 ∧ visibility = 1) then 1 else 2
  else 0

def forwardInfo (applicable agreement directive sent : UInt64) : UInt64 :=
  if applicable ≤ 1 ∧ agreement ≤ 1 ∧ directive ≤ 1 ∧ sent ≤ 1 then
    if applicable = 0 ∨ agreement = 1 ∨ directive = 1 ∨ sent = 1 then 1 else 2
  else 0

def changed (ceiling visibility belowCircling differsAtis differsForwarded currentIssued : UInt64) :
      UInt64 :=
  if belowCircling ≤ 1 ∧ differsAtis ≤ 1 ∧ differsForwarded ≤ 1 ∧ currentIssued ≤ 1 then
    if (1000 ≤ ceiling ∧ 3000 ≤ visibility ∧ belowCircling = 0) ∨ (differsAtis = 0 ∧ differsForwarded =
      0) ∨ currentIssued = 1 then 1 else 2
  else 0

end Demos.ATC.Briefing
