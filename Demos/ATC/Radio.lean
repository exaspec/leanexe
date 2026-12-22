module

public import Demos.ATC.RadioSpec

@[expose] public section

namespace Demos.ATC.Radio

def destination (same guidance named functionGiven : UInt64) : UInt64 :=
  if same ≤ 1 ∧ guidance ≤ 1 ∧ named ≤ 1 ∧ functionGiven ≤ 1 then
    if functionGiven = 1 ∧ ((named = 1 ∧ (guidance = 1 ∨ same = 0)) ∨ (named = 0 ∧ guidance = 0 ∧ same =
      1)) then 1 else 2
  else 0

def frequency (form ground121 fss departureKnown localKnown : UInt64) : UInt64 :=
  if 1 ≤ form ∧ form ≤ 3 ∧ ground121 ≤ 1 ∧ fss ≤ 1 ∧ departureKnown ≤ 1 ∧ localKnown ≤ 1 then
    if form = 1 ∨ (form = 2 ∧ ground121 = 1) ∨ (form = 3 ∧ (fss = 1 ∨ departureKnown = 1 ∨ localKnown =
      1)) then 1 else 2
  else 0

def timing (immediate trigger : UInt64) : UInt64 :=
  if immediate ≤ 1 ∧ trigger ≤ 1 then
    if immediate = 1 ∨ trigger = 1 then 1 else 2
  else 0

def voice (eram audio indicationCurrent : UInt64) : UInt64 :=
  if eram ≤ 1 ∧ audio ≤ 1 ∧ indicationCurrent ≤ 1 then
    if eram = 0 ∨ audio = 0 ∨ indicationCurrent = 1 then 1 else 2
  else 0

def monitor (onGround advantage coordinated : UInt64) : UInt64 :=
  if onGround ≤ 1 ∧ advantage ≤ 1 ∧ coordinated ≤ 1 then
    if onGround = 1 ∧ advantage = 1 ∧ coordinated = 1 then 1 else 2
  else 0

def retained (multiple stays identified myFrequency fullFrequency : UInt64) : UInt64 :=
  if multiple ≤ 1 ∧ stays ≤ 1 ∧ identified ≤ 1 ∧ myFrequency ≤ 1 ∧ fullFrequency ≤ 1 then
    if multiple = 0 ∨ stays = 0 ∨ (identified = 1 ∧ myFrequency = 1 ∧ fullFrequency = 1) then 1 else 2
  else 0

def relay (single phase change needed possible relayed : UInt64) : UInt64 :=
  if single ≤ 1 ∧ phase ≤ 1 ∧ change ≤ 1 ∧ needed ≤ 1 ∧ possible ≤ 1 ∧ relayed ≤ 1 then
    if single = 0 ∨ phase = 0 ∨ (change = 0 ∧ (needed = 0 ∨ possible = 0 ∨ relayed = 1)) then 1 else 2
  else 0

def remain (retain expects remainWords : UInt64) : UInt64 :=
  if retain ≤ 1 ∧ expects ≤ 1 ∧ remainWords ≤ 1 then
    if retain = 0 ∨ expects = 0 ∨ remainWords = 1 then 1 else 2
  else 0

def response (acknowledged hold readsBack correct identified : UInt64) : UInt64 :=
  if acknowledged ≤ 1 ∧ hold ≤ 1 ∧ readsBack ≤ 1 ∧ correct ≤ 1 ∧ identified ≤ 1 then
    if acknowledged = 1 ∧ (hold = 0 ∨ readsBack = 1) ∧ (readsBack = 0 ∨ (correct = 1 ∧ identified = 1))
      then 1 else 2
  else 0

def message (initial aircraft unit inOrder overDue replyObvious overSent : UInt64) : UInt64 :=
  if initial ≤ 1 ∧ aircraft ≤ 1 ∧ unit ≤ 1 ∧ inOrder ≤ 1 ∧ overDue ≤ 1 ∧ replyObvious ≤ 1 ∧ overSent ≤ 1
      then
    if aircraft = 1 ∧ (initial = 0 ∨ unit = 1) ∧ inOrder = 1 ∧ (overDue = 0 ∨ replyObvious = 1 ∨ overSent
      = 1) then 1 else 2
  else 0

def immediateMessage (short assured : UInt64) : UInt64 :=
  if short ≤ 1 ∧ assured ≤ 1 then
    if short = 1 ∧ assured = 1 then 1 else 2
  else 0

def abbreviation (usCivilRegistration established similar prefixAndLastThree : UInt64) : UInt64 :=
  if usCivilRegistration ≤ 1 ∧ established ≤ 1 ∧ similar ≤ 1 ∧ prefixAndLastThree ≤ 1 then
    if usCivilRegistration = 1 ∧ established = 1 ∧ similar = 0 ∧ prefixAndLastThree = 1 then 1 else 2
  else 0

def weight (category exceptionApplies spoken : UInt64) : UInt64 :=
  if 1 ≤ category ∧ category ≤ 3 ∧ exceptionApplies ≤ 1 ∧ 1 ≤ spoken ∧ spoken ≤ 3 then
    if (exceptionApplies = 1 ∧ spoken = 1) ∨ (exceptionApplies = 0 ∧ spoken = category) then 1 else 2
  else 0

def distinguish (full emphasis callSigns repeated pilotsAdvised : UInt64) : UInt64 :=
  if full ≤ 1 ∧ emphasis ≤ 1 ∧ callSigns ≤ 1 ∧ repeated ≤ 1 ∧ pilotsAdvised ≤ 1 then
    if full = 1 ∧ emphasis = 1 ∧ (callSigns = 0 ∨ repeated = 1) ∧ pilotsAdvised = 1 then 1 else 2
  else 0

def supervisor (duplicate similar simultaneous notified : UInt64) : UInt64 :=
  if duplicate ≤ 1 ∧ similar ≤ 1 ∧ simultaneous ≤ 1 ∧ notified ≤ 1 then
    if (duplicate = 0 ∧ similar = 0) ∨ simultaneous = 0 ∨ notified = 1 then 1 else 2
  else 0

def identity (established similar matchesInitial correct : UInt64) : UInt64 :=
  if established ≤ 1 ∧ similar ≤ 1 ∧ matchesInitial ≤ 1 ∧ correct ≤ 1 then
    if correct = 1 ∨ (established = 0 ∧ similar = 0 ∧ matchesInitial = 1) then 1 else 2
  else 0

def registration (prefixCode usedByPilot phonetic : UInt64) : UInt64 :=
  if 1 ≤ prefixCode ∧ prefixCode ≤ 3 ∧ usedByPilot ≤ 1 ∧ phonetic ≤ 1 then
    if phonetic = 1 ∧ (prefixCode = 1 ∨ (prefixCode = 2 ∧ usedByPilot = 1)) then 1 else 2
  else 0

def carrier (foreignFlight telephony correctNumber form clarity pilotDigits : UInt64) : UInt64 :=
  if foreignFlight ≤ 1 ∧ telephony ≤ 1 ∧ correctNumber ≤ 1 ∧ 1 ≤ form ∧ form ≤ 3 ∧ clarity ≤ 1 ∧
      pilotDigits ≤ 1 then
    if telephony = 1 ∧ correctNumber = 1 ∧ (form = 1 ∨ (form = 2 ∧ ((foreignFlight = 1 ∧ pilotDigits = 1)
      ∨ (foreignFlight = 0 ∧ clarity = 1)))) then 1 else 2
  else 0

def foreignRegistry (full placeholder mistakenPrefix : UInt64) : UInt64 :=
  if full ≤ 1 ∧ placeholder ≤ 1 ∧ mistakenPrefix ≤ 1 then
    if full = 1 ∧ (placeholder = 0 ∨ mistakenPrefix = 0) then 1 else 2
  else 0

def foreignService (listed telephony flightDigits countryService separate : UInt64) : UInt64 :=
  if listed ≤ 1 ∧ telephony ≤ 1 ∧ flightDigits ≤ 1 ∧ countryService ≤ 1 ∧ separate ≤ 1 then
    if (listed = 1 ∧ telephony = 1 ∧ flightDigits = 1) ∨ (listed = 0 ∧ countryService = 1 ∧ separate = 1)
      then 1 else 2
  else 0

def taxiId (initial usedByPilot tango number : UInt64) : UInt64 :=
  if initial ≤ 1 ∧ usedByPilot ≤ 1 ∧ tango ≤ 1 ∧ number ≤ 1 then
    if number = 1 ∧ (initial = 0 ∨ usedByPilot = 0 ∨ tango = 1) then 1 else 2
  else 0

def ambulance (carrierFlight usedByPilot medevac groupNumber registrationSpoken : UInt64) : UInt64 :=
  if carrierFlight ≤ 1 ∧ usedByPilot ≤ 1 ∧ medevac ≤ 1 ∧ groupNumber ≤ 1 ∧ registrationSpoken ≤ 1 then
    if (carrierFlight = 1 ∧ groupNumber = 1 ∧ (usedByPilot = 0 ∨ medevac = 1)) ∨ (carrierFlight = 0 ∧
      medevac = 1 ∧ registrationSpoken = 1) then 1 else 2
  else 0

def pilotName (special emergency : UInt64) : UInt64 :=
  if special ≤ 1 ∧ emergency ≤ 1 then
    if special = 1 ∨ emergency = 1 then 1 else 2
  else 0

def assignment (coordinator towerSeparation towerFlows coordinatorFlows : UInt64) : UInt64 :=
  if coordinator ≤ 1 ∧ towerSeparation ≤ 1 ∧ towerFlows ≤ 1 ∧ coordinatorFlows ≤ 1 then
    if towerSeparation = 1 ∧ ((coordinator = 1 ∧ coordinatorFlows = 1) ∨ (coordinator = 0 ∧ towerFlows =
      1)) then 1 else 2
  else 0

def associate (acted immediate : UInt64) : UInt64 :=
  if acted ≤ 1 ∧ immediate ≤ 1 then
    if acted = 0 ∨ immediate = 1 then 1 else 2
  else 0

def markings (computerDue computerDone stripDue stripDone : UInt64) : UInt64 :=
  if computerDue ≤ 1 ∧ computerDone ≤ 1 ∧ stripDue ≤ 1 ∧ stripDone ≤ 1 then
    if (computerDue = 0 ∨ computerDone = 1) ∧ (stripDue = 0 ∨ stripDone = 1) then 1 else 2
  else 0

end Demos.ATC.Radio
