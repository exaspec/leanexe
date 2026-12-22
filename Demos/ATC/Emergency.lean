module

public import Demos.ATC.EmergencySpec

@[expose] public section

namespace Demos.ATC.Emergency

def responder (equipped trainedBefore drillBefore trainingGap drillGap : UInt64) : UInt64 :=
  if equipped ≤ 1 ∧ trainedBefore ≤ 1 ∧ drillBefore ≤ 1 then
    if equipped = 1 ∧ trainedBefore = 1 ∧ drillBefore = 1 ∧ trainingGap < 12 ∧ drillGap < 12 then 1 else
      2
  else 0

def familiarity (airport aircraft safety communications appliances agents : UInt64) : UInt64 :=
  if airport ≤ 1 ∧ aircraft ≤ 1 ∧ safety ≤ 1 ∧ communications ≤ 1 ∧ appliances ≤ 1 ∧ agents ≤ 1 then
    if airport = 1 ∧ aircraft = 1 ∧ safety = 1 ∧ communications = 1 ∧ appliances = 1 ∧ agents = 1 then 1
      else 2
  else 0

def responseSubjects (evacuation firefighting structural cargo duties : UInt64) : UInt64 :=
  if evacuation ≤ 1 ∧ firefighting ≤ 1 ∧ structural ≤ 1 ∧ cargo ≤ 1 ∧ duties ≤ 1 then
    if evacuation = 1 ∧ firefighting = 1 ∧ structural = 1 ∧ cargo = 1 ∧ duties = 1 then 1 else 2
  else 0

def medical (available current beforeDuty minutes : UInt64) : UInt64 :=
  if available ≤ 1 ∧ current ≤ 1 ∧ beforeDuty ≤ 1 then
    if available = 1 ∧ current = 1 ∧ beforeDuty = 1 ∧ 2400 ≤ minutes then 1 else 2
  else 0

def medicalSubjects (bleeding resuscitation shock survey injuries internal transport burns triage :
      UInt64) : UInt64 :=
  if bleeding ≤ 1 ∧ resuscitation ≤ 1 ∧ shock ≤ 1 ∧ survey ≤ 1 ∧ injuries ≤ 1 ∧ internal ≤ 1 ∧ transport
      ≤ 1 ∧ burns ≤ 1 ∧ triage ≤ 1 then
    if bleeding = 1 ∧ resuscitation = 1 ∧ shock = 1 ∧ survey = 1 ∧ injuries = 1 ∧ internal = 1 ∧
      transport = 1 ∧ burns = 1 ∧ triage = 1 then 1 else 2
  else 0

def record (description dated kept continuous : UInt64) : UInt64 :=
  if description ≤ 1 ∧ dated ≤ 1 ∧ continuous ≤ 1 then
    if description = 1 ∧ dated = 1 ∧ (continuous = 1 ∨ 24 ≤ kept) then 1 else 2
  else 0

def staff (crews response rates : UInt64) : UInt64 :=
  if crews ≤ 1 ∧ response ≤ 1 ∧ rates ≤ 1 then
    if crews = 1 ∧ response = 1 ∧ rates = 1 then 1 else 2
  else 0

def alarm (procedures equipment siren alarmSystem alternativeApproved : UInt64) : UInt64 :=
  if procedures ≤ 1 ∧ equipment ≤ 1 ∧ siren ≤ 1 ∧ alarmSystem ≤ 1 ∧ alternativeApproved ≤ 1 then
    if procedures = 1 ∧ equipment = 1 ∧ (siren = 1 ∨ alarmSystem = 1 ∨ alternativeApproved = 1) then 1
      else 2
  else 0

def emergencyPlan (authorized developed maintained prompt network guidance indexResponse : UInt64) :
      UInt64 :=
  if authorized ≤ 1 ∧ developed ≤ 1 ∧ maintained ≤ 1 ∧ prompt ≤ 1 ∧ network ≤ 1 ∧ guidance ≤ 1 ∧
      indexResponse ≤ 1 then
    if authorized = 1 ∧ developed = 1 ∧ maintained = 1 ∧ prompt = 1 ∧ network = 1 ∧ guidance = 1 ∧
      indexResponse = 1 then 1 else 2
  else 0

def incidentPlans (aircraft bomb parking buildings fuel disasters : UInt64) : UInt64 :=
  if aircraft ≤ 1 ∧ bomb ≤ 1 ∧ parking ≤ 1 ∧ buildings ≤ 1 ∧ fuel ≤ 1 ∧ disasters ≤ 1 then
    if aircraft = 1 ∧ bomb = 1 ∧ parking = 1 ∧ buildings = 1 ∧ fuel = 1 ∧ disasters = 1 then 1 else 2
  else 0

def contingencies (materials unlawful lighting waterApplies water securityApplies consistent : UInt64) :
      UInt64 :=
  if materials ≤ 1 ∧ unlawful ≤ 1 ∧ lighting ≤ 1 ∧ waterApplies ≤ 1 ∧ water ≤ 1 ∧ securityApplies ≤ 1 ∧
      consistent ≤ 1 then
    if materials = 1 ∧ unlawful = 1 ∧ lighting = 1 ∧ (waterApplies = 0 ∨ water = 1) ∧ (securityApplies =
      0 ∨ consistent = 1) then 1 else 2
  else 0

def support (medicalPlan providers responders vehicles buildings crowd disabledAircraft : UInt64) :
      UInt64 :=
  if medicalPlan ≤ 1 ∧ providers ≤ 1 ∧ responders ≤ 1 ∧ vehicles ≤ 1 ∧ buildings ≤ 1 ∧ crowd ≤ 1 ∧
      disabledAircraft ≤ 1 then
    if medicalPlan = 1 ∧ providers = 1 ∧ responders = 1 ∧ vehicles = 1 ∧ buildings = 1 ∧ crowd = 1 ∧
      disabledAircraft = 1 then 1 else 2
  else 0

def coordination (survivors disabledAircraft alerts towerApplies tower : UInt64) : UInt64 :=
  if survivors ≤ 1 ∧ disabledAircraft ≤ 1 ∧ alerts ≤ 1 ∧ towerApplies ≤ 1 ∧ tower ≤ 1 then
    if survivors = 1 ∧ disabledAircraft = 1 ∧ alerts = 1 ∧ (towerApplies = 0 ∨ tower = 1) then 1 else 2
  else 0

def notification (recipients location persons otherInfo prompt : UInt64) : UInt64 :=
  if recipients ≤ 1 ∧ location ≤ 1 ∧ persons ≤ 1 ∧ otherInfo ≤ 1 ∧ prompt ≤ 1 then
    if recipients = 1 ∧ location = 1 ∧ persons = 1 ∧ otherInfo = 1 ∧ prompt = 1 then 1 else 2
  else 0

def significant (area traversable : UInt64) : UInt64 :=
  if area ≤ 4294967295 ∧ traversable ≤ 1 then
    if 16001 ≤ area ∧ traversable = 0 then 1 else 2
  else 0

def waterRescue (adjacent flightPaths area traversable provisions : UInt64) : UInt64 :=
  if adjacent ≤ 1 ∧ flightPaths ≤ 1 ∧ area ≤ 4294967295 ∧ traversable ≤ 1 ∧ provisions ≤ 1 then
    if adjacent = 0 ∨ flightPaths = 0 ∨ area ≤ 16000 ∨ traversable = 1 ∨ provisions = 1 then 1 else 2
  else 0

def capacity (persons capacityProvided : UInt64) : UInt64 :=
  if 1 ≤ persons ∧ persons ≤ 4294967295 then
    if persons ≤ capacityProvided then 1 else 2
  else 0

def participants (law rescue medicalParties tenants otherParties development assignments trained :
      UInt64) : UInt64 :=
  if law ≤ 1 ∧ rescue ≤ 1 ∧ medicalParties ≤ 1 ∧ tenants ≤ 1 ∧ otherParties ≤ 1 ∧ development ≤ 1 ∧
      assignments ≤ 1 ∧ trained ≤ 1 then
    if law = 1 ∧ rescue = 1 ∧ medicalParties = 1 ∧ tenants = 1 ∧ otherParties = 1 ∧ development = 1 ∧
      assignments = 1 ∧ trained = 1 then 1 else 2
  else 0

def reviewCycle (gap : UInt64) : UInt64 :=
  if gap ≤ 4294967295 then
    if gap ≤ 11 then 1 else 2
  else 0

def exercise (classOne gap : UInt64) : UInt64 :=
  if classOne ≤ 1 then
    if classOne = 0 ∨ gap ≤ 35 then 1 else 2
  else 0

end Demos.ATC.Emergency
