module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Emergency

/-! Rescue personnel and airport emergency planning under 14 CFR Part 139.  Each result
concerns one provision on complete evidence for one applicable operation, person, course, plan,
or completed period.  The caller supplies independently determined coverage, qualifications,
judgments of practicability, source inventories, and gaps measured across the whole period of
applicability.  A qualifying occurrence ends a gap.  A later occurrence cannot shorten an
earlier gap.  The plan, response to an incident, vehicle assignment, and aircraft movement have
separate requirements. -/

/-- 139.319(i)(1–3).  Check each responder.  The elapsed gaps include all completed consecutive calendar
    months without the specified qualifying event. -/
def Responder (equipped trainedBefore drillBefore : Prop) (trainingGap drillGap : Nat) : Prop :=
  equipped ∧ trainedBefore ∧ drillBefore ∧ trainingGap < 12 ∧ drillGap < 12

/-- 139.319(i)(2)(i–vi).  Airport includes signs, markings, and lights.  Appliances include all required
    equipment, and agents include application of all required types. -/
def Familiarity (airport aircraft safety communications appliances agents : Prop) : Prop :=
  airport ∧ aircraft ∧ safety ∧ communications ∧ appliances ∧ agents

/-- 139.319(i)(2)(vii–xi).  The last item concerns assignments in the airport emergency plan.  Cargo
    hazards include dangerous goods. -/
def ResponseSubjects (evacuation firefighting structural cargo duties : Prop) : Prop :=
  evacuation ∧ firefighting ∧ structural ∧ cargo ∧ duties

/-- 139.319(i)(4).  One qualifying individual during a covered operation.  The threshold uses minutes of
    training.  Currency is an external determination. -/
def Medical (available current beforeDuty : Prop) (minutes : Nat) : Prop :=
  available ∧ current ∧ beforeDuty ∧ 2400 ≤ minutes

/-- 139.319(i)(4)(i–ix).  The injury component includes skull, spine, chest, and extremities.  The survey
    is the primary patient survey. -/
def MedicalSubjects (bleeding resuscitation shock survey injuries internal transport burns triage : Prop)
    : Prop :=
  bleeding ∧ resuscitation ∧ shock ∧ survey ∧ injuries ∧ internal ∧ transport ∧ burns ∧ triage

/-- 139.319(i)(5).  One record per individual and training completion.  Kept counts completed consecutive
    calendar months of uninterrupted retention.  Continuous means through the observation date. -/
def Record (description dated : Prop) (kept : Nat) (continuous : Prop) : Prop :=
  description ∧ dated ∧ (continuous ∨ 24 ≤ kept)

/-- 139.319(i)(6).  Staff available for all three requirements throughout the air carrier operation. -/
def Staff (crews response rates : Prop) : Prop :=
  crews ∧ response ∧ rates

/-- 139.319(i)(7).  Established and maintained means of alerting responders to existing and impending
    emergencies requiring assistance. -/
def Alarm (procedures equipment siren alarmSystem alternativeApproved : Prop) : Prop :=
  procedures ∧ equipment ∧ (siren ∨ alarmSystem ∨ alternativeApproved)

/-- 139.325(a).  An authorized plan to reduce harm to people and property.  Index response covers the
    largest aircraft in the required group to the extent practicable. -/
def EmergencyPlan (authorized developed maintained prompt network guidance indexResponse : Prop) : Prop
    :=
  authorized ∧ developed ∧ maintained ∧ prompt ∧ network ∧ guidance ∧ indexResponse

/-- 139.325(b)(1–5).  Bomb response includes designated aircraft parking.  Fuel fire covers farms and
    storage areas. -/
def IncidentPlans (aircraft bomb parking buildings fuel disasters : Prop) : Prop :=
  aircraft ∧ bomb ∧ parking ∧ buildings ∧ fuel ∧ disasters

/-- 139.325(b)(6–9), (i).  Unlawful interference includes sabotage and hijacking.  Lighting concerns
    movement area power loss.  Security consistency covers both specified items. -/
def Contingencies (materials unlawful lighting waterApplies water securityApplies consistent : Prop) :
    Prop :=
  materials ∧ unlawful ∧ lighting ∧ (waterApplies → water) ∧ (securityApplies → consistent)

/-- 139.325(c)(1–7).  Each input covers the required contents of one item.  Medical coverage includes
    transport and assistance for the largest aircraft reasonably expected, to the extent practicable. -/
def Support (medicalPlan providers responders vehicles buildings crowd disabledAircraft : Prop) : Prop :=
  medicalPlan ∧ providers ∧ responders ∧ vehicles ∧ buildings ∧ crowd ∧ disabledAircraft

/-- 139.325(d).  Survivor care includes marshalling and transport.  The last condition is coordination
    between the airport and the control tower. -/
def Coordination (survivors disabledAircraft alerts towerApplies tower : Prop) : Prop :=
  survivors ∧ disabledAircraft ∧ alerts ∧ (towerApplies → tower)

/-- 139.325(e).  The procedures cover every responsible party and each required fact as soon as it
    becomes available. -/
def Notification (recipients location persons otherInfo prompt : Prop) : Prop :=
  recipients ∧ location ∧ persons ∧ otherInfo ∧ prompt

/-- 139.325(f).  Significance of a body of water or marshland, measured in hundredths of an acre.  One
    quarter square mile equals 160 acres.  Traversable concerns conventional land rescue vehicles. -/
def Significant (area : Nat) (traversable : Prop) : Prop :=
  16000 < area ∧ ¬traversable

/-- 139.325(f).  For each body of water or marsh, the caller establishes adjacency, intersection with the
    specified carrier flight paths, and whether the plan covers rescue to the extent practicable. -/
def WaterRescue (adjacent flightPaths : Prop) (area : Nat) (traversable provisions : Prop) : Prop :=
  adjacent ∧ flightPaths ∧ 16000 < area ∧ ¬traversable → provisions

/-- 139.325(c)(1), (f).  Full capacity target only.  The applicable aircraft and the extent practicable
    are separate determinations.  Persons includes everyone on board. -/
def Capacity (persons capacityProvided : Nat) : Prop :=
  persons ≤ capacityProvided

/-- 139.325(g)(1–3).  Coordination covers all responsible parties.  Development includes participation to
    the extent practicable.  Instruction covers all airport personnel with plan duties. -/
def Participants (law rescue medicalParties tenants otherParties development assignments trained : Prop)
    : Prop :=
  law ∧ rescue ∧ medicalParties ∧ tenants ∧ otherParties ∧ development ∧ assignments ∧ trained

/-- 139.325(g)(4).  Longest completed run of consecutive calendar months without a qualifying review with
    all parties.  Each review covers duties and the accuracy of the information. -/
def ReviewCycle (gap : Nat) : Prop :=
  gap < 12

/-- 139.325(h).  Longest completed run of consecutive calendar months without a full-scale exercise
    during Class I applicability. -/
def Exercise (classOne : Prop) (gap : Nat) : Prop :=
  classOne → gap < 36

end Demos.ATC.Emergency
