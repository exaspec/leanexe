module

public import Demos.ATC.Emergency

@[expose] public section

namespace Demos.ATC.Emergency

theorem responder_exact (equipped trainedBefore drillBefore trainingGap drillGap : UInt64) :
    Assessment.Reply (equipped ≤ 1 ∧ trainedBefore ≤ 1 ∧ drillBefore ≤ 1)
      (Responder (equipped = 1) (trainedBefore = 1) (drillBefore = 1) trainingGap.toNat drillGap.toNat)
      (responder equipped trainedBefore drillBefore trainingGap drillGap) := by
  unfold responder Responder
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem familiarity_exact (airport aircraft safety communications appliances agents : UInt64) :
    Assessment.Reply (airport ≤ 1 ∧ aircraft ≤ 1 ∧ safety ≤ 1 ∧ communications ≤ 1 ∧ appliances ≤ 1 ∧
        agents ≤ 1)
      (Familiarity (airport = 1) (aircraft = 1) (safety = 1) (communications = 1) (appliances = 1)
        (agents = 1))
      (familiarity airport aircraft safety communications appliances agents) := by
  unfold familiarity Familiarity
  apply Assessment.evaluate
  intro hv
  rfl

theorem responseSubjects_exact (evacuation firefighting structural cargo duties : UInt64) :
    Assessment.Reply (evacuation ≤ 1 ∧ firefighting ≤ 1 ∧ structural ≤ 1 ∧ cargo ≤ 1 ∧ duties ≤ 1)
      (ResponseSubjects (evacuation = 1) (firefighting = 1) (structural = 1) (cargo = 1) (duties = 1))
      (responseSubjects evacuation firefighting structural cargo duties) := by
  unfold responseSubjects ResponseSubjects
  apply Assessment.evaluate
  intro hv
  rfl

theorem medical_exact (available current beforeDuty minutes : UInt64) :
    Assessment.Reply (available ≤ 1 ∧ current ≤ 1 ∧ beforeDuty ≤ 1)
      (Medical (available = 1) (current = 1) (beforeDuty = 1) minutes.toNat)
      (medical available current beforeDuty minutes) := by
  unfold medical Medical
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem medicalSubjects_exact (bleeding resuscitation shock survey injuries internal transport burns
        triage : UInt64) :
    Assessment.Reply (bleeding ≤ 1 ∧ resuscitation ≤ 1 ∧ shock ≤ 1 ∧ survey ≤ 1 ∧ injuries ≤ 1 ∧ internal
        ≤ 1 ∧ transport ≤ 1 ∧ burns ≤ 1 ∧ triage ≤ 1)
      (MedicalSubjects (bleeding = 1) (resuscitation = 1) (shock = 1) (survey = 1) (injuries = 1)
        (internal = 1) (transport = 1) (burns = 1) (triage = 1))
      (medicalSubjects bleeding resuscitation shock survey injuries internal transport burns triage) :=
        by
  unfold medicalSubjects MedicalSubjects
  apply Assessment.evaluate
  intro hv
  rfl

theorem record_exact (description dated kept continuous : UInt64) :
    Assessment.Reply (description ≤ 1 ∧ dated ≤ 1 ∧ continuous ≤ 1)
      (Record (description = 1) (dated = 1) kept.toNat (continuous = 1))
      (record description dated kept continuous) := by
  unfold record Record
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem staff_exact (crews response rates : UInt64) :
    Assessment.Reply (crews ≤ 1 ∧ response ≤ 1 ∧ rates ≤ 1)
      (Staff (crews = 1) (response = 1) (rates = 1))
      (staff crews response rates) := by
  unfold staff Staff
  apply Assessment.evaluate
  intro hv
  rfl

theorem alarm_exact (procedures equipment siren alarmSystem alternativeApproved : UInt64) :
    Assessment.Reply (procedures ≤ 1 ∧ equipment ≤ 1 ∧ siren ≤ 1 ∧ alarmSystem ≤ 1 ∧ alternativeApproved
        ≤ 1)
      (Alarm (procedures = 1) (equipment = 1) (siren = 1) (alarmSystem = 1) (alternativeApproved = 1))
      (alarm procedures equipment siren alarmSystem alternativeApproved) := by
  unfold alarm Alarm
  apply Assessment.evaluate
  intro hv
  rfl

theorem emergencyPlan_exact (authorized developed maintained prompt network guidance indexResponse :
        UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ developed ≤ 1 ∧ maintained ≤ 1 ∧ prompt ≤ 1 ∧ network ≤ 1 ∧
        guidance ≤ 1 ∧ indexResponse ≤ 1)
      (EmergencyPlan (authorized = 1) (developed = 1) (maintained = 1) (prompt = 1) (network = 1)
        (guidance = 1) (indexResponse = 1))
      (emergencyPlan authorized developed maintained prompt network guidance indexResponse) := by
  unfold emergencyPlan EmergencyPlan
  apply Assessment.evaluate
  intro hv
  rfl

theorem incidentPlans_exact (aircraft bomb parking buildings fuel disasters : UInt64) :
    Assessment.Reply (aircraft ≤ 1 ∧ bomb ≤ 1 ∧ parking ≤ 1 ∧ buildings ≤ 1 ∧ fuel ≤ 1 ∧ disasters ≤ 1)
      (IncidentPlans (aircraft = 1) (bomb = 1) (parking = 1) (buildings = 1) (fuel = 1) (disasters = 1))
      (incidentPlans aircraft bomb parking buildings fuel disasters) := by
  unfold incidentPlans IncidentPlans
  apply Assessment.evaluate
  intro hv
  rfl

theorem contingencies_exact (materials unlawful lighting waterApplies water securityApplies consistent :
        UInt64) :
    Assessment.Reply (materials ≤ 1 ∧ unlawful ≤ 1 ∧ lighting ≤ 1 ∧ waterApplies ≤ 1 ∧ water ≤ 1 ∧
        securityApplies ≤ 1 ∧ consistent ≤ 1)
      (Contingencies (materials = 1) (unlawful = 1) (lighting = 1) (waterApplies = 1) (water = 1)
        (securityApplies = 1) (consistent = 1))
      (contingencies materials unlawful lighting waterApplies water securityApplies consistent) := by
  unfold contingencies Contingencies
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem support_exact (medicalPlan providers responders vehicles buildings crowd disabledAircraft :
        UInt64) :
    Assessment.Reply (medicalPlan ≤ 1 ∧ providers ≤ 1 ∧ responders ≤ 1 ∧ vehicles ≤ 1 ∧ buildings ≤ 1 ∧
        crowd ≤ 1 ∧ disabledAircraft ≤ 1)
      (Support (medicalPlan = 1) (providers = 1) (responders = 1) (vehicles = 1) (buildings = 1) (crowd =
        1) (disabledAircraft = 1))
      (support medicalPlan providers responders vehicles buildings crowd disabledAircraft) := by
  unfold support Support
  apply Assessment.evaluate
  intro hv
  rfl

theorem coordination_exact (survivors disabledAircraft alerts towerApplies tower : UInt64) :
    Assessment.Reply (survivors ≤ 1 ∧ disabledAircraft ≤ 1 ∧ alerts ≤ 1 ∧ towerApplies ≤ 1 ∧ tower ≤ 1)
      (Coordination (survivors = 1) (disabledAircraft = 1) (alerts = 1) (towerApplies = 1) (tower = 1))
      (coordination survivors disabledAircraft alerts towerApplies tower) := by
  unfold coordination Coordination
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem notification_exact (recipients location persons otherInfo prompt : UInt64) :
    Assessment.Reply (recipients ≤ 1 ∧ location ≤ 1 ∧ persons ≤ 1 ∧ otherInfo ≤ 1 ∧ prompt ≤ 1)
      (Notification (recipients = 1) (location = 1) (persons = 1) (otherInfo = 1) (prompt = 1))
      (notification recipients location persons otherInfo prompt) := by
  unfold notification Notification
  apply Assessment.evaluate
  intro hv
  rfl

theorem significant_exact (area traversable : UInt64) :
    Assessment.Reply (area ≤ 4294967295 ∧ traversable ≤ 1)
      (Significant area.toNat (traversable = 1))
      (significant area traversable) := by
  unfold significant Significant
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem waterRescue_exact (adjacent flightPaths area traversable provisions : UInt64) :
    Assessment.Reply (adjacent ≤ 1 ∧ flightPaths ≤ 1 ∧ area ≤ 4294967295 ∧ traversable ≤ 1 ∧ provisions ≤
        1)
      (WaterRescue (adjacent = 1) (flightPaths = 1) area.toNat (traversable = 1) (provisions = 1))
      (waterRescue adjacent flightPaths area traversable provisions) := by
  unfold waterRescue WaterRescue
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem capacity_exact (persons capacityProvided : UInt64) :
    Assessment.Reply (1 ≤ persons ∧ persons ≤ 4294967295)
      (Capacity persons.toNat capacityProvided.toNat)
      (capacity persons capacityProvided) := by
  unfold capacity Capacity
  apply Assessment.evaluate
  intro hv
  exact UInt64.le_iff_toNat_le

theorem participants_exact (law rescue medicalParties tenants otherParties development assignments
        trained : UInt64) :
    Assessment.Reply (law ≤ 1 ∧ rescue ≤ 1 ∧ medicalParties ≤ 1 ∧ tenants ≤ 1 ∧ otherParties ≤ 1 ∧
        development ≤ 1 ∧ assignments ≤ 1 ∧ trained ≤ 1)
      (Participants (law = 1) (rescue = 1) (medicalParties = 1) (tenants = 1) (otherParties = 1)
        (development = 1) (assignments = 1) (trained = 1))
      (participants law rescue medicalParties tenants otherParties development assignments trained) := by
  unfold participants Participants
  apply Assessment.evaluate
  intro hv
  rfl

theorem reviewCycle_exact (gap : UInt64) :
    Assessment.Reply (gap ≤ 4294967295)
      (ReviewCycle gap.toNat)
      (reviewCycle gap) := by
  unfold reviewCycle ReviewCycle
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le] at hv ⊢
  simp at hv ⊢ <;> omega

theorem exercise_exact (classOne gap : UInt64) :
    Assessment.Reply (classOne ≤ 1)
      (Exercise (classOne = 1) gap.toNat)
      (exercise classOne gap) := by
  unfold exercise Exercise
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Emergency
