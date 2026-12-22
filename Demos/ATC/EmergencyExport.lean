module

public import Demos.ATC.EmergencyVerified
public import Verified.Call
public import Demos.ATC.EmergencyProof

@[expose] public section

namespace Demos.ATC.Emergency

open Wasm LeanExe.Pipeline


def responderCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (equipped trainedBefore drillBefore trainingGap drillGap : UInt64),
    let out := responder equipped trainedBefore drillBefore trainingGap drillGap
    Runs false env mod 2 store
      ([equipped, trainedBefore, drillBefore, trainingGap, drillGap].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem responder_call : responderCall compiled.module := by
  intro env store equipped trainedBefore drillBefore trainingGap drillGap
  have h := compiled.responder.pure env store (equipped, trainedBefore, drillBefore, trainingGap, drillGap)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def familiarityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (airport aircraft safety communications appliances agents : UInt64),
    let out := familiarity airport aircraft safety communications appliances agents
    Runs false env mod 3 store
      ([airport, aircraft, safety, communications, appliances, agents].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem familiarity_call : familiarityCall compiled.module := by
  intro env store airport aircraft safety communications appliances agents
  have h := compiled.familiarity.pure env store (airport, aircraft, safety, communications,
      appliances, agents)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def responseSubjectsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (evacuation firefighting structural cargo duties : UInt64),
    let out := responseSubjects evacuation firefighting structural cargo duties
    Runs false env mod 4 store
      ([evacuation, firefighting, structural, cargo, duties].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem responseSubjects_call : responseSubjectsCall compiled.module := by
  intro env store evacuation firefighting structural cargo duties
  have h := compiled.responseSubjects.pure env store (evacuation, firefighting, structural, cargo, duties)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def medicalCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (available current beforeDuty minutes : UInt64),
    let out := medical available current beforeDuty minutes
    Runs false env mod 5 store
      ([available, current, beforeDuty, minutes].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem medical_call : medicalCall compiled.module := by
  intro env store available current beforeDuty minutes
  have h := compiled.medical.pure env store (available, current, beforeDuty, minutes)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def medicalSubjectsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (bleeding resuscitation shock survey injuries internal transport burns triage : UInt64),
    let out := medicalSubjects bleeding resuscitation shock survey injuries internal transport burns triage
    Runs false env mod 6 store
      ([bleeding, resuscitation, shock, survey, injuries, internal, transport, burns,
      triage].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem medicalSubjects_call : medicalSubjectsCall compiled.module := by
  intro env store bleeding resuscitation shock survey injuries internal transport burns triage
  have h := compiled.medicalSubjects.pure env store (bleeding, resuscitation, shock, survey,
      injuries, internal, transport, burns, triage)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def recordCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (description dated kept continuous : UInt64),
    let out := record description dated kept continuous
    Runs false env mod 7 store
      ([description, dated, kept, continuous].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem record_call : recordCall compiled.module := by
  intro env store description dated kept continuous
  have h := compiled.record.pure env store (description, dated, kept, continuous)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def staffCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (crews response rates : UInt64),
    let out := staff crews response rates
    Runs false env mod 8 store
      ([crews, response, rates].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem staff_call : staffCall compiled.module := by
  intro env store crews response rates
  have h := compiled.staff.pure env store (crews, response, rates)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def alarmCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (procedures equipment siren alarmSystem alternativeApproved : UInt64),
    let out := alarm procedures equipment siren alarmSystem alternativeApproved
    Runs false env mod 9 store
      ([procedures, equipment, siren, alarmSystem,
      alternativeApproved].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem alarm_call : alarmCall compiled.module := by
  intro env store procedures equipment siren alarmSystem alternativeApproved
  have h := compiled.alarm.pure env store (procedures, equipment, siren, alarmSystem, alternativeApproved)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def emergencyPlanCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized developed maintained prompt network guidance indexResponse : UInt64),
    let out := emergencyPlan authorized developed maintained prompt network guidance indexResponse
    Runs false env mod 10 store
      ([authorized, developed, maintained, prompt, network, guidance,
      indexResponse].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem emergencyPlan_call : emergencyPlanCall compiled.module := by
  intro env store authorized developed maintained prompt network guidance indexResponse
  have h := compiled.emergencyPlan.pure env store (authorized, developed, maintained, prompt,
      network, guidance, indexResponse)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def incidentPlansCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (aircraft bomb parking buildings fuel disasters : UInt64),
    let out := incidentPlans aircraft bomb parking buildings fuel disasters
    Runs false env mod 11 store
      ([aircraft, bomb, parking, buildings, fuel, disasters].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem incidentPlans_call : incidentPlansCall compiled.module := by
  intro env store aircraft bomb parking buildings fuel disasters
  have h := compiled.incidentPlans.pure env store (aircraft, bomb, parking, buildings, fuel, disasters)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def contingenciesCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (materials unlawful lighting waterApplies water securityApplies consistent : UInt64),
    let out := contingencies materials unlawful lighting waterApplies water securityApplies consistent
    Runs false env mod 12 store
      ([materials, unlawful, lighting, waterApplies, water, securityApplies,
      consistent].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem contingencies_call : contingenciesCall compiled.module := by
  intro env store materials unlawful lighting waterApplies water securityApplies consistent
  have h := compiled.contingencies.pure env store (materials, unlawful, lighting, waterApplies,
      water, securityApplies, consistent)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def supportCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (medicalPlan providers responders vehicles buildings crowd disabledAircraft : UInt64),
    let out := support medicalPlan providers responders vehicles buildings crowd disabledAircraft
    Runs false env mod 13 store
      ([medicalPlan, providers, responders, vehicles, buildings, crowd,
      disabledAircraft].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem support_call : supportCall compiled.module := by
  intro env store medicalPlan providers responders vehicles buildings crowd disabledAircraft
  have h := compiled.support.pure env store (medicalPlan, providers, responders, vehicles,
      buildings, crowd, disabledAircraft)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def coordinationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (survivors disabledAircraft alerts towerApplies tower : UInt64),
    let out := coordination survivors disabledAircraft alerts towerApplies tower
    Runs false env mod 14 store
      ([survivors, disabledAircraft, alerts, towerApplies, tower].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem coordination_call : coordinationCall compiled.module := by
  intro env store survivors disabledAircraft alerts towerApplies tower
  have h := compiled.coordination.pure env store (survivors, disabledAircraft, alerts, towerApplies, tower)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def notificationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (recipients location persons otherInfo prompt : UInt64),
    let out := notification recipients location persons otherInfo prompt
    Runs false env mod 15 store
      ([recipients, location, persons, otherInfo, prompt].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem notification_call : notificationCall compiled.module := by
  intro env store recipients location persons otherInfo prompt
  have h := compiled.notification.pure env store (recipients, location, persons, otherInfo, prompt)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def significantCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (area traversable : UInt64),
    let out := significant area traversable
    Runs false env mod 16 store
      ([area, traversable].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem significant_call : significantCall compiled.module := by
  intro env store area traversable
  have h := compiled.significant.pure env store (area, traversable)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def waterRescueCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (adjacent flightPaths area traversable provisions : UInt64),
    let out := waterRescue adjacent flightPaths area traversable provisions
    Runs false env mod 17 store
      ([adjacent, flightPaths, area, traversable, provisions].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem waterRescue_call : waterRescueCall compiled.module := by
  intro env store adjacent flightPaths area traversable provisions
  have h := compiled.waterRescue.pure env store (adjacent, flightPaths, area, traversable, provisions)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def capacityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (persons capacityProvided : UInt64),
    let out := capacity persons capacityProvided
    Runs false env mod 18 store
      ([persons, capacityProvided].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem capacity_call : capacityCall compiled.module := by
  intro env store persons capacityProvided
  have h := compiled.capacity.pure env store (persons, capacityProvided)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def participantsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (law rescue medicalParties tenants otherParties development assignments trained : UInt64),
    let out := participants law rescue medicalParties tenants otherParties development assignments trained
    Runs false env mod 19 store
      ([law, rescue, medicalParties, tenants, otherParties, development, assignments,
      trained].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem participants_call : participantsCall compiled.module := by
  intro env store law rescue medicalParties tenants otherParties development assignments trained
  have h := compiled.participants.pure env store (law, rescue, medicalParties, tenants,
      otherParties, development, assignments, trained)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def reviewCycleCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (gap : UInt64),
    let out := reviewCycle gap
    Runs false env mod 20 store
      ([gap].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem reviewCycle_call : reviewCycleCall compiled.module := by
  intro env store gap
  have h := compiled.reviewCycle.pure env store (gap)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def exerciseCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (classOne gap : UInt64),
    let out := exercise classOne gap
    Runs false env mod 21 store
      ([classOne, gap].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem exercise_call : exerciseCall compiled.module := by
  intro env store classOne gap
  have h := compiled.exercise.pure env store (classOne, gap)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "responder", 2), (0, "familiarity", 3),
      (0, "responseSubjects", 4), (0, "medical", 5), (0, "medicalSubjects", 6), (0, "record", 7),
      (0, "staff", 8), (0, "alarm", 9), (0, "emergencyPlan", 10), (0, "incidentPlans", 11),
      (0, "contingencies", 12), (0, "support", 13), (0, "coordination", 14),
      (0, "notification", 15), (0, "significant", 16), (0, "waterRescue", 17),
      (0, "capacity", 18), (0, "participants", 19), (0, "reviewCycle", 20),
      (0, "exercise", 21),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "responder" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "familiarity" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "responseSubjects" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "medical" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "medicalSubjects" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 9 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "record" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "staff" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "alarm" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "emergencyPlan" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "incidentPlans" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "contingencies" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "support" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "coordination" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "notification" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "significant" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "waterRescue" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "capacity" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "participants" = some 19 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "reviewCycle" = some 20 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 1 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "exercise" = some 21 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    responderCall mod ∧ familiarityCall mod ∧ responseSubjectsCall mod ∧ medicalCall mod ∧
      medicalSubjectsCall mod ∧ recordCall mod ∧ staffCall mod ∧ alarmCall mod ∧
      emergencyPlanCall mod ∧ incidentPlansCall mod ∧ contingenciesCall mod ∧ supportCall mod ∧
      coordinationCall mod ∧ notificationCall mod ∧ significantCall mod ∧ waterRescueCall mod ∧
      capacityCall mod ∧ participantsCall mod ∧ reviewCycleCall mod ∧ exerciseCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, responder_call, familiarity_call, responseSubjects_call, medical_call,
      medicalSubjects_call, record_call, staff_call, alarm_call, emergencyPlan_call,
      incidentPlans_call, contingencies_call, support_call, coordination_call,
      notification_call, significant_call, waterRescue_call, capacity_call, participants_call,
      reviewCycle_call, exercise_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (equipped trainedBefore drillBefore trainingGap drillGap : UInt64),
      Runs false env m 2 store
        ([equipped, trainedBefore, drillBefore, trainingGap, drillGap].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (equipped ≤ 1 ∧ trainedBefore ≤ 1 ∧ drillBefore ≤ 1)
      (Responder (equipped = 1) (trainedBefore = 1) (drillBefore = 1) trainingGap.toNat
              drillGap.toNat) r)) ∧
    (∀ (airport aircraft safety communications appliances agents : UInt64),
      Runs false env m 3 store
        ([airport, aircraft, safety, communications, appliances, agents].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (airport ≤ 1 ∧ aircraft ≤ 1 ∧ safety ≤ 1 ∧ communications ≤ 1 ∧ appliances ≤ 1
              ∧ agents ≤ 1)
      (Familiarity (airport = 1) (aircraft = 1) (safety = 1) (communications = 1) (appliances =
              1) (agents = 1)) r)) ∧
    (∀ (evacuation firefighting structural cargo duties : UInt64),
      Runs false env m 4 store
        ([evacuation, firefighting, structural, cargo, duties].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (evacuation ≤ 1 ∧ firefighting ≤ 1 ∧ structural ≤ 1 ∧ cargo ≤ 1 ∧ duties ≤ 1)
      (ResponseSubjects (evacuation = 1) (firefighting = 1) (structural = 1) (cargo = 1) (duties
              = 1)) r)) ∧
    (∀ (available current beforeDuty minutes : UInt64),
      Runs false env m 5 store
        ([available, current, beforeDuty, minutes].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (available ≤ 1 ∧ current ≤ 1 ∧ beforeDuty ≤ 1)
      (Medical (available = 1) (current = 1) (beforeDuty = 1) minutes.toNat) r)) ∧
    (∀ (bleeding resuscitation shock survey injuries internal transport burns triage : UInt64),
      Runs false env m 6 store
        ([bleeding, resuscitation, shock, survey, injuries, internal, transport, burns,
      triage].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (bleeding ≤ 1 ∧ resuscitation ≤ 1 ∧ shock ≤ 1 ∧ survey ≤ 1 ∧ injuries ≤ 1 ∧
              internal ≤ 1 ∧ transport ≤ 1 ∧ burns ≤ 1 ∧ triage ≤ 1)
      (MedicalSubjects (bleeding = 1) (resuscitation = 1) (shock = 1) (survey = 1) (injuries =
              1) (internal = 1) (transport = 1) (burns = 1) (triage = 1)) r)) ∧
    (∀ (description dated kept continuous : UInt64),
      Runs false env m 7 store
        ([description, dated, kept, continuous].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (description ≤ 1 ∧ dated ≤ 1 ∧ continuous ≤ 1)
      (Record (description = 1) (dated = 1) kept.toNat (continuous = 1)) r)) ∧
    (∀ (crews response rates : UInt64),
      Runs false env m 8 store
        ([crews, response, rates].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (crews ≤ 1 ∧ response ≤ 1 ∧ rates ≤ 1)
      (Staff (crews = 1) (response = 1) (rates = 1)) r)) ∧
    (∀ (procedures equipment siren alarmSystem alternativeApproved : UInt64),
      Runs false env m 9 store
        ([procedures, equipment, siren, alarmSystem, alternativeApproved].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (procedures ≤ 1 ∧ equipment ≤ 1 ∧ siren ≤ 1 ∧ alarmSystem ≤ 1 ∧
              alternativeApproved ≤ 1)
      (Alarm (procedures = 1) (equipment = 1) (siren = 1) (alarmSystem = 1) (alternativeApproved
              = 1)) r)) ∧
    (∀ (authorized developed maintained prompt network guidance indexResponse : UInt64),
      Runs false env m 10 store
        ([authorized, developed, maintained, prompt, network, guidance, indexResponse].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ developed ≤ 1 ∧ maintained ≤ 1 ∧ prompt ≤ 1 ∧ network ≤ 1 ∧
              guidance ≤ 1 ∧ indexResponse ≤ 1)
      (EmergencyPlan (authorized = 1) (developed = 1) (maintained = 1) (prompt = 1) (network =
              1) (guidance = 1) (indexResponse = 1)) r)) ∧
    (∀ (aircraft bomb parking buildings fuel disasters : UInt64),
      Runs false env m 11 store
        ([aircraft, bomb, parking, buildings, fuel, disasters].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (aircraft ≤ 1 ∧ bomb ≤ 1 ∧ parking ≤ 1 ∧ buildings ≤ 1 ∧ fuel ≤ 1 ∧ disasters ≤
              1)
      (IncidentPlans (aircraft = 1) (bomb = 1) (parking = 1) (buildings = 1) (fuel = 1)
              (disasters = 1)) r)) ∧
    (∀ (materials unlawful lighting waterApplies water securityApplies consistent : UInt64),
      Runs false env m 12 store
        ([materials, unlawful, lighting, waterApplies, water, securityApplies,
      consistent].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (materials ≤ 1 ∧ unlawful ≤ 1 ∧ lighting ≤ 1 ∧ waterApplies ≤ 1 ∧ water ≤ 1 ∧
              securityApplies ≤ 1 ∧ consistent ≤ 1)
      (Contingencies (materials = 1) (unlawful = 1) (lighting = 1) (waterApplies = 1) (water =
              1) (securityApplies = 1) (consistent = 1)) r)) ∧
    (∀ (medicalPlan providers responders vehicles buildings crowd disabledAircraft : UInt64),
      Runs false env m 13 store
        ([medicalPlan, providers, responders, vehicles, buildings, crowd,
      disabledAircraft].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (medicalPlan ≤ 1 ∧ providers ≤ 1 ∧ responders ≤ 1 ∧ vehicles ≤ 1 ∧ buildings ≤
              1 ∧ crowd ≤ 1 ∧ disabledAircraft ≤ 1)
      (Support (medicalPlan = 1) (providers = 1) (responders = 1) (vehicles = 1) (buildings = 1)
              (crowd = 1) (disabledAircraft = 1)) r)) ∧
    (∀ (survivors disabledAircraft alerts towerApplies tower : UInt64),
      Runs false env m 14 store
        ([survivors, disabledAircraft, alerts, towerApplies, tower].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (survivors ≤ 1 ∧ disabledAircraft ≤ 1 ∧ alerts ≤ 1 ∧ towerApplies ≤ 1 ∧ tower ≤
              1)
      (Coordination (survivors = 1) (disabledAircraft = 1) (alerts = 1) (towerApplies = 1)
              (tower = 1)) r)) ∧
    (∀ (recipients location persons otherInfo prompt : UInt64),
      Runs false env m 15 store
        ([recipients, location, persons, otherInfo, prompt].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (recipients ≤ 1 ∧ location ≤ 1 ∧ persons ≤ 1 ∧ otherInfo ≤ 1 ∧ prompt ≤ 1)
      (Notification (recipients = 1) (location = 1) (persons = 1) (otherInfo = 1) (prompt = 1))
              r)) ∧
    (∀ (area traversable : UInt64),
      Runs false env m 16 store
        ([area, traversable].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (area ≤ 4294967295 ∧ traversable ≤ 1)
      (Significant area.toNat (traversable = 1)) r)) ∧
    (∀ (adjacent flightPaths area traversable provisions : UInt64),
      Runs false env m 17 store
        ([adjacent, flightPaths, area, traversable, provisions].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (adjacent ≤ 1 ∧ flightPaths ≤ 1 ∧ area ≤ 4294967295 ∧ traversable ≤ 1 ∧
              provisions ≤ 1)
      (WaterRescue (adjacent = 1) (flightPaths = 1) area.toNat (traversable = 1) (provisions =
              1)) r)) ∧
    (∀ (persons capacityProvided : UInt64),
      Runs false env m 18 store
        ([persons, capacityProvided].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ persons ∧ persons ≤ 4294967295)
      (Capacity persons.toNat capacityProvided.toNat) r)) ∧
    (∀ (law rescue medicalParties tenants otherParties development assignments trained : UInt64),
      Runs false env m 19 store
        ([law, rescue, medicalParties, tenants, otherParties, development, assignments,
      trained].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (law ≤ 1 ∧ rescue ≤ 1 ∧ medicalParties ≤ 1 ∧ tenants ≤ 1 ∧ otherParties ≤ 1 ∧
              development ≤ 1 ∧ assignments ≤ 1 ∧ trained ≤ 1)
      (Participants (law = 1) (rescue = 1) (medicalParties = 1) (tenants = 1) (otherParties = 1)
              (development = 1) (assignments = 1) (trained = 1)) r)) ∧
    (∀ (gap : UInt64),
      Runs false env m 20 store
        ([gap].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (gap ≤ 4294967295)
      (ReviewCycle gap.toNat) r)) ∧
    (∀ (classOne gap : UInt64),
      Runs false env m 21 store
        ([classOne, gap].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (classOne ≤ 1)
      (Exercise (classOne = 1) gap.toNat) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equipped trainedBefore drillBefore trainingGap drillGap
    exact (responder_call env store equipped trainedBefore drillBefore trainingGap drillGap).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, responder equipped trainedBefore drillBefore trainingGap drillGap, hv,
        responder_exact equipped trainedBefore drillBefore trainingGap drillGap⟩
  · intro airport aircraft safety communications appliances agents
    exact (familiarity_call env store airport aircraft safety communications appliances agents).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, familiarity airport aircraft safety communications appliances agents, hv,
        familiarity_exact airport aircraft safety communications appliances agents⟩
  · intro evacuation firefighting structural cargo duties
    exact (responseSubjects_call env store evacuation firefighting structural cargo duties).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, responseSubjects evacuation firefighting structural cargo duties, hv,
        responseSubjects_exact evacuation firefighting structural cargo duties⟩
  · intro available current beforeDuty minutes
    exact (medical_call env store available current beforeDuty minutes).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, medical available current beforeDuty minutes, hv,
        medical_exact available current beforeDuty minutes⟩
  · intro bleeding resuscitation shock survey injuries internal transport burns triage
    exact (medicalSubjects_call env store bleeding resuscitation shock survey injuries internal transport burns triage).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      medicalSubjects bleeding resuscitation shock survey injuries internal transport burns triage,
      hv,
        medicalSubjects_exact bleeding resuscitation shock survey injuries internal transport burns triage⟩
  · intro description dated kept continuous
    exact (record_call env store description dated kept continuous).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, record description dated kept continuous, hv,
        record_exact description dated kept continuous⟩
  · intro crews response rates
    exact (staff_call env store crews response rates).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, staff crews response rates, hv,
        staff_exact crews response rates⟩
  · intro procedures equipment siren alarmSystem alternativeApproved
    exact (alarm_call env store procedures equipment siren alarmSystem alternativeApproved).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, alarm procedures equipment siren alarmSystem alternativeApproved, hv,
        alarm_exact procedures equipment siren alarmSystem alternativeApproved⟩
  · intro authorized developed maintained prompt network guidance indexResponse
    exact (emergencyPlan_call env store authorized developed maintained prompt network guidance indexResponse).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      emergencyPlan authorized developed maintained prompt network guidance indexResponse, hv,
        emergencyPlan_exact authorized developed maintained prompt network guidance indexResponse⟩
  · intro aircraft bomb parking buildings fuel disasters
    exact (incidentPlans_call env store aircraft bomb parking buildings fuel disasters).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, incidentPlans aircraft bomb parking buildings fuel disasters, hv,
        incidentPlans_exact aircraft bomb parking buildings fuel disasters⟩
  · intro materials unlawful lighting waterApplies water securityApplies consistent
    exact (contingencies_call env store materials unlawful lighting waterApplies water securityApplies consistent).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      contingencies materials unlawful lighting waterApplies water securityApplies consistent,
      hv,
        contingencies_exact materials unlawful lighting waterApplies water securityApplies consistent⟩
  · intro medicalPlan providers responders vehicles buildings crowd disabledAircraft
    exact (support_call env store medicalPlan providers responders vehicles buildings crowd disabledAircraft).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      support medicalPlan providers responders vehicles buildings crowd disabledAircraft, hv,
        support_exact medicalPlan providers responders vehicles buildings crowd disabledAircraft⟩
  · intro survivors disabledAircraft alerts towerApplies tower
    exact (coordination_call env store survivors disabledAircraft alerts towerApplies tower).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, coordination survivors disabledAircraft alerts towerApplies tower, hv,
        coordination_exact survivors disabledAircraft alerts towerApplies tower⟩
  · intro recipients location persons otherInfo prompt
    exact (notification_call env store recipients location persons otherInfo prompt).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, notification recipients location persons otherInfo prompt, hv,
        notification_exact recipients location persons otherInfo prompt⟩
  · intro area traversable
    exact (significant_call env store area traversable).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, significant area traversable, hv,
        significant_exact area traversable⟩
  · intro adjacent flightPaths area traversable provisions
    exact (waterRescue_call env store adjacent flightPaths area traversable provisions).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, waterRescue adjacent flightPaths area traversable provisions, hv,
        waterRescue_exact adjacent flightPaths area traversable provisions⟩
  · intro persons capacityProvided
    exact (capacity_call env store persons capacityProvided).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, capacity persons capacityProvided, hv,
        capacity_exact persons capacityProvided⟩
  · intro law rescue medicalParties tenants otherParties development assignments trained
    exact (participants_call env store law rescue medicalParties tenants otherParties development assignments trained).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      participants law rescue medicalParties tenants otherParties development assignments trained,
      hv,
        participants_exact law rescue medicalParties tenants otherParties development assignments trained⟩
  · intro gap
    exact (reviewCycle_call env store gap).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, reviewCycle gap, hv,
        reviewCycle_exact gap⟩
  · intro classOne gap
    exact (exercise_call env store classOne gap).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, exercise classOne gap, hv,
        exercise_exact classOne gap⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Emergency
