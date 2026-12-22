module

public import Demos.ATC.FleetVerified
public import Verified.Call
public import Demos.ATC.FleetProof

@[expose] public section

namespace Demos.ATC.Fleet

open Wasm LeanExe.Pipeline


def carrierPeriodCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (movement sample : UInt64),
    let out := carrierPeriod movement sample
    Runs false env mod 2 store
      ([movement, sample].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem carrierPeriod_call : carrierPeriodCall compiled.module := by
  intro env store movement sample
  have h := compiled.carrierPeriod.pure env store (movement, sample)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lengthGroupCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (feet group : UInt64),
    let out := lengthGroup feet group
    Runs false env mod 3 store
      ([feet, group].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem lengthGroup_call : lengthGroupCall compiled.module := by
  intro env store feet group
  have h := compiled.lengthGroup.pure env store (feet, group)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def averageCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (departures days : UInt64),
    let out := average departures days
    Runs false env mod 4 store
      ([departures, days].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem average_call : averageCall compiled.module := by
  intro env store departures days
  have h := compiled.average.pure env store (departures, days)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def ordinaryCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (group frequent index : UInt64),
    let out := ordinary group frequent index
    Runs false env mod 5 store
      ([group, frequent, index].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem ordinary_call : ordinaryCall compiled.module := by
  intro env store group frequent index
  have h := compiled.ordinary.pure env store (group, frequent, index)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def classThreeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (comparable authorized manual agreements alerts equipment familiarization communications : UInt64),
    let out := classThree comparable authorized manual agreements alerts equipment familiarization communications
    Runs false env mod 6 store
      ([comparable, authorized, manual, agreements, alerts, equipment, familiarization,
      communications].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem classThree_call : classThreeCall compiled.module := by
  intro env store comparable authorized manual agreements alerts equipment familiarization communications
  have h := compiled.classThree.pure env store (comparable, authorized, manual, agreements,
      alerts, equipment, familiarization, communications)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def groupACall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (primary potassium matching total simultaneous : UInt64),
    let out := groupA primary potassium matching total simultaneous
    Runs false env mod 7 store
      ([primary, potassium, matching, total, simultaneous].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem groupA_call : groupACall compiled.module := by
  intro env store primary potassium matching total simultaneous
  have h := compiled.groupA.pure env store (primary, potassium, matching, total, simultaneous)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def groupBCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (primary water matching : UInt64),
    let out := groupB primary water matching
    Runs false env mod 8 store
      ([primary, water, matching].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem groupB_call : groupBCall compiled.module := by
  intro env store primary water matching
  have h := compiled.groupB.pure env store (primary, water, matching)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def complementCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (index vehicles firstA firstB second third water : UInt64),
    let out := complement index vehicles firstA firstB second third water
    Runs false env mod 9 store
      ([index, vehicles, firstA, firstB, second, third, water].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem complement_call : complementCall compiled.module := by
  intro env store index vehicles firstA firstB second third water
  have h := compiled.complement.pure env store (index, vehicles, firstA, firstB, second, third, water)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def turretCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (capacity rated fitted rate : UInt64),
    let out := turret capacity rated fitted rate
    Runs false env mod 10 store
      ([capacity, rated, fitted, rate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem turret_call : turretCall compiled.module := by
  intro env store capacity rated fitted rate
  have h := compiled.turret.pure env store (capacity, rated, fitted, rate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def agentRateCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (hand turretRate : UInt64),
    let out := agentRate hand turretRate
    Runs false env mod 11 store
      ([hand, turretRate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem agentRate_call : agentRateCall compiled.module := by
  intro env store hand turretRate
  have h := compiled.agentRate.pure env store (hand, turretRate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def substitutionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized equivalent : UInt64),
    let out := substitution authorized equivalent
    Runs false env mod 12 store
      ([authorized, equivalent].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem substitution_call : substitutionCall compiled.module := by
  intro env store authorized equivalent
  have h := compiled.substitution.pure env store (authorized, equivalent)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def foamCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requiredWater capacity : UInt64),
    let out := foam requiredWater capacity
    Runs false env mod 13 store
      ([requiredWater, capacity].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem foam_call : foamCall compiled.module := by
  intro env store requiredWater capacity
  have h := compiled.foam.pure env store (requiredWater, capacity)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def communicationsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (otherVehicles towerPresent towerContact towerOperating advisory stations : UInt64),
    let out := communications otherVehicles towerPresent towerContact towerOperating advisory stations
    Runs false env mod 14 store
      ([otherVehicles, towerPresent, towerContact, towerOperating, advisory,
      stations].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem communications_call : communicationsCall compiled.module := by
  intro env store otherVehicles towerPresent towerContact towerOperating advisory stations
  have h := compiled.communications.pure env store (otherVehicles, towerPresent, towerContact,
      towerOperating, advisory, stations)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def identificationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (beacon contrast daytime nighttime : UInt64),
    let out := identification beacon contrast daytime nighttime
    Runs false env mod 15 store
      ([beacon, contrast, daytime, nighttime].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem identification_call : identificationCall compiled.module := by
  intro env store beacon contrast daytime nighttime
  have h := compiled.identification.pure env store (beacon, contrast, daytime, nighttime)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def readinessCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (capable freezing protectedEquipment : UInt64),
    let out := readiness capable freezing protectedEquipment
    Runs false env mod 16 store
      ([capable, freezing, protectedEquipment].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem readiness_call : readinessCall compiled.module := by
  intro env store capable freezing protectedEquipment
  have h := compiled.readiness.pure env store (capable, freezing, protectedEquipment)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def transitionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (initialInput requiredOutputs referenceAfter : UInt64),
    let out := transition initialInput requiredOutputs referenceAfter
    Runs false env mod 17 store
      ([initialInput, requiredOutputs, referenceAfter].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem transition_call : transitionCall compiled.module := by
  intro env store initialInput requiredOutputs referenceAfter
  have h := compiled.transition.pure env store (initialInput, requiredOutputs, referenceAfter)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def outputTestCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (basisPoints : UInt64),
    let out := outputTest basisPoints
    Runs false env mod 18 store
      ([basisPoints].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem outputTest_call : outputTestCall compiled.module := by
  intro env store basisPoints
  have h := compiled.outputTest.pure env store (basisPoints)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def agentChangeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (verified formulation pressureAdjustment : UInt64),
    let out := agentChange verified formulation pressureAdjustment
    Runs false env mod 19 store
      ([verified, formulation, pressureAdjustment].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem agentChange_call : agentChangeCall compiled.module := by
  intro env store verified formulation pressureAdjustment
  have h := compiled.agentChange.pure env store (verified, formulation, pressureAdjustment)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def guidanceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (onBoard directLink : UInt64),
    let out := guidance onBoard directLink
    Runs false env mod 20 store
      ([onBoard, directLink].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem guidance_call : guidanceCall compiled.module := by
  intro env store onBoard directLink
  have h := compiled.guidance.pure env store (onBoard, directLink)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def roadsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (maintained supportsVehicles allWeather : UInt64),
    let out := roads maintained supportsVehicles allWeather
    Runs false env mod 21 store
      ([maintained, supportsVehicles, allWeather].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem roads_call : roadsCall compiled.module := by
  intro env store maintained supportsVehicles allWeather
  have h := compiled.roads.pure env store (maintained, supportsVehicles, allWeather)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "carrierPeriod", 2), (0, "lengthGroup", 3),
      (0, "average", 4), (0, "ordinary", 5), (0, "classThree", 6), (0, "groupA", 7),
      (0, "groupB", 8), (0, "complement", 9), (0, "turret", 10), (0, "agentRate", 11),
      (0, "substitution", 12), (0, "foam", 13), (0, "communications", 14),
      (0, "identification", 15), (0, "readiness", 16), (0, "transition", 17),
      (0, "outputTest", 18), (0, "agentChange", 19), (0, "guidance", 20), (0, "roads", 21),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "carrierPeriod" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "lengthGroup" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "average" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "ordinary" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "classThree" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "groupA" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "groupB" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "complement" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "turret" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "agentRate" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "substitution" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "foam" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "communications" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "identification" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "readiness" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "transition" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "outputTest" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 1 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "agentChange" = some 19 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "guidance" = some 20 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "roads" = some 21 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    carrierPeriodCall mod ∧ lengthGroupCall mod ∧ averageCall mod ∧ ordinaryCall mod ∧
      classThreeCall mod ∧ groupACall mod ∧ groupBCall mod ∧ complementCall mod ∧
      turretCall mod ∧ agentRateCall mod ∧ substitutionCall mod ∧ foamCall mod ∧
      communicationsCall mod ∧ identificationCall mod ∧ readinessCall mod ∧ transitionCall mod ∧
      outputTestCall mod ∧ agentChangeCall mod ∧ guidanceCall mod ∧ roadsCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, carrierPeriod_call, lengthGroup_call, average_call, ordinary_call,
      classThree_call, groupA_call, groupB_call, complement_call, turret_call, agentRate_call,
      substitution_call, foam_call, communications_call, identification_call, readiness_call,
      transition_call, outputTest_call, agentChange_call, guidance_call, roads_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (movement sample : UInt64),
      Runs false env m 2 store
        ([movement, sample].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (movement ≤ 9223372036854775807 ∧ sample ≤ 9223372036854775807)
      (CarrierPeriod movement.toNat sample.toNat) r)) ∧
    (∀ (feet group : UInt64),
      Runs false env m 3 store
        ([feet, group].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ feet ∧ feet ≤ 4294967295 ∧ 1 ≤ group ∧ group ≤ 5)
      (LengthGroup feet.toNat group.toNat) r)) ∧
    (∀ (departures days : UInt64),
      Runs false env m 4 store
        ([departures, days].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (89 ≤ days ∧ days ≤ 92)
      (Average departures.toNat days.toNat) r)) ∧
    (∀ (group frequent index : UInt64),
      Runs false env m 5 store
        ([group, frequent, index].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ group ∧ group ≤ 5 ∧ frequent ≤ 1 ∧ 1 ≤ index ∧ index ≤ 5)
      (Ordinary group.toNat (frequent = 1) index.toNat) r)) ∧
    (∀ (comparable authorized manual agreements alerts equipment familiarization communications : UInt64),
      Runs false env m 6 store
        ([comparable, authorized, manual, agreements, alerts, equipment, familiarization,
      communications].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (comparable ≤ 1 ∧ authorized ≤ 1 ∧ manual ≤ 1 ∧ agreements ≤ 1 ∧ alerts ≤ 1 ∧
              equipment ≤ 1 ∧ familiarization ≤ 1 ∧ communications ≤ 1)
      (ClassThree (comparable = 1) (authorized = 1) (manual = 1) (agreements = 1) (alerts = 1)
              (equipment = 1) (familiarization = 1) (communications = 1)) r)) ∧
    (∀ (primary potassium matching total simultaneous : UInt64),
      Runs false env m 7 store
        ([primary, potassium, matching, total, simultaneous].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (matching ≤ 1 ∧ simultaneous ≤ 1)
      (GroupA primary.toNat potassium.toNat (matching = 1) total.toNat (simultaneous = 1)) r)) ∧
    (∀ (primary water matching : UInt64),
      Runs false env m 8 store
        ([primary, water, matching].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (matching ≤ 1)
      (GroupB primary.toNat water.toNat (matching = 1)) r)) ∧
    (∀ (index vehicles firstA firstB second third water : UInt64),
      Runs false env m 9 store
        ([index, vehicles, firstA, firstB, second, third, water].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ index ∧ index ≤ 5 ∧ 1 ≤ vehicles ∧ vehicles ≤ 3 ∧ firstA ≤ 1 ∧ firstB ≤ 1
              ∧ second ≤ 1 ∧ third ≤ 1)
      (Complement index.toNat vehicles.toNat (firstA = 1) (firstB = 1) (second = 1) (third = 1)
              water.toNat) r)) ∧
    (∀ (capacity rated fitted rate : UInt64),
      Runs false env m 10 store
        ([capacity, rated, fitted, rate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (fitted ≤ 1)
      (Turret capacity.toNat rated.toNat (fitted = 1) rate.toNat) r)) ∧
    (∀ (hand turretRate : UInt64),
      Runs false env m 11 store
        ([hand, turretRate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (turretRate ≤ 4294967295)
      (AgentRate hand.toNat turretRate.toNat) r)) ∧
    (∀ (authorized equivalent : UInt64),
      Runs false env m 12 store
        ([authorized, equivalent].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ equivalent ≤ 1)
      (Substitution (authorized = 1) (equivalent = 1)) r)) ∧
    (∀ (requiredWater capacity : UInt64),
      Runs false env m 13 store
        ([requiredWater, capacity].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requiredWater ≤ 4294967295)
      (Foam requiredWater.toNat capacity.toNat) r)) ∧
    (∀ (otherVehicles towerPresent towerContact towerOperating advisory stations : UInt64),
      Runs false env m 14 store
        ([otherVehicles, towerPresent, towerContact, towerOperating, advisory,
      stations].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (otherVehicles ≤ 1 ∧ towerPresent ≤ 1 ∧ towerContact ≤ 1 ∧ towerOperating ≤ 1 ∧
              advisory ≤ 1 ∧ stations ≤ 1)
      (Communications (otherVehicles = 1) (towerPresent = 1) (towerContact = 1) (towerOperating
              = 1) (advisory = 1) (stations = 1)) r)) ∧
    (∀ (beacon contrast daytime nighttime : UInt64),
      Runs false env m 15 store
        ([beacon, contrast, daytime, nighttime].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (beacon ≤ 1 ∧ contrast ≤ 1 ∧ daytime ≤ 1 ∧ nighttime ≤ 1)
      (Identification (beacon = 1) (contrast = 1) (daytime = 1) (nighttime = 1)) r)) ∧
    (∀ (capable freezing protectedEquipment : UInt64),
      Runs false env m 16 store
        ([capable, freezing, protectedEquipment].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (capable ≤ 1 ∧ freezing ≤ 1 ∧ protectedEquipment ≤ 1)
      (Readiness (capable = 1) (freezing = 1) (protectedEquipment = 1)) r)) ∧
    (∀ (initialInput requiredOutputs referenceAfter : UInt64),
      Runs false env m 17 store
        ([initialInput, requiredOutputs, referenceAfter].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (initialInput ≤ 1 ∧ requiredOutputs ≤ 1 ∧ referenceAfter ≤ 1)
      (Transition (initialInput = 1) (requiredOutputs = 1) (referenceAfter = 1)) r)) ∧
    (∀ (basisPoints : UInt64),
      Runs false env m 18 store
        ([basisPoints].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (basisPoints ≤ 10000)
      (OutputTest basisPoints.toNat) r)) ∧
    (∀ (verified formulation pressureAdjustment : UInt64),
      Runs false env m 19 store
        ([verified, formulation, pressureAdjustment].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (verified ≤ 1 ∧ formulation ≤ 1 ∧ pressureAdjustment ≤ 1)
      (AgentChange (verified = 1) (formulation = 1) (pressureAdjustment = 1)) r)) ∧
    (∀ (onBoard directLink : UInt64),
      Runs false env m 20 store
        ([onBoard, directLink].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (onBoard ≤ 1 ∧ directLink ≤ 1)
      (Guidance (onBoard = 1) (directLink = 1)) r)) ∧
    (∀ (maintained supportsVehicles allWeather : UInt64),
      Runs false env m 21 store
        ([maintained, supportsVehicles, allWeather].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (maintained ≤ 1 ∧ supportsVehicles ≤ 1 ∧ allWeather ≤ 1)
      (Roads (maintained = 1) (supportsVehicles = 1) (allWeather = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro movement sample
    exact (carrierPeriod_call env store movement sample).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, carrierPeriod movement sample, hv,
        carrierPeriod_exact movement sample⟩
  · intro feet group
    exact (lengthGroup_call env store feet group).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, lengthGroup feet group, hv,
        lengthGroup_exact feet group⟩
  · intro departures days
    exact (average_call env store departures days).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, average departures days, hv,
        average_exact departures days⟩
  · intro group frequent index
    exact (ordinary_call env store group frequent index).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, ordinary group frequent index, hv,
        ordinary_exact group frequent index⟩
  · intro comparable authorized manual agreements alerts equipment familiarization communications
    exact (classThree_call env store comparable authorized manual agreements alerts equipment familiarization communications).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      classThree comparable authorized manual agreements alerts equipment familiarization communications,
      hv,
        classThree_exact comparable authorized manual agreements alerts equipment familiarization communications⟩
  · intro primary potassium matching total simultaneous
    exact (groupA_call env store primary potassium matching total simultaneous).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, groupA primary potassium matching total simultaneous, hv,
        groupA_exact primary potassium matching total simultaneous⟩
  · intro primary water matching
    exact (groupB_call env store primary water matching).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, groupB primary water matching, hv,
        groupB_exact primary water matching⟩
  · intro index vehicles firstA firstB second third water
    exact (complement_call env store index vehicles firstA firstB second third water).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, complement index vehicles firstA firstB second third water, hv,
        complement_exact index vehicles firstA firstB second third water⟩
  · intro capacity rated fitted rate
    exact (turret_call env store capacity rated fitted rate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, turret capacity rated fitted rate, hv,
        turret_exact capacity rated fitted rate⟩
  · intro hand turretRate
    exact (agentRate_call env store hand turretRate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, agentRate hand turretRate, hv,
        agentRate_exact hand turretRate⟩
  · intro authorized equivalent
    exact (substitution_call env store authorized equivalent).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, substitution authorized equivalent, hv,
        substitution_exact authorized equivalent⟩
  · intro requiredWater capacity
    exact (foam_call env store requiredWater capacity).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, foam requiredWater capacity, hv,
        foam_exact requiredWater capacity⟩
  · intro otherVehicles towerPresent towerContact towerOperating advisory stations
    exact (communications_call env store otherVehicles towerPresent towerContact towerOperating advisory stations).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      communications otherVehicles towerPresent towerContact towerOperating advisory stations,
      hv,
        communications_exact otherVehicles towerPresent towerContact towerOperating advisory stations⟩
  · intro beacon contrast daytime nighttime
    exact (identification_call env store beacon contrast daytime nighttime).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, identification beacon contrast daytime nighttime, hv,
        identification_exact beacon contrast daytime nighttime⟩
  · intro capable freezing protectedEquipment
    exact (readiness_call env store capable freezing protectedEquipment).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, readiness capable freezing protectedEquipment, hv,
        readiness_exact capable freezing protectedEquipment⟩
  · intro initialInput requiredOutputs referenceAfter
    exact (transition_call env store initialInput requiredOutputs referenceAfter).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, transition initialInput requiredOutputs referenceAfter, hv,
        transition_exact initialInput requiredOutputs referenceAfter⟩
  · intro basisPoints
    exact (outputTest_call env store basisPoints).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, outputTest basisPoints, hv,
        outputTest_exact basisPoints⟩
  · intro verified formulation pressureAdjustment
    exact (agentChange_call env store verified formulation pressureAdjustment).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, agentChange verified formulation pressureAdjustment, hv,
        agentChange_exact verified formulation pressureAdjustment⟩
  · intro onBoard directLink
    exact (guidance_call env store onBoard directLink).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, guidance onBoard directLink, hv,
        guidance_exact onBoard directLink⟩
  · intro maintained supportsVehicles allWeather
    exact (roads_call env store maintained supportsVehicles allWeather).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, roads maintained supportsVehicles allWeather, hv,
        roads_exact maintained supportsVehicles allWeather⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Fleet
