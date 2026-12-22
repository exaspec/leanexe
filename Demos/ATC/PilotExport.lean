module

public import Demos.ATC.PilotVerified
public import Verified.Call
public import Demos.ATC.PilotProof

@[expose] public section

namespace Demos.ATC.Pilot

open Wasm LeanExe.Pipeline


def identifiesCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (tail kind place visit toTail forKind atPlace onVisit valid : UInt64),
    let out := identifies tail kind place visit toTail forKind atPlace onVisit valid
    Runs false env mod 2 store
      ([tail, kind, place, visit, toTail, forKind, atPlace, onVisit,
      valid].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem identifies_call : identifiesCall compiled.module := by
  intro env store tail kind place visit toTail forKind atPlace onVisit valid
  have h := compiled.identifies.pure env store (tail, kind, place, visit, toTail, forKind,
      atPlace, onVisit, valid)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def clearanceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (tower applicable received appropriate : UInt64),
    let out := clearance tower applicable received appropriate
    Runs false env mod 3 store
      ([tower, applicable, received, appropriate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem clearance_call : clearanceCall compiled.module := by
  intro env store tower applicable received appropriate
  have h := compiled.clearance.pure env store (tower, applicable, received, appropriate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def deviationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (obtained differs amended emergency advisory : UInt64),
    let out := deviation obtained differs amended emergency advisory
    Runs false env mod 4 store
      ([obtained, differs, amended, emergency, advisory].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem deviation_call : deviationCall compiled.module := by
  intro env store obtained differs amended emergency advisory
  have h := compiled.deviation.pure env store (obtained, differs, amended, emergency, advisory)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def clarifyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (uncertain requested immediate : UInt64),
    let out := clarify uncertain requested immediate
    Runs false env mod 5 store
      ([uncertain, requested, immediate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem clarify_call : clarifyCall compiled.module := by
  intro env store uncertain requested immediate
  have h := compiled.clarify.pure env store (uncertain, requested, immediate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def instructionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (controlled contrary emergency : UInt64),
    let out := instruction controlled contrary emergency
    Runs false env mod 6 store
      ([controlled, contrary, emergency].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem instruction_call : instructionCall compiled.module := by
  intro env store controlled contrary emergency
  have h := compiled.instruction.pure env store (controlled, contrary, emergency)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def notifyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (deviated emergency advisory notified asap : UInt64),
    let out := notify deviated emergency advisory notified asap
    Runs false env mod 7 store
      ([deviated, emergency, advisory, notified, asap].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem notify_call : notifyCall compiled.module := by
  intro env store deviated emergency advisory notified asap
  have h := compiled.notify.pure env store (deviated, emergency, advisory, notified, asap)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def priorityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (priorityGiven requested detailed manager elapsed : UInt64),
    let out := priority priorityGiven requested detailed manager elapsed
    Runs false env mod 8 store
      ([priorityGiven, requested, detailed, manager, elapsed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem priority_call : priorityCall compiled.module := by
  intro env store priorityGiven requested detailed manager elapsed
  have h := compiled.priority.pure env store (priorityGiven, requested, detailed, manager, elapsed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def radarCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (other uses radarPurpose authorized : UInt64),
    let out := radar other uses radarPurpose authorized
    Runs false env mod 9 store
      ([other, uses, radarPurpose, authorized].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem radar_call : radarCall compiled.module := by
  intro env store other uses radarPurpose authorized
  have h := compiled.radar.pure env store (other, uses, radarPurpose, authorized)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def cancelPlanCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (classA vfrWeather : UInt64),
    let out := cancelPlan classA vfrWeather
    Runs false env mod 10 store
      ([classA, vfrWeather].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem cancelPlan_call : cancelPlanCall compiled.module := by
  intro env store classA vfrWeather
  have h := compiled.cancelPlan.pure env store (classA, vfrWeather)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def immediateCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (inFlight emergency urgent necessary : UInt64),
    let out := immediate inFlight emergency urgent necessary
    Runs false env mod 11 store
      ([inFlight, emergency, urgent, necessary].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem immediate_call : immediateCall compiled.module := by
  intro env store inFlight emergency urgent necessary
  have h := compiled.immediate.pure env store (inFlight, emergency, urgent, necessary)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def writtenCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (deviated requested writtenReport sentAdministrator : UInt64),
    let out := written deviated requested writtenReport sentAdministrator
    Runs false env mod 12 store
      ([deviated, requested, writtenReport, sentAdministrator].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem written_call : writtenCall compiled.module := by
  intro env store deviated requested writtenReport sentAdministrator
  have h := compiled.written.pure env store (deviated, requested, writtenReport, sentAdministrator)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def careCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (navigation commercialSurface careless reckless endangers : UInt64),
    let out := care navigation commercialSurface careless reckless endangers
    Runs false env mod 13 store
      ([navigation, commercialSurface, careless, reckless, endangers].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem care_call : careCall compiled.module := by
  intro env store navigation commercialSurface careless reckless endangers
  have h := compiled.care.pure env store (navigation, commercialSurface, careless, reckless, endangers)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def preflightCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ifr beyond allInformation weather fuel alternatives delays lengths : UInt64),
    let out := preflight ifr beyond allInformation weather fuel alternatives delays lengths
    Runs false env mod 14 store
      ([ifr, beyond, allInformation, weather, fuel, alternatives, delays,
      lengths].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem preflight_call : preflightCall compiled.module := by
  intro env store ifr beyond allInformation weather fuel alternatives delays lengths
  have h := compiled.preflight.pure env store (ifr, beyond, allInformation, weather, fuel,
      alternatives, delays, lengths)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def distanceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (manualRequired usedManual reliable elevation slope weight wind temperature : UInt64),
    let out := distance manualRequired usedManual reliable elevation slope weight wind temperature
    Runs false env mod 15 store
      ([manualRequired, usedManual, reliable, elevation, slope, weight, wind,
      temperature].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem distance_call : distanceCall compiled.module := by
  intro env store manualRequired usedManual reliable elevation slope weight wind temperature
  have h := compiled.distance.pure env store (manualRequired, usedManual, reliable, elevation,
      slope, weight, wind, temperature)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def dutiesCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (taxi takeoff landing requiredByCarrier performed essential : UInt64),
    let out := duties taxi takeoff landing requiredByCarrier performed essential
    Runs false env mod 16 store
      ([taxi, takeoff, landing, requiredByCarrier, performed,
      essential].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem duties_call : dutiesCall compiled.module := by
  intro env store taxi takeoff landing requiredByCarrier performed essential
  have h := compiled.duties.pure env store (taxi, takeoff, landing, requiredByCarrier, performed, essential)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def distractionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (taxi takeoff landing distracting interferes engaged permitted : UInt64),
    let out := distraction taxi takeoff landing distracting interferes engaged permitted
    Runs false env mod 17 store
      ([taxi, takeoff, landing, distracting, interferes, engaged,
      permitted].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem distraction_call : distractionCall compiled.module := by
  intro env store taxi takeoff landing distracting interferes engaged permitted
  have h := compiled.distraction.pure env store (taxi, takeoff, landing, distracting,
      interferes, engaged, permitted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def devicesCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (flightTime atStation used allowed operations emergency safety employment approved : UInt64),
    let out := devices flightTime atStation used allowed operations emergency safety employment approved
    Runs false env mod 18 store
      ([flightTime, atStation, used, allowed, operations, emergency, safety, employment,
      approved].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem devices_call : devicesCall compiled.module := by
  intro env store flightTime atStation used allowed operations emergency safety employment approved
  have h := compiled.devices.pure env store (flightTime, atStation, used, allowed, operations,
      emergency, safety, employment, approved)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "identifies", 2), (0, "clearance", 3),
      (0, "deviation", 4), (0, "clarify", 5), (0, "instruction", 6), (0, "notify", 7),
      (0, "priority", 8), (0, "radar", 9), (0, "cancelPlan", 10), (0, "immediate", 11),
      (0, "written", 12), (0, "care", 13), (0, "preflight", 14), (0, "distance", 15),
      (0, "duties", 16), (0, "distraction", 17), (0, "devices", 18),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "identifies" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 9 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "clearance" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "deviation" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "clarify" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "instruction" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "notify" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "priority" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "radar" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "cancelPlan" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "immediate" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "written" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "care" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "preflight" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "distance" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "duties" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "distraction" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "devices" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 9 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    identifiesCall mod ∧ clearanceCall mod ∧ deviationCall mod ∧ clarifyCall mod ∧
      instructionCall mod ∧ notifyCall mod ∧ priorityCall mod ∧ radarCall mod ∧
      cancelPlanCall mod ∧ immediateCall mod ∧ writtenCall mod ∧ careCall mod ∧
      preflightCall mod ∧ distanceCall mod ∧ dutiesCall mod ∧ distractionCall mod ∧
      devicesCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      compiled.validity.shape.start,
    compiled.initial, identifies_call, clearance_call, deviation_call, clarify_call,
      instruction_call, notify_call, priority_call, radar_call, cancelPlan_call, immediate_call,
      written_call, care_call, preflight_call, distance_call, duties_call, distraction_call,
      devices_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (tail kind place visit toTail forKind atPlace onVisit valid : UInt64),
      Runs false env m 2 store
        ([tail, kind, place, visit, toTail, forKind, atPlace, onVisit, valid].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (valid ≤ 1)
      (Identifies tail.toNat kind.toNat place.toNat visit.toNat toTail.toNat forKind.toNat
              atPlace.toNat onVisit.toNat (valid = 1)) r)) ∧
    (∀ (tower applicable received appropriate : UInt64),
      Runs false env m 3 store
        ([tower, applicable, received, appropriate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (tower ≤ 1 ∧ applicable ≤ 1 ∧ received ≤ 1 ∧ appropriate ≤ 1)
      (Clearance (tower = 1) (applicable = 1) (received = 1) (appropriate = 1)) r)) ∧
    (∀ (obtained differs amended emergency advisory : UInt64),
      Runs false env m 4 store
        ([obtained, differs, amended, emergency, advisory].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (obtained ≤ 1 ∧ differs ≤ 1 ∧ amended ≤ 1 ∧ emergency ≤ 1 ∧ advisory ≤ 1)
      (Deviation (obtained = 1) (differs = 1) (amended = 1) (emergency = 1) (advisory = 1)) r)) ∧
    (∀ (uncertain requested immediate : UInt64),
      Runs false env m 5 store
        ([uncertain, requested, immediate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (uncertain ≤ 1 ∧ requested ≤ 1 ∧ immediate ≤ 1)
      (Clarify (uncertain = 1) (requested = 1) (immediate = 1)) r)) ∧
    (∀ (controlled contrary emergency : UInt64),
      Runs false env m 6 store
        ([controlled, contrary, emergency].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (controlled ≤ 1 ∧ contrary ≤ 1 ∧ emergency ≤ 1)
      (Instruction (controlled = 1) (contrary = 1) (emergency = 1)) r)) ∧
    (∀ (deviated emergency advisory notified asap : UInt64),
      Runs false env m 7 store
        ([deviated, emergency, advisory, notified, asap].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (deviated ≤ 1 ∧ emergency ≤ 1 ∧ advisory ≤ 1 ∧ notified ≤ 1 ∧ asap ≤ 1)
      (Notify (deviated = 1) (emergency = 1) (advisory = 1) (notified = 1) (asap = 1)) r)) ∧
    (∀ (priorityGiven requested detailed manager elapsed : UInt64),
      Runs false env m 8 store
        ([priorityGiven, requested, detailed, manager, elapsed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (priorityGiven ≤ 1 ∧ requested ≤ 1 ∧ detailed ≤ 1 ∧ manager ≤ 1)
      (Priority (priorityGiven = 1) (requested = 1) (detailed = 1) (manager = 1) elapsed.toNat)
              r)) ∧
    (∀ (other uses radarPurpose authorized : UInt64),
      Runs false env m 9 store
        ([other, uses, radarPurpose, authorized].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (other ≤ 1 ∧ uses ≤ 1 ∧ radarPurpose ≤ 1 ∧ authorized ≤ 1)
      (Radar (other = 1) (uses = 1) (radarPurpose = 1) (authorized = 1)) r)) ∧
    (∀ (classA vfrWeather : UInt64),
      Runs false env m 10 store
        ([classA, vfrWeather].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (classA ≤ 1 ∧ vfrWeather ≤ 1)
      (CancelPlan (classA = 1) (vfrWeather = 1)) r)) ∧
    (∀ (inFlight emergency urgent necessary : UInt64),
      Runs false env m 11 store
        ([inFlight, emergency, urgent, necessary].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (inFlight ≤ 1 ∧ emergency ≤ 1 ∧ urgent ≤ 1 ∧ necessary ≤ 1)
      (Immediate (inFlight = 1) (emergency = 1) (urgent = 1) (necessary = 1)) r)) ∧
    (∀ (deviated requested writtenReport sentAdministrator : UInt64),
      Runs false env m 12 store
        ([deviated, requested, writtenReport, sentAdministrator].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (deviated ≤ 1 ∧ requested ≤ 1 ∧ writtenReport ≤ 1 ∧ sentAdministrator ≤ 1)
      (Written (deviated = 1) (requested = 1) (writtenReport = 1) (sentAdministrator = 1)) r)) ∧
    (∀ (navigation commercialSurface careless reckless endangers : UInt64),
      Runs false env m 13 store
        ([navigation, commercialSurface, careless, reckless, endangers].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (navigation ≤ 1 ∧ commercialSurface ≤ 1 ∧ careless ≤ 1 ∧ reckless ≤ 1 ∧
              endangers ≤ 1)
      (Care (navigation = 1) (commercialSurface = 1) (careless = 1) (reckless = 1) (endangers =
              1)) r)) ∧
    (∀ (ifr beyond allInformation weather fuel alternatives delays lengths : UInt64),
      Runs false env m 14 store
        ([ifr, beyond, allInformation, weather, fuel, alternatives, delays, lengths].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (ifr ≤ 1 ∧ beyond ≤ 1 ∧ allInformation ≤ 1 ∧ weather ≤ 1 ∧ fuel ≤ 1 ∧
              alternatives ≤ 1 ∧ delays ≤ 1 ∧ lengths ≤ 1)
      (Preflight (ifr = 1) (beyond = 1) (allInformation = 1) (weather = 1) (fuel = 1)
              (alternatives = 1) (delays = 1) (lengths = 1)) r)) ∧
    (∀ (manualRequired usedManual reliable elevation slope weight wind temperature : UInt64),
      Runs false env m 15 store
        ([manualRequired, usedManual, reliable, elevation, slope, weight, wind,
      temperature].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (manualRequired ≤ 1 ∧ usedManual ≤ 1 ∧ reliable ≤ 1 ∧ elevation ≤ 1 ∧ slope ≤ 1
              ∧ weight ≤ 1 ∧ wind ≤ 1 ∧ temperature ≤ 1)
      (Distance (manualRequired = 1) (usedManual = 1) (reliable = 1) (elevation = 1) (slope = 1)
              (weight = 1) (wind = 1) (temperature = 1)) r)) ∧
    (∀ (taxi takeoff landing requiredByCarrier performed essential : UInt64),
      Runs false env m 16 store
        ([taxi, takeoff, landing, requiredByCarrier, performed, essential].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (taxi ≤ 1 ∧ takeoff ≤ 1 ∧ landing ≤ 1 ∧ requiredByCarrier ≤ 1 ∧ performed ≤ 1 ∧
              essential ≤ 1)
      (Duties (taxi = 1) (takeoff = 1) (landing = 1) (requiredByCarrier = 1) (performed = 1)
              (essential = 1)) r)) ∧
    (∀ (taxi takeoff landing distracting interferes engaged permitted : UInt64),
      Runs false env m 17 store
        ([taxi, takeoff, landing, distracting, interferes, engaged, permitted].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (taxi ≤ 1 ∧ takeoff ≤ 1 ∧ landing ≤ 1 ∧ distracting ≤ 1 ∧ interferes ≤ 1 ∧
              engaged ≤ 1 ∧ permitted ≤ 1)
      (Distraction (taxi = 1) (takeoff = 1) (landing = 1) (distracting = 1) (interferes = 1)
              (engaged = 1) (permitted = 1)) r)) ∧
    (∀ (flightTime atStation used allowed operations emergency safety employment approved : UInt64),
      Runs false env m 18 store
        ([flightTime, atStation, used, allowed, operations, emergency, safety, employment,
      approved].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (flightTime ≤ 1 ∧ atStation ≤ 1 ∧ used ≤ 1 ∧ allowed ≤ 1 ∧ operations ≤ 1 ∧
              emergency ≤ 1 ∧ safety ≤ 1 ∧ employment ≤ 1 ∧ approved ≤ 1)
      (Devices (flightTime = 1) (atStation = 1) (used = 1) (allowed = 1) (operations = 1)
              (emergency = 1) (safety = 1) (employment = 1) (approved = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tail kind place visit toTail forKind atPlace onVisit valid
    exact (identifies_call env store tail kind place visit toTail forKind atPlace onVisit valid).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, identifies tail kind place visit toTail forKind atPlace onVisit valid, hv,
        identifies_exact tail kind place visit toTail forKind atPlace onVisit valid⟩
  · intro tower applicable received appropriate
    exact (clearance_call env store tower applicable received appropriate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, clearance tower applicable received appropriate, hv,
        clearance_exact tower applicable received appropriate⟩
  · intro obtained differs amended emergency advisory
    exact (deviation_call env store obtained differs amended emergency advisory).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, deviation obtained differs amended emergency advisory, hv,
        deviation_exact obtained differs amended emergency advisory⟩
  · intro uncertain requested immediate
    exact (clarify_call env store uncertain requested immediate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, clarify uncertain requested immediate, hv,
        clarify_exact uncertain requested immediate⟩
  · intro controlled contrary emergency
    exact (instruction_call env store controlled contrary emergency).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, instruction controlled contrary emergency, hv,
        instruction_exact controlled contrary emergency⟩
  · intro deviated emergency advisory notified asap
    exact (notify_call env store deviated emergency advisory notified asap).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, notify deviated emergency advisory notified asap, hv,
        notify_exact deviated emergency advisory notified asap⟩
  · intro priorityGiven requested detailed manager elapsed
    exact (priority_call env store priorityGiven requested detailed manager elapsed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, priority priorityGiven requested detailed manager elapsed, hv,
        priority_exact priorityGiven requested detailed manager elapsed⟩
  · intro other uses radarPurpose authorized
    exact (radar_call env store other uses radarPurpose authorized).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, radar other uses radarPurpose authorized, hv,
        radar_exact other uses radarPurpose authorized⟩
  · intro classA vfrWeather
    exact (cancelPlan_call env store classA vfrWeather).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, cancelPlan classA vfrWeather, hv,
        cancelPlan_exact classA vfrWeather⟩
  · intro inFlight emergency urgent necessary
    exact (immediate_call env store inFlight emergency urgent necessary).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, immediate inFlight emergency urgent necessary, hv,
        immediate_exact inFlight emergency urgent necessary⟩
  · intro deviated requested writtenReport sentAdministrator
    exact (written_call env store deviated requested writtenReport sentAdministrator).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, written deviated requested writtenReport sentAdministrator, hv,
        written_exact deviated requested writtenReport sentAdministrator⟩
  · intro navigation commercialSurface careless reckless endangers
    exact (care_call env store navigation commercialSurface careless reckless endangers).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, care navigation commercialSurface careless reckless endangers, hv,
        care_exact navigation commercialSurface careless reckless endangers⟩
  · intro ifr beyond allInformation weather fuel alternatives delays lengths
    exact (preflight_call env store ifr beyond allInformation weather fuel alternatives delays lengths).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      preflight ifr beyond allInformation weather fuel alternatives delays lengths, hv,
        preflight_exact ifr beyond allInformation weather fuel alternatives delays lengths⟩
  · intro manualRequired usedManual reliable elevation slope weight wind temperature
    exact (distance_call env store manualRequired usedManual reliable elevation slope weight wind temperature).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      distance manualRequired usedManual reliable elevation slope weight wind temperature, hv,
        distance_exact manualRequired usedManual reliable elevation slope weight wind temperature⟩
  · intro taxi takeoff landing requiredByCarrier performed essential
    exact (duties_call env store taxi takeoff landing requiredByCarrier performed essential).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, duties taxi takeoff landing requiredByCarrier performed essential, hv,
        duties_exact taxi takeoff landing requiredByCarrier performed essential⟩
  · intro taxi takeoff landing distracting interferes engaged permitted
    exact (distraction_call env store taxi takeoff landing distracting interferes engaged permitted).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, distraction taxi takeoff landing distracting interferes engaged permitted, hv,
        distraction_exact taxi takeoff landing distracting interferes engaged permitted⟩
  · intro flightTime atStation used allowed operations emergency safety employment approved
    exact (devices_call env store flightTime atStation used allowed operations emergency safety employment approved).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      devices flightTime atStation used allowed operations emergency safety employment approved,
      hv,
        devices_exact flightTime atStation used allowed operations emergency safety employment approved⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Pilot
