module

public import Demos.ATC.ServiceVerified
public import Verified.Call
public import Demos.ATC.ServiceProof

@[expose] public section

namespace Demos.ATC.Service

open Wasm LeanExe.Pipeline


def avoidCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (prior area affected : UInt64),
    let out := avoid prior area affected
    Runs false env mod 2 store
      ([prior, area, affected].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem avoid_call : avoidCall compiled.module := by
  intro env store prior area affected
  have h := compiled.avoid.pure env store (prior, area, affected)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def emergencyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (onAirport routeNeeded protectedArea : UInt64),
    let out := emergency onAirport routeNeeded protectedArea
    Runs false env mod 3 store
      ([onAirport, routeNeeded, protectedArea].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem emergency_call : emergencyCall compiled.module := by
  intro env store onAirport routeNeeded protectedArea
  have h := compiled.emergency.pure env store (onAirport, routeNeeded, protectedArea)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def monitoringCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (permitted observed : UInt64),
    let out := monitoring permitted observed
    Runs false env mod 4 store
      ([permitted, observed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem monitoring_call : monitoringCall compiled.module := by
  intro env store permitted observed
  have h := compiled.monitoring.pure env store (permitted, observed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def assistCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (needed available provided : UInt64),
    let out := assist needed available provided
    Runs false env mod 5 store
      ([needed, available, provided].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem assist_call : assistCall compiled.module := by
  intro env store needed available provided
  have h := compiled.assist.pure env store (needed, available, provided)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def basisCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (trafficKnown airportKnown : UInt64),
    let out := basis trafficKnown airportKnown
    Runs false env mod 6 store
      ([trafficKnown, airportKnown].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem basis_call : basisCall compiled.module := by
  intro env store trafficKnown airportKnown
  have h := compiled.basis.pure env store (trafficKnown, airportKnown)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def preventiveCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (agreement intervened corrective : UInt64),
    let out := preventive agreement intervened corrective
    Runs false env mod 7 store
      ([agreement, intervened, corrective].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem preventive_call : preventiveCall compiled.module := by
  intro env store agreement intervened corrective
  have h := compiled.preventive.pure env store (agreement, intervened, corrective)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def trafficCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (groundObject recognizable clearPosition radarFormat displayUsed : UInt64),
    let out := traffic groundObject recognizable clearPosition radarFormat displayUsed
    Runs false env mod 8 store
      ([groundObject, recognizable, clearPosition, radarFormat,
      displayUsed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem traffic_call : trafficCall compiled.module := by
  intro env store groundObject recognizable clearPosition radarFormat displayUsed
  have h := compiled.traffic.pure env store (groundObject, recognizable, clearPosition,
      radarFormat, displayUsed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def abnormalCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (observed requested necessary informed : UInt64),
    let out := abnormal observed requested necessary informed
    Runs false env mod 9 store
      ([observed, requested, necessary, informed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem abnormal_call : abnormalCall compiled.module := by
  intro env store observed requested necessary informed
  have h := compiled.abnormal.pure env store (observed, requested, necessary, informed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def speedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (trafficPermits knots higherMinimum approved : UInt64),
    let out := speed trafficPermits knots higherMinimum approved
    Runs false env mod 10 store
      ([trafficPermits, knots, higherMinimum, approved].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem speed_call : speedCall compiled.module := by
  intro env store trafficPermits knots higherMinimum approved
  have h := compiled.speed.pure env store (trafficPermits, knots, higherMinimum, approved)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def maneuverCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (essential pilotRequest aerobatic agreement noHarm noReduction : UInt64),
    let out := maneuver essential pilotRequest aerobatic agreement noHarm noReduction
    Runs false env mod 11 store
      ([essential, pilotRequest, aerobatic, agreement, noHarm,
      noReduction].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem maneuver_call : maneuverCall compiled.module := by
  intro env store essential pilotRequest aerobatic agreement noHarm noReduction
  have h := compiled.maneuver.pure env store (essential, pilotRequest, aerobatic, agreement,
      noHarm, noReduction)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def crossingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (trafficPermits approved : UInt64),
    let out := crossing trafficPermits approved
    Runs false env mod 12 store
      ([trafficPermits, approved].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem crossing_call : crossingCall compiled.module := by
  intro env store trafficPermits approved
  have h := compiled.crossing.pure env store (trafficPermits, approved)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def contactCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (twoWay standby identified outside : UInt64),
    let out := contact twoWay standby identified outside
    Runs false env mod 13 store
      ([twoWay, standby, identified, outside].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem contact_call : contactCall compiled.module := by
  intro env store twoWay standby identified outside
  have h := compiled.contact.pure env store (twoWay, standby, identified, outside)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def outsideCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (serviceAvailable toldOutside : UInt64),
    let out := outside serviceAvailable toldOutside
    Runs false env mod 14 store
      ([serviceAvailable, toldOutside].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem outside_call : outsideCall compiled.module := by
  intro env store serviceAvailable toldOutside
  have h := compiled.outside.pure env store (serviceAvailable, toldOutside)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def ashCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (present feasible departure requiredStop rolling : UInt64),
    let out := ash present feasible departure requiredStop rolling
    Runs false env mod 15 store
      ([present, feasible, departure, requiredStop, rolling].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem ash_call : ashCall compiled.module := by
  intro env store present feasible departure requiredStop rolling
  have h := compiled.ash.pure env store (present, feasible, departure, requiredStop, rolling)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def tarmacCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (provided firstPractical disruption unableAdvised : UInt64),
    let out := tarmac provided firstPractical disruption unableAdvised
    Runs false env mod 16 store
      ([provided, firstPractical, disruption, unableAdvised].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem tarmac_call : tarmacCall compiled.module := by
  intro env store provided firstPractical disruption unableAdvised
  have h := compiled.tarmac.pure env store (provided, firstPractical, disruption, unableAdvised)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "avoid", 2), (0, "emergency", 3),
      (0, "monitoring", 4), (0, "assist", 5), (0, "basis", 6), (0, "preventive", 7),
      (0, "traffic", 8), (0, "abnormal", 9), (0, "speed", 10), (0, "maneuver", 11),
      (0, "crossing", 12), (0, "contact", 13), (0, "outside", 14), (0, "ash", 15),
      (0, "tarmac", 16),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "avoid" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "emergency" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "monitoring" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "assist" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "basis" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "preventive" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "traffic" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "abnormal" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "speed" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "maneuver" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "crossing" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "contact" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "outside" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "ash" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "tarmac" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    avoidCall mod ∧ emergencyCall mod ∧ monitoringCall mod ∧ assistCall mod ∧ basisCall mod ∧
      preventiveCall mod ∧ trafficCall mod ∧ abnormalCall mod ∧ speedCall mod ∧
      maneuverCall mod ∧ crossingCall mod ∧ contactCall mod ∧ outsideCall mod ∧ ashCall mod ∧
      tarmacCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      compiled.validity.shape.start,
    compiled.initial, avoid_call, emergency_call, monitoring_call, assist_call, basis_call,
      preventive_call, traffic_call, abnormal_call, speed_call, maneuver_call, crossing_call,
      contact_call, outside_call, ash_call, tarmac_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (prior area affected : UInt64),
      Runs false env m 2 store
        ([prior, area, affected].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (prior ≤ 1)
      (Avoid (prior = 1) area.toNat affected.toNat) r)) ∧
    (∀ (onAirport routeNeeded protectedArea : UInt64),
      Runs false env m 3 store
        ([onAirport, routeNeeded, protectedArea].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (onAirport ≤ 1 ∧ routeNeeded ≤ 1 ∧ protectedArea ≤ 1)
      (Emergency (onAirport = 1) (routeNeeded = 1) (protectedArea = 1)) r)) ∧
    (∀ (permitted observed : UInt64),
      Runs false env m 4 store
        ([permitted, observed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (permitted ≤ 1 ∧ observed ≤ 1)
      (Monitoring (permitted = 1) (observed = 1)) r)) ∧
    (∀ (needed available provided : UInt64),
      Runs false env m 5 store
        ([needed, available, provided].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (needed ≤ 1 ∧ available ≤ 1 ∧ provided ≤ 1)
      (Assist (needed = 1) (available = 1) (provided = 1)) r)) ∧
    (∀ (trafficKnown airportKnown : UInt64),
      Runs false env m 6 store
        ([trafficKnown, airportKnown].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (trafficKnown ≤ 1 ∧ airportKnown ≤ 1)
      (Basis (trafficKnown = 1) (airportKnown = 1)) r)) ∧
    (∀ (agreement intervened corrective : UInt64),
      Runs false env m 7 store
        ([agreement, intervened, corrective].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (agreement ≤ 1 ∧ intervened ≤ 1 ∧ corrective ≤ 1)
      (Preventive (agreement = 1) (intervened = 1) (corrective = 1)) r)) ∧
    (∀ (groundObject recognizable clearPosition radarFormat displayUsed : UInt64),
      Runs false env m 8 store
        ([groundObject, recognizable, clearPosition, radarFormat, displayUsed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (groundObject ≤ 1 ∧ recognizable ≤ 1 ∧ clearPosition ≤ 1 ∧ radarFormat ≤ 1 ∧
              displayUsed ≤ 1)
      (Traffic (groundObject = 1) (recognizable = 1) (clearPosition = 1) (radarFormat = 1)
              (displayUsed = 1)) r)) ∧
    (∀ (observed requested necessary informed : UInt64),
      Runs false env m 9 store
        ([observed, requested, necessary, informed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (observed ≤ 1 ∧ requested ≤ 1 ∧ necessary ≤ 1 ∧ informed ≤ 1)
      (Abnormal (observed = 1) (requested = 1) (necessary = 1) (informed = 1)) r)) ∧
    (∀ (trafficPermits knots higherMinimum approved : UInt64),
      Runs false env m 10 store
        ([trafficPermits, knots, higherMinimum, approved].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (trafficPermits ≤ 1 ∧ higherMinimum ≤ 1 ∧ approved ≤ 1)
      (Speed (trafficPermits = 1) knots.toNat (higherMinimum = 1) (approved = 1)) r)) ∧
    (∀ (essential pilotRequest aerobatic agreement noHarm noReduction : UInt64),
      Runs false env m 11 store
        ([essential, pilotRequest, aerobatic, agreement, noHarm, noReduction].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (essential ≤ 1 ∧ pilotRequest ≤ 1 ∧ aerobatic ≤ 1 ∧ agreement ≤ 1 ∧ noHarm ≤ 1
              ∧ noReduction ≤ 1)
      (Maneuver (essential = 1) (pilotRequest = 1) (aerobatic = 1) (agreement = 1) (noHarm = 1)
              (noReduction = 1)) r)) ∧
    (∀ (trafficPermits approved : UInt64),
      Runs false env m 12 store
        ([trafficPermits, approved].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (trafficPermits ≤ 1 ∧ approved ≤ 1)
      (Crossing (trafficPermits = 1) (approved = 1)) r)) ∧
    (∀ (twoWay standby identified outside : UInt64),
      Runs false env m 13 store
        ([twoWay, standby, identified, outside].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (twoWay ≤ 1 ∧ standby ≤ 1 ∧ identified ≤ 1 ∧ outside ≤ 1)
      (Contact (twoWay = 1) (standby = 1) (identified = 1) (outside = 1)) r)) ∧
    (∀ (serviceAvailable toldOutside : UInt64),
      Runs false env m 14 store
        ([serviceAvailable, toldOutside].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (serviceAvailable ≤ 1 ∧ toldOutside ≤ 1)
      (Outside (serviceAvailable = 1) (toldOutside = 1)) r)) ∧
    (∀ (present feasible departure requiredStop rolling : UInt64),
      Runs false env m 15 store
        ([present, feasible, departure, requiredStop, rolling].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (present ≤ 1 ∧ feasible ≤ 1 ∧ departure ≤ 1 ∧ requiredStop ≤ 1 ∧ rolling ≤ 1)
      (Ash (present = 1) (feasible = 1) (departure = 1) (requiredStop = 1) (rolling = 1)) r)) ∧
    (∀ (provided firstPractical disruption unableAdvised : UInt64),
      Runs false env m 16 store
        ([provided, firstPractical, disruption, unableAdvised].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (provided ≤ 1 ∧ firstPractical ≤ 1 ∧ disruption ≤ 1 ∧ unableAdvised ≤ 1)
      (Tarmac (provided = 1) (firstPractical = 1) (disruption = 1) (unableAdvised = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro prior area affected
    exact (avoid_call env store prior area affected).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, avoid prior area affected, hv,
        avoid_exact prior area affected⟩
  · intro onAirport routeNeeded protectedArea
    exact (emergency_call env store onAirport routeNeeded protectedArea).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, emergency onAirport routeNeeded protectedArea, hv,
        emergency_exact onAirport routeNeeded protectedArea⟩
  · intro permitted observed
    exact (monitoring_call env store permitted observed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, monitoring permitted observed, hv,
        monitoring_exact permitted observed⟩
  · intro needed available provided
    exact (assist_call env store needed available provided).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, assist needed available provided, hv,
        assist_exact needed available provided⟩
  · intro trafficKnown airportKnown
    exact (basis_call env store trafficKnown airportKnown).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, basis trafficKnown airportKnown, hv,
        basis_exact trafficKnown airportKnown⟩
  · intro agreement intervened corrective
    exact (preventive_call env store agreement intervened corrective).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, preventive agreement intervened corrective, hv,
        preventive_exact agreement intervened corrective⟩
  · intro groundObject recognizable clearPosition radarFormat displayUsed
    exact (traffic_call env store groundObject recognizable clearPosition radarFormat displayUsed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, traffic groundObject recognizable clearPosition radarFormat displayUsed, hv,
        traffic_exact groundObject recognizable clearPosition radarFormat displayUsed⟩
  · intro observed requested necessary informed
    exact (abnormal_call env store observed requested necessary informed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, abnormal observed requested necessary informed, hv,
        abnormal_exact observed requested necessary informed⟩
  · intro trafficPermits knots higherMinimum approved
    exact (speed_call env store trafficPermits knots higherMinimum approved).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, speed trafficPermits knots higherMinimum approved, hv,
        speed_exact trafficPermits knots higherMinimum approved⟩
  · intro essential pilotRequest aerobatic agreement noHarm noReduction
    exact (maneuver_call env store essential pilotRequest aerobatic agreement noHarm noReduction).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, maneuver essential pilotRequest aerobatic agreement noHarm noReduction, hv,
        maneuver_exact essential pilotRequest aerobatic agreement noHarm noReduction⟩
  · intro trafficPermits approved
    exact (crossing_call env store trafficPermits approved).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, crossing trafficPermits approved, hv,
        crossing_exact trafficPermits approved⟩
  · intro twoWay standby identified outside
    exact (contact_call env store twoWay standby identified outside).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, contact twoWay standby identified outside, hv,
        contact_exact twoWay standby identified outside⟩
  · intro serviceAvailable toldOutside
    exact (outside_call env store serviceAvailable toldOutside).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, outside serviceAvailable toldOutside, hv,
        outside_exact serviceAvailable toldOutside⟩
  · intro present feasible departure requiredStop rolling
    exact (ash_call env store present feasible departure requiredStop rolling).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, ash present feasible departure requiredStop rolling, hv,
        ash_exact present feasible departure requiredStop rolling⟩
  · intro provided firstPractical disruption unableAdvised
    exact (tarmac_call env store provided firstPractical disruption unableAdvised).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, tarmac provided firstPractical disruption unableAdvised, hv,
        tarmac_exact provided firstPractical disruption unableAdvised⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Service
