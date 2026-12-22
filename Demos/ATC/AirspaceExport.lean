module

public import Demos.ATC.AirspaceVerified
public import Verified.Call
public import Demos.ATC.AirspaceProof

@[expose] public section

namespace Demos.ATC.Airspace

open Wasm LeanExe.Pipeline


def inboundCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (prior maintained : UInt64),
    let out := inbound prior maintained
    Runs false env mod 2 store
      ([prior, maintained].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem inbound_call : inboundCall compiled.module := by
  intro env store prior maintained
  have h := compiled.inbound.pure env store (prior, maintained)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def outboundCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (primary operatingTower withTower asInstructed withFacility asSoon : UInt64),
    let out := outbound primary operatingTower withTower asInstructed withFacility asSoon
    Runs false env mod 3 store
      ([primary, operatingTower, withTower, asInstructed, withFacility,
      asSoon].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem outbound_call : outboundCall compiled.module := by
  intro env store primary operatingTower withTower asInstructed withFacility asSoon
  have h := compiled.outbound.pure env store (primary, operatingTower, withTower, asInstructed,
      withFacility, asSoon)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def towerContactCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (operation tower height prior maintained otherInstruction : UInt64),
    let out := towerContact operation tower height prior maintained otherInstruction
    Runs false env mod 4 store
      ([operation, tower, height, prior, maintained, otherInstruction].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem towerContact_call : towerContactCall compiled.module := by
  intro env store operation tower height prior maintained otherInstruction
  have h := compiled.towerContact.pure env store (operation, tower, height, prior, maintained,
      otherInstruction)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lostCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (flight vfr weather visual clearance : UInt64),
    let out := lost flight vfr weather visual clearance
    Runs false env mod 5 store
      ([flight, vfr, weather, visual, clearance].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem lost_call : lostCall compiled.module := by
  intro env store flight vfr weather visual clearance
  have h := compiled.lost.pure env store (flight, vfr, weather, visual, clearance)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def instrumentCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (otherwiseAuthorized visualConditions continuedVFR soon otherCompliance : UInt64),
    let out := instrument otherwiseAuthorized visualConditions continuedVFR soon otherCompliance
    Runs false env mod 6 store
      ([otherwiseAuthorized, visualConditions, continuedVFR, soon,
      otherCompliance].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem instrument_call : instrumentCall compiled.module := by
  intro env store otherwiseAuthorized visualConditions continuedVFR soon otherCompliance
  have h := compiled.instrument.pure env store (otherwiseAuthorized, visualConditions,
      continuedVFR, soon, otherCompliance)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def untoweredCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (fixed rightIndicated allRight allLeft avoids : UInt64),
    let out := untowered fixed rightIndicated allRight allLeft avoids
    Runs false env mod 7 store
      ([fixed, rightIndicated, allRight, allLeft, avoids].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem untowered_call : untoweredCall compiled.module := by
  intro env store fixed rightIndicated allRight allLeft avoids
  have h := compiled.untowered.pure env store (fixed, rightIndicated, allRight, allLeft, avoids)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def flapsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (training certification safety minimumSetting : UInt64),
    let out := flaps training certification safety minimumSetting
    Runs false env mod 8 store
      ([training, certification, safety, minimumSetting].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem flaps_call : flapsCall compiled.module := by
  intro env store training certification safety minimumSetting
  have h := compiled.flaps.pure env store (training, certification, safety, minimumSetting)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def patternCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (applicable prescribed follows : UInt64),
    let out := pattern applicable prescribed follows
    Runs false env mod 9 store
      ([applicable, prescribed, follows].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem pattern_call : patternCall compiled.module := by
  intro env store applicable prescribed follows
  have h := compiled.pattern.pure env store (applicable, prescribed, follows)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def airplaneEntryCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (clouds height maintainedUntilSafe : UInt64),
    let out := airplaneEntry clouds height maintainedUntilSafe
    Runs false env mod 10 store
      ([clouds, height, maintainedUntilSafe].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem airplaneEntry_call : airplaneEntryCall compiled.module := by
  intro env store clouds height maintainedUntilSafe
  have h := compiled.airplaneEntry.pure env store (clouds, height, maintainedUntilSafe)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def glideCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (served equipped closer fromFix fromIntercept onlyBracketing : UInt64),
    let out := glide served equipped closer fromFix fromIntercept onlyBracketing
    Runs false env mod 11 store
      ([served, equipped, closer, fromFix, fromIntercept,
      onlyBracketing].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem glide_call : glideCall compiled.module := by
  intro env store served equipped closer fromFix fromIntercept onlyBracketing
  have h := compiled.glide.pure env store (served, equipped, closer, fromFix, fromIntercept, onlyBracketing)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def slopeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (maintained onlyBracketing : UInt64),
    let out := slope maintained onlyBracketing
    Runs false env mod 12 store
      ([maintained, onlyBracketing].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem slope_call : slopeCall compiled.module := by
  intro env store maintained onlyBracketing
  have h := compiled.slope.pure env store (maintained, onlyBracketing)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def approachCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (airplane circling otherRequired left avoids : UInt64),
    let out := approach airplane circling otherRequired left avoids
    Runs false env mod 13 store
      ([airplane, circling, otherRequired, left, avoids].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem approach_call : approachCall compiled.module := by
  intro env store airplane circling otherRequired left avoids
  have h := compiled.approach.pure env store (airplane, circling, otherRequired, left, avoids)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def climbCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (procedures covered otherProcedure clouds climbed : UInt64),
    let out := climb procedures covered otherProcedure clouds climbed
    Runs false env mod 14 store
      ([procedures, covered, otherProcedure, clouds, climbed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem climb_call : climbCall compiled.module := by
  intro env store procedures covered otherProcedure clouds climbed
  have h := compiled.climb.pure env store (procedures, covered, otherProcedure, clouds, climbed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def noiseCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (assigned used safetyRequest reassigned usedNew : UInt64),
    let out := noise assigned used safetyRequest reassigned usedNew
    Runs false env mod 15 store
      ([assigned, used, safetyRequest, reassigned, usedNew].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem noise_call : noiseCall compiled.module := by
  intro env store assigned used safetyRequest reassigned usedNew
  have h := compiled.noise.pure env store (assigned, used, safetyRequest, reassigned, usedNew)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def deviationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (jurisdiction authorized covers effective : UInt64),
    let out := deviation jurisdiction authorized covers effective
    Runs false env mod 16 store
      ([jurisdiction, authorized, covers, effective].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem deviation_call : deviationCall compiled.module := by
  intro env store jurisdiction authorized covers effective
  have h := compiled.deviation.pure env store (jurisdiction, authorized, covers, effective)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def bravoCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (jurisdiction areaClearance received prior : UInt64),
    let out := bravo jurisdiction areaClearance received prior
    Runs false env mod 17 store
      ([jurisdiction, areaClearance, received, prior].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem bravo_call : bravoCall compiled.module := by
  intro env store jurisdiction areaClearance received prior
  have h := compiled.bravo.pure env store (jurisdiction, areaClearance, received, prior)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def floorRuleCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (large turbine primary withinLimits otherAuthorization aboveOrAt : UInt64),
    let out := floorRule large turbine primary withinLimits otherAuthorization aboveOrAt
    Runs false env mod 18 store
      ([large, turbine, primary, withinLimits, otherAuthorization,
      aboveOrAt].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem floorRule_call : floorRuleCall compiled.module := by
  intro env store large turbine primary withinLimits otherAuthorization aboveOrAt
  have h := compiled.floorRule.pure env store (large, turbine, primary, withinLimits,
      otherAuthorization, aboveOrAt)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def pilotCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (listed takeoffOrLanding privateOrHigher recreational sport student : UInt64),
    let out := pilot listed takeoffOrLanding privateOrHigher recreational sport student
    Runs false env mod 19 store
      ([listed, takeoffOrLanding, privateOrHigher, recreational, sport,
      student].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem pilot_call : pilotCall compiled.module := by
  intro env store listed takeoffOrLanding privateOrHigher recreational sport student
  have h := compiled.pilot.pure env store (listed, takeoffOrLanding, privateOrHigher,
      recreational, sport, student)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def navigationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ifr authorized vor tacan suitableRnav : UInt64),
    let out := navigation ifr authorized vor tacan suitableRnav
    Runs false env mod 20 store
      ([ifr, authorized, vor, tacan, suitableRnav].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem navigation_call : navigationCall compiled.module := by
  intro env store ifr authorized vor tacan suitableRnav
  have h := compiled.navigation.pure env store (ifr, authorized, vor, tacan, suitableRnav)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def radioCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (authorized operable twoWay frequencies : UInt64),
    let out := radio authorized operable twoWay frequencies
    Runs false env mod 21 store
      ([authorized, operable, twoWay, frequencies].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem radio_call : radioCall compiled.module := by
  intro env store authorized operable twoWay frequencies
  have h := compiled.radio.pure env store (authorized, operable, twoWay, frequencies)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def surveillanceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (classC areaAuthorization complies : UInt64),
    let out := surveillance classC areaAuthorization complies
    Runs false env mod 22 store
      ([classC, areaAuthorization, complies].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem surveillance_call : surveillanceCall compiled.module := by
  intro env store classC areaAuthorization complies
  have h := compiled.surveillance.pure env store (classC, areaAuthorization, complies)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "inbound", 2), (0, "outbound", 3),
      (0, "towerContact", 4), (0, "lost", 5), (0, "instrument", 6), (0, "untowered", 7),
      (0, "flaps", 8), (0, "pattern", 9), (0, "airplaneEntry", 10), (0, "glide", 11),
      (0, "slope", 12), (0, "approach", 13), (0, "climb", 14), (0, "noise", 15),
      (0, "deviation", 16), (0, "bravo", 17), (0, "floorRule", 18), (0, "pilot", 19),
      (0, "navigation", 20), (0, "radio", 21), (0, "surveillance", 22),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "inbound" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "outbound" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "towerContact" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "lost" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "instrument" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "untowered" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "flaps" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "pattern" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "airplaneEntry" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "glide" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "slope" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "approach" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "climb" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "noise" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "deviation" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "bravo" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "floorRule" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "pilot" = some 19 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "navigation" = some 20 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "radio" = some 21 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "surveillance" = some 22 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[22]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    inboundCall mod ∧ outboundCall mod ∧ towerContactCall mod ∧ lostCall mod ∧
      instrumentCall mod ∧ untoweredCall mod ∧ flapsCall mod ∧ patternCall mod ∧
      airplaneEntryCall mod ∧ glideCall mod ∧ slopeCall mod ∧ approachCall mod ∧ climbCall mod ∧
      noiseCall mod ∧ deviationCall mod ∧ bravoCall mod ∧ floorRuleCall mod ∧ pilotCall mod ∧
      navigationCall mod ∧ radioCall mod ∧ surveillanceCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, inbound_call, outbound_call, towerContact_call, lost_call,
      instrument_call, untowered_call, flaps_call, pattern_call, airplaneEntry_call, glide_call,
      slope_call, approach_call, climb_call, noise_call, deviation_call, bravo_call,
      floorRule_call, pilot_call, navigation_call, radio_call, surveillance_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (prior maintained : UInt64),
      Runs false env m 2 store
        ([prior, maintained].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (prior ≤ 1 ∧ maintained ≤ 1)
      (Inbound (prior = 1) (maintained = 1)) r)) ∧
    (∀ (primary operatingTower withTower asInstructed withFacility asSoon : UInt64),
      Runs false env m 3 store
        ([primary, operatingTower, withTower, asInstructed, withFacility, asSoon].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (primary ≤ 1 ∧ operatingTower ≤ 1 ∧ withTower ≤ 1 ∧ asInstructed ≤ 1 ∧
              withFacility ≤ 1 ∧ asSoon ≤ 1)
      (Outbound (primary = 1) (operatingTower = 1) (withTower = 1) (asInstructed = 1)
              (withFacility = 1) (asSoon = 1)) r)) ∧
    (∀ (operation tower height prior maintained otherInstruction : UInt64),
      Runs false env m 4 store
        ([operation, tower, height, prior, maintained, otherInstruction].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (operation ≤ 1 ∧ tower ≤ 1 ∧ prior ≤ 1 ∧ maintained ≤ 1 ∧ otherInstruction ≤ 1)
      (TowerContact (operation = 1) (tower = 1) height.toNat (prior = 1) (maintained = 1)
              (otherInstruction = 1)) r)) ∧
    (∀ (flight vfr weather visual clearance : UInt64),
      Runs false env m 5 store
        ([flight, vfr, weather, visual, clearance].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (flight ≤ 1 ∧ vfr ≤ 1 ∧ weather ≤ 1 ∧ visual ≤ 1 ∧ clearance ≤ 1)
      (Lost (flight = 1) (vfr = 1) (weather = 1) (visual = 1) (clearance = 1)) r)) ∧
    (∀ (otherwiseAuthorized visualConditions continuedVFR soon otherCompliance : UInt64),
      Runs false env m 6 store
        ([otherwiseAuthorized, visualConditions, continuedVFR, soon, otherCompliance].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (otherwiseAuthorized ≤ 1 ∧ visualConditions ≤ 1 ∧ continuedVFR ≤ 1 ∧ soon ≤ 1 ∧
              otherCompliance ≤ 1)
      (Instrument (otherwiseAuthorized = 1) (visualConditions = 1) (continuedVFR = 1) (soon = 1)
              (otherCompliance = 1)) r)) ∧
    (∀ (fixed rightIndicated allRight allLeft avoids : UInt64),
      Runs false env m 7 store
        ([fixed, rightIndicated, allRight, allLeft, avoids].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (fixed ≤ 1 ∧ rightIndicated ≤ 1 ∧ allRight ≤ 1 ∧ allLeft ≤ 1 ∧ avoids ≤ 1)
      (Untowered (fixed = 1) (rightIndicated = 1) (allRight = 1) (allLeft = 1) (avoids = 1)) r)) ∧
    (∀ (training certification safety minimumSetting : UInt64),
      Runs false env m 8 store
        ([training, certification, safety, minimumSetting].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (training ≤ 1 ∧ certification ≤ 1 ∧ safety ≤ 1 ∧ minimumSetting ≤ 1)
      (Flaps (training = 1) (certification = 1) (safety = 1) (minimumSetting = 1)) r)) ∧
    (∀ (applicable prescribed follows : UInt64),
      Runs false env m 9 store
        ([applicable, prescribed, follows].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (applicable ≤ 1 ∧ prescribed ≤ 1 ∧ follows ≤ 1)
      (Pattern (applicable = 1) (prescribed = 1) (follows = 1)) r)) ∧
    (∀ (clouds height maintainedUntilSafe : UInt64),
      Runs false env m 10 store
        ([clouds, height, maintainedUntilSafe].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (clouds ≤ 1 ∧ maintainedUntilSafe ≤ 1)
      (AirplaneEntry (clouds = 1) height.toNat (maintainedUntilSafe = 1)) r)) ∧
    (∀ (served equipped closer fromFix fromIntercept onlyBracketing : UInt64),
      Runs false env m 11 store
        ([served, equipped, closer, fromFix, fromIntercept, onlyBracketing].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (served ≤ 1 ∧ equipped ≤ 1 ∧ closer ≤ 1 ∧ fromFix ≤ 1 ∧ fromIntercept ≤ 1 ∧
              onlyBracketing ≤ 1)
      (Glide (served = 1) (equipped = 1) (closer = 1) (fromFix = 1) (fromIntercept = 1)
              (onlyBracketing = 1)) r)) ∧
    (∀ (maintained onlyBracketing : UInt64),
      Runs false env m 12 store
        ([maintained, onlyBracketing].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (maintained ≤ 1 ∧ onlyBracketing ≤ 1)
      (Slope (maintained = 1) (onlyBracketing = 1)) r)) ∧
    (∀ (airplane circling otherRequired left avoids : UInt64),
      Runs false env m 13 store
        ([airplane, circling, otherRequired, left, avoids].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (airplane ≤ 1 ∧ circling ≤ 1 ∧ otherRequired ≤ 1 ∧ left ≤ 1 ∧ avoids ≤ 1)
      (Approach (airplane = 1) (circling = 1) (otherRequired = 1) (left = 1) (avoids = 1)) r)) ∧
    (∀ (procedures covered otherProcedure clouds climbed : UInt64),
      Runs false env m 14 store
        ([procedures, covered, otherProcedure, clouds, climbed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (procedures ≤ 1 ∧ covered ≤ 1 ∧ otherProcedure ≤ 1 ∧ clouds ≤ 1 ∧ climbed ≤ 1)
      (Climb (procedures = 1) (covered = 1) (otherProcedure = 1) (clouds = 1) (climbed = 1)) r)) ∧
    (∀ (assigned used safetyRequest reassigned usedNew : UInt64),
      Runs false env m 15 store
        ([assigned, used, safetyRequest, reassigned, usedNew].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (assigned ≤ 1 ∧ used ≤ 1 ∧ safetyRequest ≤ 1 ∧ reassigned ≤ 1 ∧ usedNew ≤ 1)
      (Noise (assigned = 1) (used = 1) (safetyRequest = 1) (reassigned = 1) (usedNew = 1)) r)) ∧
    (∀ (jurisdiction authorized covers effective : UInt64),
      Runs false env m 16 store
        ([jurisdiction, authorized, covers, effective].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (jurisdiction ≤ 1 ∧ authorized ≤ 1 ∧ covers ≤ 1 ∧ effective ≤ 1)
      (Deviation (jurisdiction = 1) (authorized = 1) (covers = 1) (effective = 1)) r)) ∧
    (∀ (jurisdiction areaClearance received prior : UInt64),
      Runs false env m 17 store
        ([jurisdiction, areaClearance, received, prior].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (jurisdiction ≤ 1 ∧ areaClearance ≤ 1 ∧ received ≤ 1 ∧ prior ≤ 1)
      (Bravo (jurisdiction = 1) (areaClearance = 1) (received = 1) (prior = 1)) r)) ∧
    (∀ (large turbine primary withinLimits otherAuthorization aboveOrAt : UInt64),
      Runs false env m 18 store
        ([large, turbine, primary, withinLimits, otherAuthorization, aboveOrAt].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (large ≤ 1 ∧ turbine ≤ 1 ∧ primary ≤ 1 ∧ withinLimits ≤ 1 ∧ otherAuthorization
              ≤ 1 ∧ aboveOrAt ≤ 1)
      (FloorRule (large = 1) (turbine = 1) (primary = 1) (withinLimits = 1) (otherAuthorization
              = 1) (aboveOrAt = 1)) r)) ∧
    (∀ (listed takeoffOrLanding privateOrHigher recreational sport student : UInt64),
      Runs false env m 19 store
        ([listed, takeoffOrLanding, privateOrHigher, recreational, sport, student].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (listed ≤ 1 ∧ takeoffOrLanding ≤ 1 ∧ privateOrHigher ≤ 1 ∧ recreational ≤ 1 ∧
              sport ≤ 1 ∧ student ≤ 1)
      (Pilot (listed = 1) (takeoffOrLanding = 1) (privateOrHigher = 1) (recreational = 1) (sport
              = 1) (student = 1)) r)) ∧
    (∀ (ifr authorized vor tacan suitableRnav : UInt64),
      Runs false env m 20 store
        ([ifr, authorized, vor, tacan, suitableRnav].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (ifr ≤ 1 ∧ authorized ≤ 1 ∧ vor ≤ 1 ∧ tacan ≤ 1 ∧ suitableRnav ≤ 1)
      (Navigation (ifr = 1) (authorized = 1) (vor = 1) (tacan = 1) (suitableRnav = 1)) r)) ∧
    (∀ (authorized operable twoWay frequencies : UInt64),
      Runs false env m 21 store
        ([authorized, operable, twoWay, frequencies].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (authorized ≤ 1 ∧ operable ≤ 1 ∧ twoWay ≤ 1 ∧ frequencies ≤ 1)
      (Radio (authorized = 1) (operable = 1) (twoWay = 1) (frequencies = 1)) r)) ∧
    (∀ (classC areaAuthorization complies : UInt64),
      Runs false env m 22 store
        ([classC, areaAuthorization, complies].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (classC ≤ 1 ∧ areaAuthorization ≤ 1 ∧ complies ≤ 1)
      (Surveillance (classC = 1) (areaAuthorization = 1) (complies = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro prior maintained
    exact (inbound_call env store prior maintained).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, inbound prior maintained, hv,
        inbound_exact prior maintained⟩
  · intro primary operatingTower withTower asInstructed withFacility asSoon
    exact (outbound_call env store primary operatingTower withTower asInstructed withFacility asSoon).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      outbound primary operatingTower withTower asInstructed withFacility asSoon, hv,
        outbound_exact primary operatingTower withTower asInstructed withFacility asSoon⟩
  · intro operation tower height prior maintained otherInstruction
    exact (towerContact_call env store operation tower height prior maintained otherInstruction).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, towerContact operation tower height prior maintained otherInstruction, hv,
        towerContact_exact operation tower height prior maintained otherInstruction⟩
  · intro flight vfr weather visual clearance
    exact (lost_call env store flight vfr weather visual clearance).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, lost flight vfr weather visual clearance, hv,
        lost_exact flight vfr weather visual clearance⟩
  · intro otherwiseAuthorized visualConditions continuedVFR soon otherCompliance
    exact (instrument_call env store otherwiseAuthorized visualConditions continuedVFR soon otherCompliance).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      instrument otherwiseAuthorized visualConditions continuedVFR soon otherCompliance, hv,
        instrument_exact otherwiseAuthorized visualConditions continuedVFR soon otherCompliance⟩
  · intro fixed rightIndicated allRight allLeft avoids
    exact (untowered_call env store fixed rightIndicated allRight allLeft avoids).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, untowered fixed rightIndicated allRight allLeft avoids, hv,
        untowered_exact fixed rightIndicated allRight allLeft avoids⟩
  · intro training certification safety minimumSetting
    exact (flaps_call env store training certification safety minimumSetting).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, flaps training certification safety minimumSetting, hv,
        flaps_exact training certification safety minimumSetting⟩
  · intro applicable prescribed follows
    exact (pattern_call env store applicable prescribed follows).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, pattern applicable prescribed follows, hv,
        pattern_exact applicable prescribed follows⟩
  · intro clouds height maintainedUntilSafe
    exact (airplaneEntry_call env store clouds height maintainedUntilSafe).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, airplaneEntry clouds height maintainedUntilSafe, hv,
        airplaneEntry_exact clouds height maintainedUntilSafe⟩
  · intro served equipped closer fromFix fromIntercept onlyBracketing
    exact (glide_call env store served equipped closer fromFix fromIntercept onlyBracketing).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, glide served equipped closer fromFix fromIntercept onlyBracketing, hv,
        glide_exact served equipped closer fromFix fromIntercept onlyBracketing⟩
  · intro maintained onlyBracketing
    exact (slope_call env store maintained onlyBracketing).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, slope maintained onlyBracketing, hv,
        slope_exact maintained onlyBracketing⟩
  · intro airplane circling otherRequired left avoids
    exact (approach_call env store airplane circling otherRequired left avoids).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, approach airplane circling otherRequired left avoids, hv,
        approach_exact airplane circling otherRequired left avoids⟩
  · intro procedures covered otherProcedure clouds climbed
    exact (climb_call env store procedures covered otherProcedure clouds climbed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, climb procedures covered otherProcedure clouds climbed, hv,
        climb_exact procedures covered otherProcedure clouds climbed⟩
  · intro assigned used safetyRequest reassigned usedNew
    exact (noise_call env store assigned used safetyRequest reassigned usedNew).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, noise assigned used safetyRequest reassigned usedNew, hv,
        noise_exact assigned used safetyRequest reassigned usedNew⟩
  · intro jurisdiction authorized covers effective
    exact (deviation_call env store jurisdiction authorized covers effective).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, deviation jurisdiction authorized covers effective, hv,
        deviation_exact jurisdiction authorized covers effective⟩
  · intro jurisdiction areaClearance received prior
    exact (bravo_call env store jurisdiction areaClearance received prior).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, bravo jurisdiction areaClearance received prior, hv,
        bravo_exact jurisdiction areaClearance received prior⟩
  · intro large turbine primary withinLimits otherAuthorization aboveOrAt
    exact (floorRule_call env store large turbine primary withinLimits otherAuthorization aboveOrAt).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, floorRule large turbine primary withinLimits otherAuthorization aboveOrAt, hv,
        floorRule_exact large turbine primary withinLimits otherAuthorization aboveOrAt⟩
  · intro listed takeoffOrLanding privateOrHigher recreational sport student
    exact (pilot_call env store listed takeoffOrLanding privateOrHigher recreational sport student).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, pilot listed takeoffOrLanding privateOrHigher recreational sport student, hv,
        pilot_exact listed takeoffOrLanding privateOrHigher recreational sport student⟩
  · intro ifr authorized vor tacan suitableRnav
    exact (navigation_call env store ifr authorized vor tacan suitableRnav).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, navigation ifr authorized vor tacan suitableRnav, hv,
        navigation_exact ifr authorized vor tacan suitableRnav⟩
  · intro authorized operable twoWay frequencies
    exact (radio_call env store authorized operable twoWay frequencies).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, radio authorized operable twoWay frequencies, hv,
        radio_exact authorized operable twoWay frequencies⟩
  · intro classC areaAuthorization complies
    exact (surveillance_call env store classC areaAuthorization complies).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, surveillance classC areaAuthorization complies, hv,
        surveillance_exact classC areaAuthorization complies⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Airspace
