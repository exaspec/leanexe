module

public import Demos.ATC.InstructionVerified
public import Verified.Call
public import Demos.ATC.InstructionProof

@[expose] public section

namespace Demos.ATC.Instruction

open Wasm LeanExe.Pipeline


def authorityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (approved matchedPoint crossing verbal startsCross matchedRunway : UInt64),
    let out := authority approved matchedPoint crossing verbal startsCross matchedRunway
    Runs false env mod 2 store
      ([approved, matchedPoint, crossing, verbal, startsCross,
      matchedRunway].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem authority_call : authorityCall compiled.module := by
  intro env store approved matchedPoint crossing verbal startsCross matchedRunway
  have h := compiled.authority.pure env store (approved, matchedPoint, crossing, verbal,
      startsCross, matchedRunway)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def completionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (verbal visual directive : UInt64),
    let out := completion verbal visual directive
    Runs false env mod 3 store
      ([verbal, visual, directive].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem completion_call : completionCall compiled.module := by
  intro env store verbal visual directive
  have h := compiled.completion.pure env store (verbal, visual, directive)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def frequencyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (directLocal ground coordinated directed : UInt64),
    let out := frequency directLocal ground coordinated directed
    Runs false env mod 4 store
      ([directLocal, ground, coordinated, directed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem frequency_call : frequencyCall compiled.module := by
  intro env store directLocal ground coordinated directed
  have h := compiled.frequency.pure env store (directLocal, ground, coordinated, directed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def activationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (alreadyActive coordinated : UInt64),
    let out := activation alreadyActive coordinated
    Runs false env mod 5 store
      ([alreadyActive, coordinated].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem activation_call : activationCall compiled.module := by
  intro env store alreadyActive coordinated
  have h := compiled.activation.pure env store (alreadyActive, coordinated)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def exchangeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (identified locations intersection method : UInt64),
    let out := exchange identified locations intersection method
    Runs false env mod 6 store
      ([identified, locations, intersection, method].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem exchange_call : exchangeCall compiled.module := by
  intro env store identified locations intersection method
  have h := compiled.exchange.pure env store (identified, locations, intersection, method)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def methodCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (agreement specific radio light : UInt64),
    let out := method agreement specific radio light
    Runs false env mod 7 store
      ([agreement, specific, radio, light].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem method_call : methodCall compiled.module := by
  intro env store agreement specific radio light
  have h := compiled.method.pure env store (agreement, specific, radio, light)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def followCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (observed complying unambiguous crossing clearance held : UInt64),
    let out := follow observed complying unambiguous crossing clearance held
    Runs false env mod 8 store
      ([observed, complying, unambiguous, crossing, clearance, held].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem follow_call : followCall compiled.module := by
  intro env store observed complying unambiguous crossing clearance held
  have h := compiled.follow.pure env store (observed, complying, unambiguous, crossing, clearance, held)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def conditionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (arrivalMovement departureRoll : UInt64),
    let out := condition arrivalMovement departureRoll
    Runs false env mod 9 store
      ([arrivalMovement, departureRoll].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem condition_call : conditionCall compiled.module := by
  intro env store arrivalMovement departureRoll
  have h := compiled.condition.pure env store (arrivalMovement, departureRoll)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def checksCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (specific unrestricted holdRequired holdGiven : UInt64),
    let out := checks specific unrestricted holdRequired holdGiven
    Runs false env mod 10 store
      ([specific, unrestricted, holdRequired, holdGiven].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem checks_call : checksCall compiled.module := by
  intro env store specific unrestricted holdRequired holdGiven
  have h := compiled.checks.pure env store (specific, unrestricted, holdRequired, holdGiven)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def prefixTypeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (aircraft runway wordCode appropriate : UInt64),
    let out := prefixType aircraft runway wordCode appropriate
    Runs false env mod 11 store
      ([aircraft, runway, wordCode, appropriate].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem prefixType_call : prefixTypeCall compiled.module := by
  intro env store aircraft runway wordCode appropriate
  have h := compiled.prefixType.pure env store (aircraft, runway, wordCode, appropriate)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def lengthDueCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested military applicableDirective givenLength : UInt64),
    let out := lengthDue requested military applicableDirective givenLength
    Runs false env mod 12 store
      ([requested, military, applicableDirective, givenLength].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem lengthDue_call : lengthDueCall compiled.module := by
  intro env store requested military applicableDirective givenLength
  have h := compiled.lengthDue.pure env store (requested, military, applicableDirective, givenLength)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def distanceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (measured announced actualMeasurement : UInt64),
    let out := distance measured announced actualMeasurement
    Runs false env mod 13 store
      ([measured, announced, actualMeasurement].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem distance_call : distanceCall compiled.module := by
  intro env store measured announced actualMeasurement
  have h := compiled.distance.pure env store (measured, announced, actualMeasurement)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def fullLengthCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (temporary permanent published : UInt64),
    let out := fullLength temporary permanent published
    Runs false env mod 14 store
      ([temporary, permanent, published].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem fullLength_call : fullLengthCall compiled.module := by
  intro env store temporary permanent published
  have h := compiled.fullLength.pure env store (temporary, permanent, published)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def routeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies : UInt64),
    let out := route aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies
    Runs false env mod 15 store
      ([aircraftToRunway, runwayFirst, assignmentConfirmed, specific, omitted,
      exceptionApplies].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem route_call : routeCall compiled.module := by
  intro env store aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies
  have h := compiled.route.pure env store (aircraftToRunway, runwayFirst, assignmentConfirmed,
      specific, omitted, exceptionApplies)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def limitCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (runway toPoint fullRoute thenHold instructed : UInt64),
    let out := limit runway toPoint fullRoute thenHold instructed
    Runs false env mod 16 store
      ([runway, toPoint, fullRoute, thenHold, instructed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem limit_call : limitCall compiled.module := by
  intro env store runway toPoint fullRoute thenHold instructed
  have h := compiled.limit.pure env store (runway, toPoint, fullRoute, thenHold, instructed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def afterCrossingCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (specificPoint previouslyIssued issuedAfter : UInt64),
    let out := afterCrossing specificPoint previouslyIssued issuedAfter
    Runs false env mod 17 store
      ([specificPoint, previouslyIssued, issuedAfter].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem afterCrossing_call : afterCrossingCall compiled.module := by
  intro env store specificPoint previouslyIssued issuedAfter
  have h := compiled.afterCrossing.pure env store (specificPoint, previouslyIssued, issuedAfter)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def progressiveCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (requested conditions reducedVisibility provided : UInt64),
    let out := progressive requested conditions reducedVisibility provided
    Runs false env mod 18 store
      ([requested, conditions, reducedVisibility, provided].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem progressive_call : progressiveCall compiled.module := by
  intro env store requested conditions reducedVisibility provided
  have h := compiled.progressive.pure env store (requested, conditions, reducedVisibility, provided)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def urgencyCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (withoutDelay trafficNeeded trafficGiven : UInt64),
    let out := urgency withoutDelay trafficNeeded trafficGiven
    Runs false env mod 19 store
      ([withoutDelay, trafficNeeded, trafficGiven].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem urgency_call : urgencyCall compiled.module := by
  intro env store withoutDelay trafficNeeded trafficGiven
  have h := compiled.urgency.pure env store (withoutDelay, trafficNeeded, trafficGiven)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def approachHoldCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (hold namedRunway namedArea : UInt64),
    let out := approachHold hold namedRunway namedArea
    Runs false env mod 20 store
      ([hold, namedRunway, namedArea].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem approachHold_call : approachHoldCall compiled.module := by
  intro env store hold namedRunway namedArea
  have h := compiled.approachHold.pure env store (hold, namedRunway, namedArea)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def powerCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (heavy excess : UInt64),
    let out := power heavy excess
    Runs false env mod 21 store
      ([heavy, excess].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem power_call : powerCall compiled.module := by
  intro env store heavy excess
  have h := compiled.power.pure env store (heavy, excess)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def washCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (susceptible close taxiing : UInt64),
    let out := wash susceptible close taxiing
    Runs false env mod 22 store
      ([susceptible, close, taxiing].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem wash_call : washCall compiled.module := by
  intro env store susceptible close taxiing
  have h := compiled.wash.pure env store (susceptible, close, taxiing)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def proximityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (holdRunway holdPoint trafficNeeded trafficGiven : UInt64),
    let out := proximity holdRunway holdPoint trafficNeeded trafficGiven
    Runs false env mod 23 store
      ([holdRunway, holdPoint, trafficNeeded, trafficGiven].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem proximity_call : proximityCall compiled.module := by
  intro env store holdRunway holdPoint trafficNeeded trafficGiven
  have h := compiled.proximity.pure env store (holdRunway, holdPoint, trafficNeeded, trafficGiven)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "authority", 2), (0, "completion", 3),
      (0, "frequency", 4), (0, "activation", 5), (0, "exchange", 6), (0, "method", 7),
      (0, "follow", 8), (0, "condition", 9), (0, "checks", 10), (0, "prefixType", 11),
      (0, "lengthDue", 12), (0, "distance", 13), (0, "fullLength", 14), (0, "route", 15),
      (0, "limit", 16), (0, "afterCrossing", 17), (0, "progressive", 18), (0, "urgency", 19),
      (0, "approachHold", 20), (0, "power", 21), (0, "wash", 22), (0, "proximity", 23),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "authority" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "completion" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "frequency" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "activation" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "exchange" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "method" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "follow" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "condition" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "checks" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "prefixType" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "lengthDue" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "distance" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "fullLength" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "route" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "limit" = some 16 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "afterCrossing" = some 17 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "progressive" = some 18 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "urgency" = some 19 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "approachHold" = some 20 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "power" = some 21 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "wash" = some 22 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[22]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "proximity" = some 23 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[23]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    authorityCall mod ∧ completionCall mod ∧ frequencyCall mod ∧ activationCall mod ∧
      exchangeCall mod ∧ methodCall mod ∧ followCall mod ∧ conditionCall mod ∧ checksCall mod ∧
      prefixTypeCall mod ∧ lengthDueCall mod ∧ distanceCall mod ∧ fullLengthCall mod ∧
      routeCall mod ∧ limitCall mod ∧ afterCrossingCall mod ∧ progressiveCall mod ∧
      urgencyCall mod ∧ approachHoldCall mod ∧ powerCall mod ∧ washCall mod ∧ proximityCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, authority_call, completion_call, frequency_call, activation_call,
      exchange_call, method_call, follow_call, condition_call, checks_call, prefixType_call,
      lengthDue_call, distance_call, fullLength_call, route_call, limit_call,
      afterCrossing_call, progressive_call, urgency_call, approachHold_call, power_call,
      wash_call, proximity_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (approved matchedPoint crossing verbal startsCross matchedRunway : UInt64),
      Runs false env m 2 store
        ([approved, matchedPoint, crossing, verbal, startsCross, matchedRunway].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (approved ≤ 1 ∧ matchedPoint ≤ 1 ∧ crossing ≤ 1 ∧ verbal ≤ 1 ∧ startsCross ≤ 1
              ∧ matchedRunway ≤ 1)
      (Authority (approved = 1) (matchedPoint = 1) (crossing = 1) (verbal = 1) (startsCross = 1)
              (matchedRunway = 1)) r)) ∧
    (∀ (verbal visual directive : UInt64),
      Runs false env m 3 store
        ([verbal, visual, directive].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (verbal ≤ 1 ∧ visual ≤ 1 ∧ directive ≤ 1)
      (Completion (verbal = 1) (visual = 1) (directive = 1)) r)) ∧
    (∀ (directLocal ground coordinated directed : UInt64),
      Runs false env m 4 store
        ([directLocal, ground, coordinated, directed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (directLocal ≤ 1 ∧ ground ≤ 1 ∧ coordinated ≤ 1 ∧ directed ≤ 1)
      (Frequency (directLocal = 1) (ground = 1) (coordinated = 1) (directed = 1)) r)) ∧
    (∀ (alreadyActive coordinated : UInt64),
      Runs false env m 5 store
        ([alreadyActive, coordinated].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (alreadyActive ≤ 1 ∧ coordinated ≤ 1)
      (Activation (alreadyActive = 1) (coordinated = 1)) r)) ∧
    (∀ (identified locations intersection method : UInt64),
      Runs false env m 6 store
        ([identified, locations, intersection, method].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (identified ≤ 1 ∧ locations ≤ 1 ∧ intersection ≤ 1 ∧ 1 ≤ method ∧ method ≤ 4)
      (Exchange (identified = 1) (locations = 1) (intersection = 1) method.toNat) r)) ∧
    (∀ (agreement specific radio light : UInt64),
      Runs false env m 7 store
        ([agreement, specific, radio, light].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (agreement ≤ 1 ∧ specific ≤ 1 ∧ radio ≤ 1 ∧ light ≤ 1)
      (Method (agreement = 1) (specific = 1) (radio = 1) (light = 1)) r)) ∧
    (∀ (observed complying unambiguous crossing clearance held : UInt64),
      Runs false env m 8 store
        ([observed, complying, unambiguous, crossing, clearance, held].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (observed ≤ 1 ∧ complying ≤ 1 ∧ unambiguous ≤ 1 ∧ crossing ≤ 1 ∧ clearance ≤ 1
              ∧ held ≤ 1)
      (Follow (observed = 1) (complying = 1) (unambiguous = 1) (crossing = 1) (clearance = 1)
              (held = 1)) r)) ∧
    (∀ (arrivalMovement departureRoll : UInt64),
      Runs false env m 9 store
        ([arrivalMovement, departureRoll].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (arrivalMovement ≤ 1 ∧ departureRoll ≤ 1)
      (Condition (arrivalMovement = 1) (departureRoll = 1)) r)) ∧
    (∀ (specific unrestricted holdRequired holdGiven : UInt64),
      Runs false env m 10 store
        ([specific, unrestricted, holdRequired, holdGiven].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (specific ≤ 1 ∧ unrestricted ≤ 1 ∧ holdRequired ≤ 1 ∧ holdGiven ≤ 1)
      (Checks (specific = 1) (unrestricted = 1) (holdRequired = 1) (holdGiven = 1)) r)) ∧
    (∀ (aircraft runway wordCode appropriate : UInt64),
      Runs false env m 11 store
        ([aircraft, runway, wordCode, appropriate].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (aircraft ≤ 1 ∧ runway ≤ 1 ∧ 1 ≤ wordCode ∧ wordCode ≤ 5 ∧ appropriate ≤ 1)
      (PrefixType (aircraft = 1) (runway = 1) wordCode.toNat (appropriate = 1)) r)) ∧
    (∀ (requested military applicableDirective givenLength : UInt64),
      Runs false env m 12 store
        ([requested, military, applicableDirective, givenLength].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ military ≤ 1 ∧ applicableDirective ≤ 1 ∧ givenLength ≤ 1)
      (LengthDue (requested = 1) (military = 1) (applicableDirective = 1) (givenLength = 1)) r)) ∧
    (∀ (measured announced actualMeasurement : UInt64),
      Runs false env m 13 store
        ([measured, announced, actualMeasurement].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (actualMeasurement ≤ 1)
      (Distance measured.toNat announced.toNat (actualMeasurement = 1)) r)) ∧
    (∀ (temporary permanent published : UInt64),
      Runs false env m 14 store
        ([temporary, permanent, published].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (temporary ≤ 1 ∧ permanent ≤ 1 ∧ published ≤ 1)
      (FullLength (temporary = 1) (permanent = 1) (published = 1)) r)) ∧
    (∀ (aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies : UInt64),
      Runs false env m 15 store
        ([aircraftToRunway, runwayFirst, assignmentConfirmed, specific, omitted,
      exceptionApplies].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (aircraftToRunway ≤ 1 ∧ runwayFirst ≤ 1 ∧ assignmentConfirmed ≤ 1 ∧ specific ≤
              1 ∧ omitted ≤ 1 ∧ exceptionApplies ≤ 1)
      (Route (aircraftToRunway = 1) (runwayFirst = 1) (assignmentConfirmed = 1) (specific = 1)
              (omitted = 1) (exceptionApplies = 1)) r)) ∧
    (∀ (runway toPoint fullRoute thenHold instructed : UInt64),
      Runs false env m 16 store
        ([runway, toPoint, fullRoute, thenHold, instructed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (runway ≤ 1 ∧ toPoint ≤ 1 ∧ fullRoute ≤ 1 ∧ thenHold ≤ 1 ∧ instructed ≤ 1)
      (Limit (runway = 1) (toPoint = 1) (fullRoute = 1) (thenHold = 1) (instructed = 1)) r)) ∧
    (∀ (specificPoint previouslyIssued issuedAfter : UInt64),
      Runs false env m 17 store
        ([specificPoint, previouslyIssued, issuedAfter].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (specificPoint ≤ 1 ∧ previouslyIssued ≤ 1 ∧ issuedAfter ≤ 1)
      (AfterCrossing (specificPoint = 1) (previouslyIssued = 1) (issuedAfter = 1)) r)) ∧
    (∀ (requested conditions reducedVisibility provided : UInt64),
      Runs false env m 18 store
        ([requested, conditions, reducedVisibility, provided].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (requested ≤ 1 ∧ conditions ≤ 1 ∧ reducedVisibility ≤ 1 ∧ provided ≤ 1)
      (Progressive (requested = 1) (conditions = 1) (reducedVisibility = 1) (provided = 1)) r)) ∧
    (∀ (withoutDelay trafficNeeded trafficGiven : UInt64),
      Runs false env m 19 store
        ([withoutDelay, trafficNeeded, trafficGiven].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (withoutDelay ≤ 1 ∧ trafficNeeded ≤ 1 ∧ trafficGiven ≤ 1)
      (Urgency (withoutDelay = 1) (trafficNeeded = 1) (trafficGiven = 1)) r)) ∧
    (∀ (hold namedRunway namedArea : UInt64),
      Runs false env m 20 store
        ([hold, namedRunway, namedArea].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (hold ≤ 1 ∧ namedRunway ≤ 1 ∧ namedArea ≤ 1)
      (ApproachHold (hold = 1) (namedRunway = 1) (namedArea = 1)) r)) ∧
    (∀ (heavy excess : UInt64),
      Runs false env m 21 store
        ([heavy, excess].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (heavy ≤ 1 ∧ excess ≤ 1)
      (Power (heavy = 1) (excess = 1)) r)) ∧
    (∀ (susceptible close taxiing : UInt64),
      Runs false env m 22 store
        ([susceptible, close, taxiing].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (susceptible ≤ 1 ∧ close ≤ 1 ∧ taxiing ≤ 1)
      (Wash (susceptible = 1) (close = 1) (taxiing = 1)) r)) ∧
    (∀ (holdRunway holdPoint trafficNeeded trafficGiven : UInt64),
      Runs false env m 23 store
        ([holdRunway, holdPoint, trafficNeeded, trafficGiven].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (holdRunway ≤ 1 ∧ holdPoint ≤ 1 ∧ trafficNeeded ≤ 1 ∧ trafficGiven ≤ 1)
      (Proximity (holdRunway = 1) (holdPoint = 1) (trafficNeeded = 1) (trafficGiven = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro approved matchedPoint crossing verbal startsCross matchedRunway
    exact (authority_call env store approved matchedPoint crossing verbal startsCross matchedRunway).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, authority approved matchedPoint crossing verbal startsCross matchedRunway, hv,
        authority_exact approved matchedPoint crossing verbal startsCross matchedRunway⟩
  · intro verbal visual directive
    exact (completion_call env store verbal visual directive).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, completion verbal visual directive, hv,
        completion_exact verbal visual directive⟩
  · intro directLocal ground coordinated directed
    exact (frequency_call env store directLocal ground coordinated directed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, frequency directLocal ground coordinated directed, hv,
        frequency_exact directLocal ground coordinated directed⟩
  · intro alreadyActive coordinated
    exact (activation_call env store alreadyActive coordinated).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, activation alreadyActive coordinated, hv,
        activation_exact alreadyActive coordinated⟩
  · intro identified locations intersection method
    exact (exchange_call env store identified locations intersection method).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, exchange identified locations intersection method, hv,
        exchange_exact identified locations intersection method⟩
  · intro agreement specific radio light
    exact (method_call env store agreement specific radio light).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, method agreement specific radio light, hv,
        method_exact agreement specific radio light⟩
  · intro observed complying unambiguous crossing clearance held
    exact (follow_call env store observed complying unambiguous crossing clearance held).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, follow observed complying unambiguous crossing clearance held, hv,
        follow_exact observed complying unambiguous crossing clearance held⟩
  · intro arrivalMovement departureRoll
    exact (condition_call env store arrivalMovement departureRoll).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, condition arrivalMovement departureRoll, hv,
        condition_exact arrivalMovement departureRoll⟩
  · intro specific unrestricted holdRequired holdGiven
    exact (checks_call env store specific unrestricted holdRequired holdGiven).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, checks specific unrestricted holdRequired holdGiven, hv,
        checks_exact specific unrestricted holdRequired holdGiven⟩
  · intro aircraft runway wordCode appropriate
    exact (prefixType_call env store aircraft runway wordCode appropriate).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, prefixType aircraft runway wordCode appropriate, hv,
        prefixType_exact aircraft runway wordCode appropriate⟩
  · intro requested military applicableDirective givenLength
    exact (lengthDue_call env store requested military applicableDirective givenLength).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, lengthDue requested military applicableDirective givenLength, hv,
        lengthDue_exact requested military applicableDirective givenLength⟩
  · intro measured announced actualMeasurement
    exact (distance_call env store measured announced actualMeasurement).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, distance measured announced actualMeasurement, hv,
        distance_exact measured announced actualMeasurement⟩
  · intro temporary permanent published
    exact (fullLength_call env store temporary permanent published).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, fullLength temporary permanent published, hv,
        fullLength_exact temporary permanent published⟩
  · intro aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies
    exact (route_call env store aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      route aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies,
      hv,
        route_exact aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies⟩
  · intro runway toPoint fullRoute thenHold instructed
    exact (limit_call env store runway toPoint fullRoute thenHold instructed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, limit runway toPoint fullRoute thenHold instructed, hv,
        limit_exact runway toPoint fullRoute thenHold instructed⟩
  · intro specificPoint previouslyIssued issuedAfter
    exact (afterCrossing_call env store specificPoint previouslyIssued issuedAfter).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, afterCrossing specificPoint previouslyIssued issuedAfter, hv,
        afterCrossing_exact specificPoint previouslyIssued issuedAfter⟩
  · intro requested conditions reducedVisibility provided
    exact (progressive_call env store requested conditions reducedVisibility provided).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, progressive requested conditions reducedVisibility provided, hv,
        progressive_exact requested conditions reducedVisibility provided⟩
  · intro withoutDelay trafficNeeded trafficGiven
    exact (urgency_call env store withoutDelay trafficNeeded trafficGiven).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, urgency withoutDelay trafficNeeded trafficGiven, hv,
        urgency_exact withoutDelay trafficNeeded trafficGiven⟩
  · intro hold namedRunway namedArea
    exact (approachHold_call env store hold namedRunway namedArea).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, approachHold hold namedRunway namedArea, hv,
        approachHold_exact hold namedRunway namedArea⟩
  · intro heavy excess
    exact (power_call env store heavy excess).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, power heavy excess, hv,
        power_exact heavy excess⟩
  · intro susceptible close taxiing
    exact (wash_call env store susceptible close taxiing).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, wash susceptible close taxiing, hv,
        wash_exact susceptible close taxiing⟩
  · intro holdRunway holdPoint trafficNeeded trafficGiven
    exact (proximity_call env store holdRunway holdPoint trafficNeeded trafficGiven).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, proximity holdRunway holdPoint trafficNeeded trafficGiven, hv,
        proximity_exact holdRunway holdPoint trafficNeeded trafficGiven⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Instruction
