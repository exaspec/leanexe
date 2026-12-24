module

public import Demos.ATC.PatternVerified
public import Verified.Call
public import Demos.ATC.PatternProof

@[expose] public section

namespace Demos.ATC.Pattern

open Wasm LeanExe.Pipeline


def phaseCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (kind prior observation : UInt64),
    let out := phase kind prior observation
    Runs false env mod 2 store
      ([kind, prior, observation].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem phase_call : phaseCall compiled.module := by
  intro env store kind prior observation
  have h := compiled.phase.pure env store (kind, prior, observation)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def sequenceRuleCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (needed adjusted hold readback : UInt64),
    let out := sequenceRule needed adjusted hold readback
    Runs false env mod 3 store
      ([needed, adjusted, hold, readback].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem sequenceRule_call : sequenceRuleCall compiled.module := by
  intro env store needed adjusted hold readback
  have h := compiled.sequenceRule.pure env store (needed, adjusted, hold, readback)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def optionUseCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (tower approved : UInt64),
    let out := optionUse tower approved
    Runs false env mod 4 store
      ([tower, approved].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem optionUse_call : optionUseCall compiled.module := by
  intro env store tower approved
  have h := compiled.optionUse.pure env store (tower, approved)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def weatherCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (same vfr visual : UInt64),
    let out := weather same vfr visual
    Runs false env mod 5 store
      ([same, vfr, visual].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem weather_call : weatherCall compiled.module := by
  intro env store same vfr visual
  have h := compiled.weather.pure env store (same, vfr, visual)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def communicationCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (radioA radioB trafficA trafficB : UInt64),
    let out := communication radioA radioB trafficA trafficB
    Runs false env mod 6 store
      ([radioA, radioB, trafficA, trafficB].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem communication_call : communicationCall compiled.module := by
  intro env store radioA radioB trafficA trafficB
  have h := compiled.communication.pure env store (radioA, radioB, trafficA, trafficB)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def sameDirectionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (heavy third strip feet : UInt64),
    let out := sameDirection heavy third strip feet
    Runs false env mod 7 store
      ([heavy, third, strip, feet].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem sameDirection_call : sameDirectionCall compiled.module := by
  intro env store heavy third strip feet
  have h := compiled.sameDirection.pure env store (heavy, third, strip, feet)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def oppositeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night strip feet : UInt64),
    let out := opposite night strip feet
    Runs false env mod 8 store
      ([night, strip, feet].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem opposite_call : oppositeCall compiled.module := by
  intro env store night strip feet
  have h := compiled.opposite.pure env store (night, strip, feet)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def restrictedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (height holding departing personnel warned traffic advised : UInt64),
    let out := restricted height holding departing personnel warned traffic advised
    Runs false env mod 9 store
      ([height, holding, departing, personnel, warned, traffic,
      advised].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem restricted_call : restrictedCall compiled.module := by
  intro env store height holding departing personnel warned traffic advised
  have h := compiled.restricted.pure env store (height, holding, departing, personnel, warned,
      traffic, advised)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def closedTrafficCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (answered approved compatible : UInt64),
    let out := closedTraffic answered approved compatible
    Runs false env mod 10 store
      ([answered, approved, compatible].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem closedTraffic_call : closedTrafficCall compiled.module := by
  intro env store answered approved compatible
  have h := compiled.closedTraffic.pure env store (answered, approved, compatible)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def overheadCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (standardAltitude standardDirection familiar altitude direction initialReport : UInt64),
    let out := overhead standardAltitude standardDirection familiar altitude direction initialReport
    Runs false env mod 11 store
      ([standardAltitude, standardDirection, familiar, altitude, direction,
      initialReport].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem overhead_call : overheadCall compiled.module := by
  intro env store standardAltitude standardDirection familiar altitude direction initialReport
  have h := compiled.overhead.pure env store (standardAltitude, standardDirection, familiar,
      altitude, direction, initialReport)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def overheadBreakCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (standard stated reportRequired requested pathConflict timely : UInt64),
    let out := overheadBreak standard stated reportRequired requested pathConflict timely
    Runs false env mod 12 store
      ([standard, stated, reportRequired, requested, pathConflict,
      timely].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem overheadBreak_call : overheadBreakCall compiled.module := by
  intro env store standard stated reportRequired requested pathConflict timely
  have h := compiled.overheadBreak.pure env store (standard, stated, reportRequired, requested,
      pathConflict, timely)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def overheadFlightCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ifrPlan cancelledAtInitial vfr : UInt64),
    let out := overheadFlight ifrPlan cancelledAtInitial vfr
    Runs false env mod 13 store
      ([ifrPlan, cancelledAtInitial, vfr].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem overheadFlight_call : overheadFlightCall compiled.module := by
  intro env store ifrPlan cancelledAtInitial vfr
  have h := compiled.overheadFlight.pure env store (ifrPlan, cancelledAtInitial, vfr)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def practiceCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (eligible procedure steps termination exchange traffic altitudeBefore : UInt64),
    let out := practice eligible procedure steps termination exchange traffic altitudeBefore
    Runs false env mod 14 store
      ([eligible, procedure, steps, termination, exchange, traffic,
      altitudeBefore].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem practice_call : practiceCall compiled.module := by
  intro env store eligible procedure steps termination exchange traffic altitudeBefore
  have h := compiled.practice.pure env store (eligible, procedure, steps, termination, exchange,
      traffic, altitudeBefore)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def reportsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (overheadMode entry lowKey position appropriate instruction : UInt64),
    let out := reports overheadMode entry lowKey position appropriate instruction
    Runs false env mod 15 store
      ([overheadMode, entry, lowKey, position, appropriate,
      instruction].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem reports_call : reportsCall compiled.module := by
  intro env store overheadMode entry lowKey position appropriate instruction
  have h := compiled.reports.pure env store (overheadMode, entry, lowKey, position, appropriate, instruction)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "phase", 2), (0, "sequenceRule", 3),
      (0, "optionUse", 4), (0, "weather", 5), (0, "communication", 6), (0, "sameDirection", 7),
      (0, "opposite", 8), (0, "restricted", 9), (0, "closedTraffic", 10), (0, "overhead", 11),
      (0, "overheadBreak", 12), (0, "overheadFlight", 13), (0, "practice", 14),
      (0, "reports", 15),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "phase" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "sequenceRule" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "optionUse" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "weather" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "communication" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "sameDirection" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "opposite" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "restricted" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "closedTraffic" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "overhead" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "overheadBreak" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "overheadFlight" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "practice" = some 14 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[14]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "reports" = some 15 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    phaseCall mod ∧ sequenceRuleCall mod ∧ optionUseCall mod ∧ weatherCall mod ∧
      communicationCall mod ∧ sameDirectionCall mod ∧ oppositeCall mod ∧ restrictedCall mod ∧
      closedTrafficCall mod ∧ overheadCall mod ∧ overheadBreakCall mod ∧ overheadFlightCall mod ∧
      practiceCall mod ∧ reportsCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, phase_call, sequenceRule_call, optionUse_call, weather_call,
      communication_call, sameDirection_call, opposite_call, restricted_call,
      closedTraffic_call, overhead_call, overheadBreak_call, overheadFlight_call, practice_call,
      reports_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (kind prior observation : UInt64),
      Runs false env m 2 store
        ([kind, prior, observation].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ kind ∧ kind ≤ 3 ∧ prior ≤ 1 ∧ observation ≤ 3)
      (Phase kind.toNat (prior = 1) observation.toNat) r)) ∧
    (∀ (needed adjusted hold readback : UInt64),
      Runs false env m 3 store
        ([needed, adjusted, hold, readback].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (needed ≤ 1 ∧ adjusted ≤ 1 ∧ hold ≤ 1 ∧ readback ≤ 1)
      (SequenceRule (needed = 1) (adjusted = 1) (hold = 1) (readback = 1)) r)) ∧
    (∀ (tower approved : UInt64),
      Runs false env m 4 store
        ([tower, approved].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (tower ≤ 1 ∧ approved ≤ 1)
      (OptionUse (tower = 1) (approved = 1)) r)) ∧
    (∀ (same vfr visual : UInt64),
      Runs false env m 5 store
        ([same, vfr, visual].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (same ≤ 1 ∧ vfr ≤ 1 ∧ visual ≤ 1)
      (Weather (same = 1) (vfr = 1) (visual = 1)) r)) ∧
    (∀ (radioA radioB trafficA trafficB : UInt64),
      Runs false env m 6 store
        ([radioA, radioB, trafficA, trafficB].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (radioA ≤ 1 ∧ radioB ≤ 1 ∧ trafficA ≤ 1 ∧ trafficB ≤ 1)
      (Communication (radioA = 1) (radioB = 1) (trafficA = 1) (trafficB = 1)) r)) ∧
    (∀ (heavy third strip feet : UInt64),
      Runs false env m 7 store
        ([heavy, third, strip, feet].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (heavy ≤ 1 ∧ third ≤ 1 ∧ strip ≤ 1)
      (SameDirection (heavy = 1) (third = 1) (strip = 1) feet.toNat) r)) ∧
    (∀ (night strip feet : UInt64),
      Runs false env m 8 store
        ([night, strip, feet].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ strip ≤ 1)
      (Opposite (night = 1) (strip = 1) feet.toNat) r)) ∧
    (∀ (height holding departing personnel warned traffic advised : UInt64),
      Runs false env m 9 store
        ([height, holding, departing, personnel, warned, traffic, advised].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (holding ≤ 1 ∧ departing ≤ 1 ∧ personnel ≤ 1 ∧ warned ≤ 1 ∧ traffic ≤ 1 ∧
              advised ≤ 1)
      (Restricted height.toNat (holding = 1) (departing = 1) (personnel = 1) (warned = 1)
              (traffic = 1) (advised = 1)) r)) ∧
    (∀ (answered approved compatible : UInt64),
      Runs false env m 10 store
        ([answered, approved, compatible].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (answered ≤ 1 ∧ approved ≤ 1 ∧ compatible ≤ 1)
      (ClosedTraffic (answered = 1) (approved = 1) (compatible = 1)) r)) ∧
    (∀ (standardAltitude standardDirection familiar altitude direction initialReport : UInt64),
      Runs false env m 11 store
        ([standardAltitude, standardDirection, familiar, altitude, direction,
      initialReport].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (standardAltitude ≤ 1 ∧ standardDirection ≤ 1 ∧ familiar ≤ 1 ∧ altitude ≤ 1 ∧
              direction ≤ 1 ∧ initialReport ≤ 1)
      (Overhead (standardAltitude = 1) (standardDirection = 1) (familiar = 1) (altitude = 1)
              (direction = 1) (initialReport = 1)) r)) ∧
    (∀ (standard stated reportRequired requested pathConflict timely : UInt64),
      Runs false env m 12 store
        ([standard, stated, reportRequired, requested, pathConflict, timely].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (standard ≤ 1 ∧ stated ≤ 1 ∧ reportRequired ≤ 1 ∧ requested ≤ 1 ∧ pathConflict
              ≤ 1 ∧ timely ≤ 1)
      (OverheadBreak (standard = 1) (stated = 1) (reportRequired = 1) (requested = 1)
              (pathConflict = 1) (timely = 1)) r)) ∧
    (∀ (ifrPlan cancelledAtInitial vfr : UInt64),
      Runs false env m 13 store
        ([ifrPlan, cancelledAtInitial, vfr].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (ifrPlan ≤ 1 ∧ cancelledAtInitial ≤ 1 ∧ vfr ≤ 1)
      (OverheadFlight (ifrPlan = 1) (cancelledAtInitial = 1) (vfr = 1)) r)) ∧
    (∀ (eligible procedure steps termination exchange traffic altitudeBefore : UInt64),
      Runs false env m 14 store
        ([eligible, procedure, steps, termination, exchange, traffic, altitudeBefore].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (eligible ≤ 1 ∧ procedure ≤ 1 ∧ steps ≤ 1 ∧ termination ≤ 1 ∧ exchange ≤ 1 ∧
              traffic ≤ 1 ∧ altitudeBefore ≤ 1)
      (Practice (eligible = 1) (procedure = 1) (steps = 1) (termination = 1) (exchange = 1)
              (traffic = 1) (altitudeBefore = 1)) r)) ∧
    (∀ (overheadMode entry lowKey position appropriate instruction : UInt64),
      Runs false env m 15 store
        ([overheadMode, entry, lowKey, position, appropriate, instruction].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (overheadMode ≤ 1 ∧ entry ≤ 1 ∧ lowKey ≤ 1 ∧ position ≤ 1 ∧ appropriate ≤ 1 ∧
              instruction ≤ 1)
      (Reports (overheadMode = 1) (entry = 1) (lowKey = 1) (position = 1) (appropriate = 1)
              (instruction = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kind prior observation
    exact (phase_call env store kind prior observation).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, phase kind prior observation, hv,
        phase_exact kind prior observation⟩
  · intro needed adjusted hold readback
    exact (sequenceRule_call env store needed adjusted hold readback).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, sequenceRule needed adjusted hold readback, hv,
        sequenceRule_exact needed adjusted hold readback⟩
  · intro tower approved
    exact (optionUse_call env store tower approved).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, optionUse tower approved, hv,
        optionUse_exact tower approved⟩
  · intro same vfr visual
    exact (weather_call env store same vfr visual).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, weather same vfr visual, hv,
        weather_exact same vfr visual⟩
  · intro radioA radioB trafficA trafficB
    exact (communication_call env store radioA radioB trafficA trafficB).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, communication radioA radioB trafficA trafficB, hv,
        communication_exact radioA radioB trafficA trafficB⟩
  · intro heavy third strip feet
    exact (sameDirection_call env store heavy third strip feet).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, sameDirection heavy third strip feet, hv,
        sameDirection_exact heavy third strip feet⟩
  · intro night strip feet
    exact (opposite_call env store night strip feet).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, opposite night strip feet, hv,
        opposite_exact night strip feet⟩
  · intro height holding departing personnel warned traffic advised
    exact (restricted_call env store height holding departing personnel warned traffic advised).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, restricted height holding departing personnel warned traffic advised, hv,
        restricted_exact height holding departing personnel warned traffic advised⟩
  · intro answered approved compatible
    exact (closedTraffic_call env store answered approved compatible).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, closedTraffic answered approved compatible, hv,
        closedTraffic_exact answered approved compatible⟩
  · intro standardAltitude standardDirection familiar altitude direction initialReport
    exact (overhead_call env store standardAltitude standardDirection familiar altitude direction initialReport).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      overhead standardAltitude standardDirection familiar altitude direction initialReport,
      hv,
        overhead_exact standardAltitude standardDirection familiar altitude direction initialReport⟩
  · intro standard stated reportRequired requested pathConflict timely
    exact (overheadBreak_call env store standard stated reportRequired requested pathConflict timely).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      overheadBreak standard stated reportRequired requested pathConflict timely, hv,
        overheadBreak_exact standard stated reportRequired requested pathConflict timely⟩
  · intro ifrPlan cancelledAtInitial vfr
    exact (overheadFlight_call env store ifrPlan cancelledAtInitial vfr).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, overheadFlight ifrPlan cancelledAtInitial vfr, hv,
        overheadFlight_exact ifrPlan cancelledAtInitial vfr⟩
  · intro eligible procedure steps termination exchange traffic altitudeBefore
    exact (practice_call env store eligible procedure steps termination exchange traffic altitudeBefore).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      practice eligible procedure steps termination exchange traffic altitudeBefore, hv,
        practice_exact eligible procedure steps termination exchange traffic altitudeBefore⟩
  · intro overheadMode entry lowKey position appropriate instruction
    exact (reports_call env store overheadMode entry lowKey position appropriate instruction).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, reports overheadMode entry lowKey position appropriate instruction, hv,
        reports_exact overheadMode entry lowKey position appropriate instruction⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Pattern
