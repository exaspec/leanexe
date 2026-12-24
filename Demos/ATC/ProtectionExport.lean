module

public import Demos.ATC.ProtectionVerified
public import Verified.Call
public import Demos.ATC.ProtectionProof

@[expose] public section

namespace Demos.ATC.Protection

open Wasm LeanExe.Pipeline


def powerCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (superHeavy abnormal : UInt64),
    let out := power superHeavy abnormal
    Runs false env mod 2 store
      ([superHeavy, abnormal].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem power_call : powerCall compiled.module := by
  intro env store superHeavy abnormal
  have h := compiled.power.pure env store (superHeavy, abnormal)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def holdCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (runway point : UInt64),
    let out := hold runway point
    Runs false env mod 3 store
      ([runway, point].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem hold_call : holdCall compiled.module := by
  intro env store runway point
  have h := compiled.hold.pure env store (runway, point)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def trafficCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (needed issued : UInt64),
    let out := traffic needed issued
    Runs false env mod 4 store
      ([needed, issued].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem traffic_call : trafficCall compiled.module := by
  intro env store needed issued
  have h := compiled.traffic.pure env store (needed, issued)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def integrityCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ceiling vis controlled : UInt64),
    let out := integrity ceiling vis controlled
    Runs false env mod 5 store
      ([ceiling, vis, controlled].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem integrity_call : integrityCall compiled.module := by
  intro env store ceiling vis controlled
  have h := compiled.integrity.pure env store (ceiling, vis, controlled)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def glideCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ceiling vis outer sight circle : UInt64),
    let out := glide ceiling vis outer sight circle
    Runs false env mod 6 store
      ([ceiling, vis, outer, sight, circle].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem glide_call : glideCall compiled.module := by
  intro env store ceiling vis outer sight circle
  have h := compiled.glide.pure env store (ceiling, vis, outer, sight, circle)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def localizerCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ceiling vis outer preceding generalApplies : UInt64),
    let out := localizer ceiling vis outer preceding generalApplies
    Runs false env mod 7 store
      ([ceiling, vis, outer, preceding, generalApplies].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem localizer_call : localizerCall compiled.module := by
  intro env store ceiling vis outer preceding generalApplies
  have h := compiled.localizer.pure env store (ceiling, vis, outer, preceding, generalApplies)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def innerCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ceiling rvr atLimit marker inside distance : UInt64),
    let out := inner ceiling rvr atLimit marker inside distance
    Runs false env mod 8 store
      ([ceiling, rvr, atLimit, marker, inside, distance].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem inner_call : innerCall compiled.module := by
  intro env store ceiling rvr atLimit marker inside distance
  have h := compiled.inner.pure env store (ceiling, rvr, atLimit, marker, inside, distance)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def advisoryCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ceiling vis announced protectedArea prompt : UInt64),
    let out := advisory ceiling vis announced protectedArea prompt
    Runs false env mod 9 store
      ([ceiling, vis, announced, protectedArea, prompt].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem advisory_call : advisoryCall compiled.module := by
  intro env store ceiling vis announced protectedArea prompt
  have h := compiled.advisory.pure env store (ceiling, vis, announced, protectedArea, prompt)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def axisCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (bounded furthest line : UInt64),
    let out := axis bounded furthest line
    Runs false env mod 10 store
      ([bounded, furthest, line].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem axis_call : axisCall compiled.module := by
  intro env store bounded furthest line
  have h := compiled.axis.pure env store (bounded, furthest, line)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def pofzCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (verticalApproach distance ceiling vis vehicle vertical : UInt64),
    let out := pofz verticalApproach distance ceiling vis vehicle vertical
    Runs false env mod 11 store
      ([verticalApproach, distance, ceiling, vis, vehicle, vertical].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem pofz_call : pofzCall compiled.module := by
  intro env store verticalApproach distance ceiling vis vehicle vertical
  have h := compiled.pofz.pure env store (verticalApproach, distance, ceiling, vis, vehicle, vertical)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def ocsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (verticalApproach distance ceiling vis penetrates vehicle height maintenance outside : UInt64),
    let out := ocs verticalApproach distance ceiling vis penetrates vehicle height maintenance outside
    Runs false env mod 12 store
      ([verticalApproach, distance, ceiling, vis, penetrates, vehicle, height, maintenance,
      outside].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem ocs_call : ocsCall compiled.module := by
  intro env store verticalApproach distance ceiling vis penetrates vehicle height maintenance outside
  have h := compiled.ocs.pure env store (verticalApproach, distance, ceiling, vis, penetrates,
      vehicle, height, maintenance, outside)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def missedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (verticalApproach ceiling vis zoneBlocked ocsBlocked issued : UInt64),
    let out := missed verticalApproach ceiling vis zoneBlocked ocsBlocked issued
    Runs false env mod 13 store
      ([verticalApproach, ceiling, vis, zoneBlocked, ocsBlocked,
      issued].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem missed_call : missedCall compiled.module := by
  intro env store verticalApproach ceiling vis zoneBlocked ocsBlocked issued
  have h := compiled.missed.pure env store (verticalApproach, ceiling, vis, zoneBlocked, ocsBlocked, issued)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "power", 2), (0, "hold", 3), (0, "traffic", 4),
      (0, "integrity", 5), (0, "glide", 6), (0, "localizer", 7), (0, "inner", 8),
      (0, "advisory", 9), (0, "axis", 10), (0, "pofz", 11), (0, "ocs", 12), (0, "missed", 13),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "power" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "hold" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "traffic" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "integrity" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "glide" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "localizer" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "inner" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "advisory" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "axis" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "pofz" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "ocs" = some 12 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[12]? =
      some ⟨List.replicate 9 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "missed" = some 13 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 6 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    powerCall mod ∧ holdCall mod ∧ trafficCall mod ∧ integrityCall mod ∧ glideCall mod ∧
      localizerCall mod ∧ innerCall mod ∧ advisoryCall mod ∧ axisCall mod ∧ pofzCall mod ∧
      ocsCall mod ∧ missedCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, power_call, hold_call, traffic_call, integrity_call, glide_call,
      localizer_call, inner_call, advisory_call, axis_call, pofz_call, ocs_call, missed_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (superHeavy abnormal : UInt64),
      Runs false env m 2 store
        ([superHeavy, abnormal].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (superHeavy ≤ 1 ∧ abnormal ≤ 1)
      (Power (superHeavy = 1) (abnormal = 1)) r)) ∧
    (∀ (runway point : UInt64),
      Runs false env m 3 store
        ([runway, point].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (runway ≤ 1 ∧ point ≤ 1)
      (Hold (runway = 1) (point = 1)) r)) ∧
    (∀ (needed issued : UInt64),
      Runs false env m 4 store
        ([needed, issued].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (needed ≤ 1 ∧ issued ≤ 1)
      (Traffic (needed = 1) (issued = 1)) r)) ∧
    (∀ (ceiling vis controlled : UInt64),
      Runs false env m 5 store
        ([ceiling, vis, controlled].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (controlled ≤ 1)
      (Integrity ceiling.toNat vis.toNat (controlled = 1)) r)) ∧
    (∀ (ceiling vis outer sight circle : UInt64),
      Runs false env m 6 store
        ([ceiling, vis, outer, sight, circle].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (outer ≤ 1 ∧ sight ≤ 1 ∧ circle ≤ 1)
      (Glide ceiling.toNat vis.toNat (outer = 1) (sight = 1) (circle = 1)) r)) ∧
    (∀ (ceiling vis outer preceding generalApplies : UInt64),
      Runs false env m 7 store
        ([ceiling, vis, outer, preceding, generalApplies].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (outer ≤ 1 ∧ preceding ≤ 3 ∧ generalApplies ≤ 1)
      (Localizer ceiling.toNat vis.toNat (outer = 1) preceding.toNat (generalApplies = 1)) r)) ∧
    (∀ (ceiling rvr atLimit marker inside distance : UInt64),
      Runs false env m 8 store
        ([ceiling, rvr, atLimit, marker, inside, distance].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (atLimit ≤ 1 ∧ marker ≤ 1 ∧ inside ≤ 1)
      (Inner ceiling.toNat rvr.toNat (atLimit = 1) (marker = 1) (inside = 1) distance.toNat) r)) ∧
    (∀ (ceiling vis announced protectedArea prompt : UInt64),
      Runs false env m 9 store
        ([ceiling, vis, announced, protectedArea, prompt].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (announced ≤ 1 ∧ protectedArea ≤ 1 ∧ prompt ≤ 1)
      (Advisory ceiling.toNat vis.toNat (announced = 1) (protectedArea = 1) (prompt = 1)) r)) ∧
    (∀ (bounded furthest line : UInt64),
      Runs false env m 10 store
        ([bounded, furthest, line].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (bounded ≤ 1)
      (Axis (bounded = 1) furthest.toNat line.toNat) r)) ∧
    (∀ (verticalApproach distance ceiling vis vehicle vertical : UInt64),
      Runs false env m 11 store
        ([verticalApproach, distance, ceiling, vis, vehicle, vertical].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (verticalApproach ≤ 1 ∧ vehicle ≤ 1 ∧ vertical ≤ 1)
      (Pofz (verticalApproach = 1) distance.toNat ceiling.toNat vis.toNat (vehicle = 1)
              (vertical = 1)) r)) ∧
    (∀ (verticalApproach distance ceiling vis penetrates vehicle height maintenance outside : UInt64),
      Runs false env m 12 store
        ([verticalApproach, distance, ceiling, vis, penetrates, vehicle, height, maintenance,
      outside].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (verticalApproach ≤ 1 ∧ penetrates ≤ 1 ∧ vehicle ≤ 1 ∧ maintenance ≤ 1 ∧
              outside ≤ 1)
      (Ocs (verticalApproach = 1) distance.toNat ceiling.toNat vis.toNat (penetrates = 1)
              (vehicle = 1) height.toNat (maintenance = 1) (outside = 1)) r)) ∧
    (∀ (verticalApproach ceiling vis zoneBlocked ocsBlocked issued : UInt64),
      Runs false env m 13 store
        ([verticalApproach, ceiling, vis, zoneBlocked, ocsBlocked, issued].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (verticalApproach ≤ 1 ∧ zoneBlocked ≤ 1 ∧ ocsBlocked ≤ 1 ∧ issued ≤ 1)
      (Missed (verticalApproach = 1) ceiling.toNat vis.toNat (zoneBlocked = 1) (ocsBlocked = 1)
              (issued = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro superHeavy abnormal
    exact (power_call env store superHeavy abnormal).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, power superHeavy abnormal, hv,
        power_exact superHeavy abnormal⟩
  · intro runway point
    exact (hold_call env store runway point).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, hold runway point, hv,
        hold_exact runway point⟩
  · intro needed issued
    exact (traffic_call env store needed issued).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, traffic needed issued, hv,
        traffic_exact needed issued⟩
  · intro ceiling vis controlled
    exact (integrity_call env store ceiling vis controlled).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, integrity ceiling vis controlled, hv,
        integrity_exact ceiling vis controlled⟩
  · intro ceiling vis outer sight circle
    exact (glide_call env store ceiling vis outer sight circle).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, glide ceiling vis outer sight circle, hv,
        glide_exact ceiling vis outer sight circle⟩
  · intro ceiling vis outer preceding generalApplies
    exact (localizer_call env store ceiling vis outer preceding generalApplies).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, localizer ceiling vis outer preceding generalApplies, hv,
        localizer_exact ceiling vis outer preceding generalApplies⟩
  · intro ceiling rvr atLimit marker inside distance
    exact (inner_call env store ceiling rvr atLimit marker inside distance).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, inner ceiling rvr atLimit marker inside distance, hv,
        inner_exact ceiling rvr atLimit marker inside distance⟩
  · intro ceiling vis announced protectedArea prompt
    exact (advisory_call env store ceiling vis announced protectedArea prompt).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, advisory ceiling vis announced protectedArea prompt, hv,
        advisory_exact ceiling vis announced protectedArea prompt⟩
  · intro bounded furthest line
    exact (axis_call env store bounded furthest line).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, axis bounded furthest line, hv,
        axis_exact bounded furthest line⟩
  · intro verticalApproach distance ceiling vis vehicle vertical
    exact (pofz_call env store verticalApproach distance ceiling vis vehicle vertical).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, pofz verticalApproach distance ceiling vis vehicle vertical, hv,
        pofz_exact verticalApproach distance ceiling vis vehicle vertical⟩
  · intro verticalApproach distance ceiling vis penetrates vehicle height maintenance outside
    exact (ocs_call env store verticalApproach distance ceiling vis penetrates vehicle height maintenance outside).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs,
      ocs verticalApproach distance ceiling vis penetrates vehicle height maintenance outside,
      hv,
        ocs_exact verticalApproach distance ceiling vis penetrates vehicle height maintenance outside⟩
  · intro verticalApproach ceiling vis zoneBlocked ocsBlocked issued
    exact (missed_call env store verticalApproach ceiling vis zoneBlocked ocsBlocked issued).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, missed verticalApproach ceiling vis zoneBlocked ocsBlocked issued, hv,
        missed_exact verticalApproach ceiling vis zoneBlocked ocsBlocked issued⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Protection
