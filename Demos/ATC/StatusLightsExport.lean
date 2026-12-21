module

public import Demos.ATC.StatusLightsVerified
public import Verified.Call
public import Demos.ATC.StatusLightsProof

@[expose] public section

namespace Demos.ATC.StatusLights

open Wasm LeanExe.Pipeline


def currentCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (previous change : UInt64),
    let out := current previous change
    Runs false env mod 2 store
      ([previous, change].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem current_call : currentCall compiled.module := by
  intro env store previous change
  have h := compiled.current.pure env store (previous, change)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def scanCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (partialView visual asde : UInt64),
    let out := scan partialView visual asde
    Runs false env mod 3 store
      ([partialView, visual, asde].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem scan_call : scanCall compiled.module := by
  intro env store partialView visual asde
  have h := compiled.scan.pure env store (partialView, visual, asde)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def shutdownCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (reported examined empty illuminated : UInt64),
    let out := shutdown reported examined empty illuminated
    Runs false env mod 4 store
      ([reported, examined, empty, illuminated].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem shutdown_call : shutdownCall compiled.module := by
  intro env store reported examined empty illuminated
  have h := compiled.shutdown.pure env store (reported, examined, empty, illuminated)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def reissueCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (required observedOff stillClear applicable : UInt64),
    let out := reissue required observedOff stillClear applicable
    Runs false env mod 5 store
      ([required, observedOff, stillClear, applicable].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem reissue_call : reissueCall compiled.module := by
  intro env store required observedOff stillClear applicable
  have h := compiled.reissue.pure env store (required, observedOff, stillClear, applicable)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def operationalCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (powered trustworthy released : UInt64),
    let out := operational powered trustworthy released
    Runs false env mod 6 store
      ([powered, trustworthy, released].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem operational_call : operationalCall compiled.module := by
  intro env store powered trustworthy released
  have h := compiled.operational.pure env store (powered, trustworthy, released)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def requestedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (request adjusted : UInt64),
    let out := requested request adjusted
    Runs false env mod 7 store
      ([request, adjusted].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem requested_call : requestedCall compiled.module := by
  intro env store request adjusted
  have h := compiled.requested.pure env store (request, adjusted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "current", 2), (0, "scan", 3), (0, "shutdown", 4),
      (0, "reissue", 5), (0, "operational", 6), (0, "requested", 7),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "current" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "scan" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "shutdown" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "reissue" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "operational" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "requested" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    currentCall mod ∧ scanCall mod ∧ shutdownCall mod ∧ reissueCall mod ∧ operationalCall mod ∧
      requestedCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      compiled.validity.shape.start,
    compiled.initial, current_call, scan_call, shutdown_call, reissue_call, operational_call, requested_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (previous change : UInt64),
      Runs false env m 2 store
        ([previous, change].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (previous ≤ 1 ∧ change ≤ 2)
      (Current (previous = 1) change.toNat) r)) ∧
    (∀ (partialView visual asde : UInt64),
      Runs false env m 3 store
        ([partialView, visual, asde].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (partialView ≤ 1 ∧ visual ≤ 1 ∧ asde ≤ 1)
      (Scan (partialView = 1) (visual = 1) (asde = 1)) r)) ∧
    (∀ (reported examined empty illuminated : UInt64),
      Runs false env m 4 store
        ([reported, examined, empty, illuminated].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (reported ≤ 1 ∧ examined ≤ 1 ∧ empty ≤ 1 ∧ illuminated ≤ 1)
      (Shutdown (reported = 1) (examined = 1) (empty = 1) (illuminated = 1)) r)) ∧
    (∀ (required observedOff stillClear applicable : UInt64),
      Runs false env m 5 store
        ([required, observedOff, stillClear, applicable].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (required ≤ 1 ∧ observedOff ≤ 1 ∧ stillClear ≤ 1 ∧ applicable ≤ 1)
      (Reissue (required = 1) (observedOff = 1) (stillClear = 1) (applicable = 1)) r)) ∧
    (∀ (powered trustworthy released : UInt64),
      Runs false env m 6 store
        ([powered, trustworthy, released].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (powered ≤ 1 ∧ trustworthy ≤ 1 ∧ released ≤ 1)
      (Operational (powered = 1) (trustworthy = 1) (released = 1)) r)) ∧
    (∀ (request adjusted : UInt64),
      Runs false env m 7 store
        ([request, adjusted].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (request ≤ 1 ∧ adjusted ≤ 1)
      (Requested (request = 1) (adjusted = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro previous change
    exact (current_call env store previous change).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, current previous change, hv,
        current_exact previous change⟩
  · intro partialView visual asde
    exact (scan_call env store partialView visual asde).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, scan partialView visual asde, hv,
        scan_exact partialView visual asde⟩
  · intro reported examined empty illuminated
    exact (shutdown_call env store reported examined empty illuminated).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, shutdown reported examined empty illuminated, hv,
        shutdown_exact reported examined empty illuminated⟩
  · intro required observedOff stillClear applicable
    exact (reissue_call env store required observedOff stillClear applicable).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, reissue required observedOff stillClear applicable, hv,
        reissue_exact required observedOff stillClear applicable⟩
  · intro powered trustworthy released
    exact (operational_call env store powered trustworthy released).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, operational powered trustworthy released, hv,
        operational_exact powered trustworthy released⟩
  · intro request adjusted
    exact (requested_call env store request adjusted).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, requested request adjusted, hv,
        requested_exact request adjusted⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.StatusLights
