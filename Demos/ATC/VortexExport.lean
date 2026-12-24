module

public import Demos.ATC.VortexVerified
public import Verified.Call
public import Demos.ATC.VortexProof

@[expose] public section

namespace Demos.ATC.Vortex

open Wasm LeanExe.Pipeline


def geometryCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (p gap offset cross : UInt64),
    let out := geometry p gap offset cross
    Runs false env mod 4 store
      ([p, gap, offset, cross].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem geometry_call : geometryCall compiled.module := by
  intro env store p gap offset cross
  have h := compiled.geometry.pure env store (p, gap, offset, cross)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def secondsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (p lead following : UInt64),
    let out := seconds p lead following
    Runs false env mod 5 store
      ([p, lead, following].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem seconds_call : secondsCall compiled.module := by
  intro env store p lead following
  have h := compiled.seconds.pure env store (p, lead, following)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def elapsedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (s₀ s₁ t₀ t₁ d : UInt64),
    let out := elapsed s₀ s₁ t₀ t₁ d
    Runs false env mod 6 store
      ([s₀, s₁, t₀, t₁, d].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem elapsed_call : elapsedCall compiled.module := by
  intro env store s₀ s₁ t₀ t₁ d
  have h := compiled.elapsed.pure env store (s₀, s₁, t₀, t₁, d)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def exceptionCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (p choice lead following distance pilot suggested army sameDirection successive visual reducing : UInt64),
    let out := exception p choice lead following distance pilot suggested army sameDirection successive visual reducing
    Runs false env mod 7 store
      ([p, choice, lead, following, distance, pilot, suggested, army, sameDirection, successive, visual, reducing].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem exception_call : exceptionCall compiled.module := by
  intro env store p choice lead following distance pilot suggested army sameDirection successive visual reducing
  have h := compiled.exception.pure env store (p, choice, lead, following, distance, pilot, suggested, army, sameDirection, successive, visual, reducing)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "geometry", 4), (0, "seconds", 5), (0, "elapsed", 6), (0, "exception", 7),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "geometry" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "seconds" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "elapsed" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "exception" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 12 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    geometryCall mod ∧ secondsCall mod ∧ elapsedCall mod ∧ exceptionCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, geometry_call, seconds_call, elapsed_call, exception_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (p gap offset cross : UInt64),
      Runs false env m 4 store
        ([p, gap, offset, cross].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Answer (1 ≤ p ∧ p ≤ 13 ∧ cross ≤ 1)
            (Applies p.toNat gap.toNat offset.toNat (cross = 1)) r)) ∧
    (∀ (p lead following : UInt64),
      Runs false env m 5 store
        ([p, lead, following].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Scheduled p lead following r)) ∧
    (∀ (s₀ s₁ t₀ t₁ d : UInt64),
      Runs false env m 6 store
        ([s₀, s₁, t₀, t₁, d].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Timing s₀ s₁ t₀ t₁ d r)) ∧
    (∀ (p choice lead following distance pilot suggested army sameDirection successive visual reducing : UInt64),
      Runs false env m 7 store
        ([p, choice, lead, following, distance, pilot, suggested, army, sameDirection, successive, visual, reducing].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Answer (ValidException p choice lead following pilot suggested army sameDirection
              successive visual reducing)
            (Exception p.toNat choice.toNat (Words.classOf lead) (Words.classOf following) distance.toNat
              (pilot = 1) (suggested = 1) (army = 1) (sameDirection = 1)
              (successive = 1) (visual = 1) (reducing = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p gap offset cross
    exact (geometry_call env store p gap offset cross).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, geometry p gap offset cross, hv,
        geometry_exact p gap offset cross⟩
  · intro p lead following
    exact (seconds_call env store p lead following).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, seconds p lead following, hv,
        seconds_exact p lead following⟩
  · intro s₀ s₁ t₀ t₁ d
    exact (elapsed_call env store s₀ s₁ t₀ t₁ d).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, elapsed s₀ s₁ t₀ t₁ d, hv,
        elapsed_exact s₀ s₁ t₀ t₁ d⟩
  · intro p choice lead following distance pilot suggested army sameDirection successive visual reducing
    exact (exception_call env store p choice lead following distance pilot suggested army sameDirection successive visual reducing).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, exception p choice lead following distance pilot suggested army sameDirection successive visual reducing, hv,
        exception_exact p choice lead following distance pilot suggested army sameDirection successive visual reducing⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Vortex
