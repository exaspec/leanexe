module

public import Demos.ATC.ChronologyVerified
public import Verified.Call
public import Demos.ATC.ChronologyProof

@[expose] public section

namespace Demos.ATC.Chronology

open Wasm LeanExe.Pipeline


def possibleCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (earlier later strict : UInt64),
    let out := possible earlier later strict
    Runs false env mod 2 store
      ([earlier, later, strict].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem possible_call : possibleCall compiled.module := by
  intro env store earlier later strict
  have h := compiled.possible.pure env store (earlier, later, strict)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def assignableCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (floorTime lo hi distinct : UInt64),
    let out := assignable floorTime lo hi distinct
    Runs false env mod 3 store
      ([floorTime, lo, hi, distinct].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem assignable_call : assignableCall compiled.module := by
  intro env store floorTime lo hi distinct
  have h := compiled.assignable.pure env store (floorTime, lo, hi, distinct)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "possible", 2), (0, "assignable", 3),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "possible" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "assignable" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    possibleCall mod ∧ assignableCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, possible_call, assignable_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (earlier later strict : UInt64),
      Runs false env m 2 store
        ([earlier, later, strict].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (strict ≤ 1)
      (Possible earlier.toNat later.toNat (strict = 1)) r)) ∧
    (∀ (floorTime lo hi distinct : UInt64),
      Runs false env m 3 store
        ([floorTime, lo, hi, distinct].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (distinct ≤ 1)
      (Assignable floorTime.toNat lo.toNat hi.toNat (distinct = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_⟩
  · intro earlier later strict
    exact (possible_call env store earlier later strict).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, possible earlier later strict, hv,
        possible_exact earlier later strict⟩
  · intro floorTime lo hi distinct
    exact (assignable_call env store floorTime lo hi distinct).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, assignable floorTime lo hi distinct, hv,
        assignable_exact floorTime lo hi distinct⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Chronology
