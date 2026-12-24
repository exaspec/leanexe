module

public import Demos.ATC.SpacingVerified
public import Verified.Call

@[expose] public section

namespace Demos.ATC.Spacing

open Wasm LeanExe.Pipeline


def srsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (lead following : UInt64),
    let out := srs lead following
    Runs false env mod 2 store
      ([lead, following].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem srs_call : srsCall compiled.module := by
  intro env store lead following
  have h := compiled.srs.pure env store (lead, following)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def sameCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (lead following feet airborne beyond turned landmarks rotor visual clear : UInt64),
    let out := same lead following feet airborne beyond turned landmarks rotor visual clear
    Runs false env mod 3 store
      ([lead, following, feet, airborne, beyond, turned, landmarks, rotor, visual, clear].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem same_call : sameCall compiled.module := by
  intro env store lead following feet airborne beyond turned landmarks rotor visual clear
  have h := compiled.same.pure env store (lead, following, feet, airborne, beyond, turned, landmarks, rotor, visual, clear)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def convergeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (first second aids : UInt64),
    let out := converge first second aids
    Runs false env mod 4 store
      ([first, second, aids].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem converge_call : convergeCall compiled.module := by
  intro env store first second aids
  have h := compiled.converge.pure env store (first, second, aids)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def pathsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed : UInt64),
    let out := paths method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed
    Runs false env mod 5 store
      ([method, arrival, departed, past, turning, clear, roll, hold, exit, turningOff, lahso, willHold, crossed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem paths_call : pathsCall compiled.module := by
  intro env store method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed
  have h := compiled.paths.pure env store (method, arrival, departed, past, turning, clear, roll, hold, exit, turningOff, lahso, willHold, crossed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "srs", 2), (0, "same", 3), (0, "converge", 4), (0, "paths", 5),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "srs" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "same" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 10 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "converge" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "paths" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 13 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    srsCall mod ∧ sameCall mod ∧ convergeCall mod ∧ pathsCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, srs_call, same_call, converge_call, paths_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (lead following : UInt64),
      Runs false env m 2 store
        ([lead, following].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (∀ m, Minimum lead.toNat following.toNat m ↔ r ≠ 0 ∧ r.toNat = m)) ∧
    (∀ (lead following feet airborne beyond turned landmarks rotor visual clear : UInt64),
      Runs false env m 3 store
        ([lead, following, feet, airborne, beyond, turned, landmarks, rotor, visual, clear].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Reply (ValidSame lead following airborne beyond turned landmarks rotor visual clear)
            (sameView lead following feet airborne beyond turned landmarks rotor visual clear).Separated r)) ∧
    (∀ (first second aids : UInt64),
      Runs false env m 4 store
        ([first, second, aids].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Reply (aids ≤ 1) (Near first.toNat second.toNat (aids = 1)) r)) ∧
    (∀ (method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed : UInt64),
      Runs false env m 5 store
        ([method, arrival, departed, past, turning, clear, roll, hold, exit, turningOff, lahso, willHold, crossed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Reply (ValidPaths method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed)
            (Applies method (pathView arrival departed past turning clear roll hold exit turningOff lahso willHold crossed)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lead following
    exact (srs_call env store lead following).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, srs lead following, hv,
        srs_iff lead following⟩
  · intro lead following feet airborne beyond turned landmarks rotor visual clear
    exact (same_call env store lead following feet airborne beyond turned landmarks rotor visual clear).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, same lead following feet airborne beyond turned landmarks rotor visual clear, hv,
        same_exact lead following feet airborne beyond turned landmarks rotor visual clear⟩
  · intro first second aids
    exact (converge_call env store first second aids).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, converge first second aids, hv,
        converge_exact first second aids⟩
  · intro method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed
    exact (paths_call env store method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, paths method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed, hv,
        paths_exact method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Spacing
