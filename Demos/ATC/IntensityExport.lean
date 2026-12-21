module

public import Demos.ATC.IntensityVerified
public import Verified.Call
public import Demos.ATC.IntensityProof

@[expose] public section

namespace Demos.ATC.Intensity

open Wasm LeanExe.Pipeline


def threeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night vis level : UInt64),
    let out := three night vis level
    Runs false env mod 2 store
      ([night, vis, level].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem three_call : threeCall compiled.module := by
  intro env store night vis level
  have h := compiled.three.pure env store (night, vis, level)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def slopeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (threeStep period level : UInt64),
    let out := slope threeStep period level
    Runs false env mod 3 store
      ([threeStep, period, level].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem slope_call : slopeCall compiled.module := by
  intro env store threeStep period level
  have h := compiled.slope.pure env store (threeStep, period, level)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def pathCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night level : UInt64),
    let out := path night level
    Runs false env mod 4 store
      ([night, level].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem path_call : pathCall compiled.module := by
  intro env store night level
  have h := compiled.path.pure env store (night, level)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def alsCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night vis hasRvr rvr level : UInt64),
    let out := als night vis hasRvr rvr level
    Runs false env mod 5 store
      ([night, vis, hasRvr, rvr, level].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem als_call : alsCall compiled.module := by
  intro env store night vis hasRvr rvr level
  have h := compiled.als.pure env store (night, vis, hasRvr, rvr, level)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def railCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night vis high fitted railOn : UInt64),
    let out := rail night vis high fitted railOn
    Runs false env mod 6 store
      ([night, vis, high, fitted, railOn].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem rail_call : railCall compiled.module := by
  intro env store night vis high fitted railOn
  have h := compiled.rail.pure env store (night, vis, high, fitted, railOn)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def unstaffedCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (threeStep linkAvailable activated level : UInt64),
    let out := unstaffed threeStep linkAvailable activated level
    Runs false env mod 7 store
      ([threeStep, linkAvailable, activated, level].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem unstaffed_call : unstaffedCall compiled.module := by
  intro env store threeStep linkAvailable activated level
  have h := compiled.unstaffed.pure env store (threeStep, linkAvailable, activated, level)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def highCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night vis level : UInt64),
    let out := high night vis level
    Runs false env mod 8 store
      ([night, vis, level].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem high_call : highCall compiled.module := by
  intro env store night vis level
  have h := compiled.high.pure env store (night, vis, level)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def mediumCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (night vis level : UInt64),
    let out := medium night vis level
    Runs false env mod 9 store
      ([night, vis, level].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem medium_call : mediumCall compiled.module := by
  intro env store night vis level
  have h := compiled.medium.pure env store (night, vis, level)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def taxiCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (kind night vis level : UInt64),
    let out := taxi kind night vis level
    Runs false env mod 10 store
      ([kind, night, vis, level].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem taxi_call : taxiCall compiled.module := by
  intro env store kind night vis level
  have h := compiled.taxi.pure env store (kind, night, vis, level)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def exceptionalCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (table night level directive requested necessary contrary : UInt64),
    let out := exceptional table night level directive requested necessary contrary
    Runs false env mod 11 store
      ([table, night, level, directive, requested, necessary,
      contrary].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem exceptional_call : exceptionalCall compiled.module := by
  intro env store table night level directive requested necessary contrary
  have h := compiled.exceptional.pure env store (table, night, level, directive, requested,
      necessary, contrary)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "three", 2), (0, "slope", 3), (0, "path", 4),
      (0, "als", 5), (0, "rail", 6), (0, "unstaffed", 7), (0, "high", 8), (0, "medium", 9),
      (0, "taxi", 10), (0, "exceptional", 11),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "three" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "slope" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "path" = some 4 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[4]? =
      some ⟨List.replicate 2 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "als" = some 5 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "rail" = some 6 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[6]? =
      some ⟨List.replicate 5 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "unstaffed" = some 7 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "high" = some 8 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "medium" = some 9 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[9]? =
      some ⟨List.replicate 3 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "taxi" = some 10 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[10]? =
      some ⟨List.replicate 4 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "exceptional" = some 11 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[11]? =
      some ⟨List.replicate 7 .i64, List.replicate 1 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    threeCall mod ∧ slopeCall mod ∧ pathCall mod ∧ alsCall mod ∧ railCall mod ∧
      unstaffedCall mod ∧ highCall mod ∧ mediumCall mod ∧ taxiCall mod ∧ exceptionalCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, three_call, slope_call, path_call, als_call, rail_call, unstaffed_call,
      high_call, medium_call, taxi_call, exceptional_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (night vis level : UInt64),
      Runs false env m 2 store
        ([night, vis, level].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 3)
      (Three (night = 1) vis.toNat level.toNat) r)) ∧
    (∀ (threeStep period level : UInt64),
      Runs false env m 3 store
        ([threeStep, period, level].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (threeStep ≤ 1 ∧ period ≤ 2 ∧ 1 ≤ level ∧ level ≤ 3)
      (Slope (threeStep = 1) period.toNat level.toNat) r)) ∧
    (∀ (night level : UInt64),
      Runs false env m 4 store
        ([night, level].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5)
      (Path (night = 1) level.toNat) r)) ∧
    (∀ (night vis hasRvr rvr level : UInt64),
      Runs false env m 5 store
        ([night, vis, hasRvr, rvr, level].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ hasRvr ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5)
      (Als (night = 1) vis.toNat (hasRvr = 1) rvr.toNat level.toNat) r)) ∧
    (∀ (night vis high fitted railOn : UInt64),
      Runs false env m 6 store
        ([night, vis, high, fitted, railOn].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ high ≤ 1 ∧ fitted ≤ 1 ∧ railOn ≤ 1)
      (Rail (night = 1) vis.toNat (high = 1) (fitted = 1) (railOn = 1)) r)) ∧
    (∀ (threeStep linkAvailable activated level : UInt64),
      Runs false env m 7 store
        ([threeStep, linkAvailable, activated, level].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (threeStep ≤ 1 ∧ linkAvailable ≤ 1 ∧ activated ≤ 1 ∧ 1 ≤ level ∧ level ≤ 3)
      (Unstaffed (threeStep = 1) (linkAvailable = 1) (activated = 1) level.toNat) r)) ∧
    (∀ (night vis level : UInt64),
      Runs false env m 8 store
        ([night, vis, level].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5)
      (High (night = 1) vis.toNat level.toNat) r)) ∧
    (∀ (night vis level : UInt64),
      Runs false env m 9 store
        ([night, vis, level].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 3)
      (Medium (night = 1) vis.toNat level.toNat) r)) ∧
    (∀ (kind night vis level : UInt64),
      Runs false env m 10 store
        ([kind, night, vis, level].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ kind ∧ kind ≤ 3 ∧ night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5)
      (Taxi kind.toNat (night = 1) vis.toNat level.toNat) r)) ∧
    (∀ (table night level directive requested necessary contrary : UInt64),
      Runs false env m 11 store
        ([table, night, level, directive, requested, necessary, contrary].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ r : UInt64, vs = [.i64 r] ∧
          (Assessment.Reply (1 ≤ table ∧ table ≤ 13 ∧ night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5 ∧ directive ≤ 1 ∧
              requested ≤ 1 ∧ necessary ≤ 1 ∧ contrary ≤ 1)
      (Exceptional table.toNat (night = 1) level.toNat (directive = 1) (requested = 1)
              (necessary = 1) (contrary = 1)) r))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro night vis level
    exact (three_call env store night vis level).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, three night vis level, hv,
        three_exact night vis level⟩
  · intro threeStep period level
    exact (slope_call env store threeStep period level).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, slope threeStep period level, hv,
        slope_exact threeStep period level⟩
  · intro night level
    exact (path_call env store night level).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, path night level, hv,
        path_exact night level⟩
  · intro night vis hasRvr rvr level
    exact (als_call env store night vis hasRvr rvr level).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, als night vis hasRvr rvr level, hv,
        als_exact night vis hasRvr rvr level⟩
  · intro night vis high fitted railOn
    exact (rail_call env store night vis high fitted railOn).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, rail night vis high fitted railOn, hv,
        rail_exact night vis high fitted railOn⟩
  · intro threeStep linkAvailable activated level
    exact (unstaffed_call env store threeStep linkAvailable activated level).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, unstaffed threeStep linkAvailable activated level, hv,
        unstaffed_exact threeStep linkAvailable activated level⟩
  · intro night vis level
    exact (high_call env store night vis level).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, high night vis level, hv,
        high_exact night vis level⟩
  · intro night vis level
    exact (medium_call env store night vis level).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, medium night vis level, hv,
        medium_exact night vis level⟩
  · intro kind night vis level
    exact (taxi_call env store kind night vis level).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, taxi kind night vis level, hv,
        taxi_exact kind night vis level⟩
  · intro table night level directive requested necessary contrary
    exact (exceptional_call env store table night level directive requested necessary contrary).mono
      fun _ _ ⟨hs, hv⟩ => ⟨hs, exceptional table night level directive requested necessary contrary, hv,
        exceptional_exact table night level directive requested necessary contrary⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Intensity
