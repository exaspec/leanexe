module

public import Demos.ATC.FootprintVerified
public import Verified.Call
public import Demos.ATC.TimedFootprint

@[expose] public section

namespace Demos.ATC.Footprint

open Wasm LeanExe.Pipeline


def footprintCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (lo hi lineLo lineHi reachLo reachHi age speed : UInt64),
    let out := footprint lo hi lineLo lineHi reachLo reachHi age speed
    Runs false env mod 2 store
      ([lo, hi, lineLo, lineHi, reachLo, reachHi, age, speed].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out].map Value.i64).reverse

theorem footprint_call : footprintCall compiled.module := by
  intro env store lo hi lineLo lineHi reachLo reachHi age speed
  have h := compiled.footprint.pure env store (lo, hi, lineLo, lineHi, reachLo, reachHi, age, speed)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def sampleAgeCall (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (mLo mHi rLo rHi now lifetime : UInt64),
    let out := sampleAge mLo mHi rLo rHi now lifetime
    Runs false env mod 3 store
      ([mLo, mHi, rLo, rHi, now, lifetime].map Value.i64).reverse fun final vs =>
      final = store ∧ vs = ([out.1, out.2].map Value.i64).reverse

theorem sampleAge_call : sampleAgeCall compiled.module := by
  intro env store mLo mHi rLo rHi now lifetime
  have h := compiled.sampleAge.pure env store (mLo, mHi, rLo, rHi, now, lifetime)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "footprint", 2), (0, "sampleAge", 3),
    (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "footprint" = some 2 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[2]? =
      some ⟨List.replicate 8 .i64, List.replicate 1 .i64⟩ ∧
    mod.findExport "sampleAge" = some 3 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[3]? =
      some ⟨List.replicate 6 .i64, List.replicate 2 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    footprintCall mod ∧ sampleAgeCall mod

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start,
    compiled.initial, footprint_call, sampleAge_call⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

def Behavior (m : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ (b : Bounds),
      Runs false env m 2 store
        ([b.lo, b.hi, b.lineLo, b.lineHi, b.reachLo, b.reachHi, b.age, b.speed].map Value.i64).reverse
        fun final vs => final = store ∧ ∃ v, vs = [.i64 v] ∧ Result b (Possible b) v) ∧
    (∀ (c : Clock),
      Runs false env m 3 store
        ([c.mLo, c.mHi, c.rLo, c.rHi, c.now, c.lifetime].map Value.i64).reverse
        fun after ws => after = store ∧ ∃ v : UInt64 × UInt64,
          ws = [.i64 v.2, .i64 v.1] ∧ Grades c v ∧
          (∀ (b : Bounds), v = (1, b.age) →
            Runs false env m 2 after
              ([b.lo, b.hi, b.lineLo, b.lineHi, b.reachLo, b.reachHi, b.age, b.speed].map
                Value.i64).reverse fun final vs =>
                final = store ∧ ∃ u, vs = [.i64 u] ∧ Result b (AtTime b c) u))

theorem behavior : Behavior compiled.module := by
  intro env store
  constructor
  · intro b
    exact (footprint_call env store b.lo b.hi b.lineLo b.lineHi b.reachLo b.reachHi
      b.age b.speed).mono fun _ _ ⟨hs,hv⟩ => ⟨hs, assess b, hv, assess_iff b⟩
  · intro c
    refine (sampleAge_call env store c.mLo c.mHi c.rLo c.rHi c.now
      c.lifetime).mono fun after _ ⟨hs,hv⟩ => ⟨hs, clock c, hv, clock_exact c, ?_⟩
    intro b ready
    exact (footprint_call env after b.lo b.hi b.lineLo b.lineHi b.reachLo b.reachHi
      b.age b.speed).mono fun _ _ ⟨hf,hu⟩ => ⟨hf.trans hs, assess b, hu, timed_iff_beyond b c ready⟩

#print axioms interface
#print axioms behavior

end Demos.ATC.Footprint
