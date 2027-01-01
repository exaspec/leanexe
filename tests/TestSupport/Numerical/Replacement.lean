module

public import TestSupport.Numerical.Correct
public import TestSupport.Numerical.Compiled
public import TestSupport.Numerical.Entry
public import Demos.Gpt32.Verified

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization

namespace Performance.Numerical

abbrev source := Demos.Gpt32.Verified.compiled.module

/-- Replace just the two Wasm functions in the original module. -/
def changed : Module :=
  { source with funcs := (source.funcs.set 4 compiled.module.funcs[4]!).set 5 compiled.module.funcs[5]! }

set_option maxRecDepth 8192 in
theorem changed_eq : changed = compiled.module := by
  unfold changed source
  rw [Demos.Gpt32.Verified.compiled.module_eq_stated, compiled.module_eq_stated]
  rfl

def optimized := Recipe.aggressive.output changed

abbrev NormArgs := Array Float32 × Array Float32 × Array Float32 × UInt64 × Float32
def evalNorm (x : NormArgs) := Demos.Gpt32.layerNorm32 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def costNorm (x : NormArgs) := 8 * x.2.2.2.1.toNat + 56

abbrev LinearArgs := Array Float32 × Array Float32 × Array Float32 × UInt64 × UInt64
def evalLinear (x : LinearArgs) := Demos.Gpt32.linear32 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def costLinear (x : LinearArgs) := 8 * x.2.2.2.2.toNat + 56

structure Entries (m : Module) : Prop where
  norm : Entry m 4 evalNorm costNorm
  linear : Entry m 5 evalLinear costLinear

variable {dst : Module} {bytes : ByteArray}

theorem baseline (file : Artifact source dst bytes) : Entries dst := by
  constructor
  · refine Entry.transfer (cost := Demos.Gpt32.Verified.compiled.layerNorm32.bound)
      (f := fun x => Demos.Gpt32.layerNorm32 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      file.equivalent
      ⟨Demos.Gpt32.Verified.compiled.layerNorm32.implements, Demos.Gpt32.Verified.compiled.layerNorm32.trapFree⟩ rfl ?_
    funext ⟨x, y, b, d, t⟩
    rw [Demos.Gpt32.Verified.compiled.layerNorm32.bound_eq, blockCost_eq]
    rfl
  · refine Entry.transfer (cost := Demos.Gpt32.Verified.compiled.linear32.bound)
      (f := fun x => Demos.Gpt32.linear32 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      file.equivalent
      ⟨Demos.Gpt32.Verified.compiled.linear32.implements, Demos.Gpt32.Verified.compiled.linear32.trapFree⟩ rfl ?_
    funext ⟨x, y, b, d, t⟩
    rw [Demos.Gpt32.Verified.compiled.linear32.bound_eq, blockCost_eq]
    rfl

private theorem norm_transfer (file : Artifact compiled.module dst bytes) :
    Entry dst 4 evalNorm costNorm := by
  have entry : Entry compiled.module 4
      (fun x : NormArgs => layerNorm32 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      compiled.layerNorm32.bound :=
    ⟨compiled.layerNorm32.implements, compiled.layerNorm32.trapFree⟩
  refine entry.transfer file.equivalent ?_ ?_
  · rw [norm_eq]; rfl
  funext ⟨x, y, b, d, t⟩
  rw [compiled.layerNorm32.bound_eq, blockCost_eq]
  rfl

private theorem linear_transfer (file : Artifact compiled.module dst bytes) :
    Entry dst 5 evalLinear costLinear := by
  have entry : Entry compiled.module 5
      (fun x : LinearArgs => linear32 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      compiled.linear32.bound :=
    ⟨compiled.linear32.implements, compiled.linear32.trapFree⟩
  refine entry.transfer file.equivalent ?_ ?_
  · rw [linear_eq]; rfl
  funext ⟨x, y, b, d, t⟩
  rw [compiled.linear32.bound_eq, blockCost_eq]
  rfl

theorem candidate (file : Artifact compiled.module dst bytes) : Entries dst :=
  ⟨norm_transfer file, linear_transfer file⟩

private theorem caps {m n : Module} (eq : Equivalent m n) (st : Store Unit) :
    st.memoryCap m 0 = st.memoryCap n 0 := by
  rw [← eq.metadata]
  rfl

structure Checked (old fresh : ByteArray) : Prop where
  original : Artifact source (Recipe.aggressive.output source) old
  edited : Artifact changed optimized fresh
  before : Entries (Recipe.aggressive.output source)
  after : Entries optimized
  caps : ∀ st : Store Unit, st.memoryCap (Recipe.aggressive.output source) 0 = st.memoryCap optimized 0

theorem checked {old fresh : ByteArray}
    (a : Artifact source (Recipe.aggressive.output source) old)
    (b : Artifact compiled.module (Recipe.aggressive.output compiled.module) fresh) :
    Checked old fresh := by
  refine ⟨a, ?_, baseline a, ?_, ?_⟩
  · unfold optimized
    rw [changed_eq]
    exact b
  · unfold optimized
    rw [changed_eq]
    exact candidate b
  · intro st
    unfold optimized
    rw [changed_eq, ← caps a.equivalent, ← caps b.equivalent, ← changed_eq]
    rfl

#print axioms changed_eq
#print axioms checked

end Performance.Numerical
