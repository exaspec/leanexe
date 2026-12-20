module

public import DirectX86.TypedCompare
public import DirectX86.TypedSign
public import DirectX86.ControlFlatLinear

/-! The typed scalar instructions respect the Wasm indexing of locals
when the two source lists share a single native slot array. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Native.Control

theorem literal_one {v : Value} {t : ValueType} {x : UInt64} (h : Encodes t x v) :
    Flat.One (literal v) := by
  cases h <;> intro α fuel m st s host <;> cases fuel <;>
    rw [execOne.eq_def, execOne.eq_def] <;> rfl

theorem narrow_one (k : Narrow) : Flat.One k.op := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ =>
    cases k <;> simp only [Narrow.op, execOne.eq_def, Flat.values] <;> split <;> rfl

theorem compare_one (k : Compare32) : Flat.One k.op := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ =>
    cases k <;> simp only [Compare32.op, execOne.eq_def, Flat.values] <;> split <;> rfl

theorem zero_one : Flat.One .eqz := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ => simp only [execOne.eq_def, Flat.values]; split <;> rfl

theorem sign_one : Flat.One .extend8S := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ => simp only [execOne.eq_def, Flat.values]; split <;> rfl

theorem wrap_one : Flat.One .wrapI64 := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ => simp only [execOne.eq_def, Flat.values]; split <;> rfl

#print axioms literal_one
#print axioms narrow_one
#print axioms compare_one
#print axioms zero_one
#print axioms sign_one
#print axioms wrap_one

end LeanExe.X86.Native.Typed
