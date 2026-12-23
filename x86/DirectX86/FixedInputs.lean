module

public import DirectX86.FixedRelocation
public import Verified.Wasi.SysCode

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

open Verified.Wasi LeanExe.Wasi

@[x86_code] theorem flags (mask place : Nat) (p : Program) :
    Code (flagsRejectCode mask place p) ↔ Code p := by
  simp only [flagsRejectCode, x86_code]

@[x86_code] theorem reject (params : List Param) (words inputs : List Nat) :
    Code (sysRejectInputsCode params words inputs) := by
  fun_induction sysRejectInputsCode params words inputs <;>
    simp only [x86_code, *]

@[x86_code] theorem lower (params : List Param) (words inputs : List Nat) (root slot : Nat) :
    Code (sysLowerInputsCode params words inputs root slot) := by
  fun_induction sysLowerInputsCode params words inputs root slot <;>
    simp only [x86_code, *]

@[x86_code] theorem lowerWords (params : List Param) (words : List Nat) (root slot : Nat) :
    Code (sysLowerCode params words root slot) := by
  rw [← sysLowerInputsCode_nil]
  exact lower ..

@[x86_code] theorem results (params : List Param) (slot target : Nat) :
    Code (sysLoadCode params slot target) := by
  fun_induction sysLoadCode params slot target <;> simp only [x86_code, *]

@[x86_code] theorem fieldLoad (ptr offset width : Nat) :
    Code (fieldLoadCode ptr offset width) := by
  unfold fieldLoadCode
  split <;> exact ⟨1,rfl⟩

@[x86_code] theorem recordLoad (ptr : Nat) (fs : List (Nat × Nat)) (target : Nat) :
    Code (Verified.Wasi.recordLoadCode ptr fs target) := by
  induction fs generalizing target <;> simp only [Verified.Wasi.recordLoadCode, x86_code, *]

@[x86_code] theorem zeroLocals (first count : Nat) :
    Code (zeroLocalsCode first count) := by
  induction count generalizing first <;> simp only [zeroLocalsCode, x86_code, *]

@[x86_code] theorem zeroWords (ptr offset count : Nat) :
    Code (zeroWordsCode ptr offset count) := by
  induction count generalizing offset <;> simp only [zeroWordsCode, x86_code, *]

@[x86_code] theorem rejectFields (fields : List Field) (locs : List Nat) :
    Code (fieldsRejectCode fields locs) := by
  induction fields generalizing locs <;> cases locs <;> simp only [fieldsRejectCode, x86_code, *]

@[x86_code] theorem fieldStore (ptr offset width : Nat) (p : Program) :
    Code (fieldStoreCode ptr offset width p) ↔ Code p := by
  unfold fieldStoreCode
  split <;> simp only [x86_code, and_self]

@[x86_code] theorem fieldStores (ptr : Nat) (fs : List Field) (locs : List Nat) :
    Code (fieldStoresCode ptr fs locs) := by
  induction fs generalizing locs with
  | nil => exact nil
  | cons f fs ih =>
    rw [fieldStoresCode]
    cases f.source <;> simp only [x86_code, ih]

#print axioms lower
#print axioms fieldStores

end LeanExe.X86.Execution.Sim.Fixed
