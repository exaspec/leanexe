import TestSupport.Numerical.Inputs
import TestSupport.Numerical.Guard
import TestSupport.TranslationFile
import Verified.Wasi.ReflectValidity

open Verified.Memory Performance.Numerical

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file o3 Demos.Gpt32.Verified.compiled.module aggressive "reference.wasm"
optimized_file shared Performance.Numerical.compiled.module aggressive "shared.wasm"

def o3.fixed : Wasm.Module := { o3.module with funcs := functions_in% "reference.wasm" }
theorem o3.same : o3.module = o3.fixed :=
  Translation.identify o3.file
    (Translation.parts o3.fixed o3.bytes o3.sections o3.bodies o3.data
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

run_cmd Verified.Wasi.Reflect.emitValidity `o3.typed ``o3.fixed
theorem o3.validity : Wasm.Encoding.Spec.Validity.Module o3.module := by
  rw [o3.same]
  exact o3.typed.validity

theorem o3.batches : Batches o3.bytes := originalBatches o3.file

#print axioms o3.batches

theorem o3.retained : Retained o3.bytes := originalRetained o3.file

#print axioms o3.retained

def shared.fixed : Wasm.Module := { shared.module with funcs := functions_in% "shared.wasm" }
theorem shared.same : shared.module = shared.fixed :=
  Translation.identify shared.file
    (Translation.parts shared.fixed shared.bytes shared.sections shared.bodies shared.data
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

run_cmd Verified.Wasi.Reflect.emitValidity `shared.typed ``shared.fixed
theorem shared.validity : Wasm.Encoding.Spec.Validity.Module shared.module := by
  rw [shared.same]
  exact shared.typed.validity

theorem shared.batches : Batches shared.bytes := sharedBatches shared.file

#print axioms shared.batches

theorem shared.retained : Retained shared.bytes := sharedRetained shared.file

#print axioms shared.retained

theorem changedFunctions :
    {o3.module with funcs :=
      (o3.module.funcs.set 4 shared.module.funcs[4]!).set 5 shared.module.funcs[5]!} = shared.module := by
  rw [o3.same, shared.same]
  rfl

#print axioms changedFunctions

theorem checkedFiles : Checked o3.bytes shared.bytes := checked o3.file shared.file

open Wasm Wasm.Encoding

theorem onlyEdits :
    o3.bytes.data.toList = assemble o3.sections o3.bodies o3.data ∧
    shared.bytes.data.toList = assemble o3.sections
      ((o3.bodies.set 4 shared.bodies[4]!).set 5 shared.bodies[5]!) o3.data ∧
    o3.bodies[4]? ≠ shared.bodies[4]? ∧ o3.bodies[5]? ≠ shared.bodies[5]? := by
  decide +kernel

#print axioms o3.validity
#print axioms shared.validity
#print axioms checkedFiles
#print axioms onlyEdits

theorem o3.oversize : Oversize o3.module := by
  rw [o3.same]
  intro env s x y b k n f fuel enough large
  constructor
  · refine prefixTrap (n := 6) enough n large (o3.fixed.funcs[4]!) rfl rfl rfl ?_
    have code : (o3.fixed.funcs[4]!).body.take 6 =
        [.localGet 4, .localSet 42, .localGet 3, .localTee 5, .constI64 536870912, .geUI64] := rfl
    rw [code]
    simp only [exec, execOne.eq_def]
    exact ⟨rfl, rfl⟩
  · refine prefixTrap (n := 4) enough n large (o3.fixed.funcs[5]!) rfl rfl rfl ?_
    have code : (o3.fixed.funcs[5]!).body.take 4 =
        [.localGet 4, .localTee 5, .constI64 536870912, .geUI64] := rfl
    rw [code]
    simp only [exec, execOne.eq_def]
    exact ⟨rfl, rfl⟩

#print axioms o3.oversize

theorem shared.oversize : Oversize shared.module := by
  rw [shared.same]
  intro env s x y b k n f fuel enough large
  constructor
  · refine prefixTrap (n := 6) enough n large (shared.fixed.funcs[4]!) rfl rfl rfl ?_
    have code : (shared.fixed.funcs[4]!).body.take 6 =
        [.localGet 4, .localSet 46, .localGet 3, .localTee 6, .constI64 536870912, .geUI64] := rfl
    rw [code]
    simp only [exec, execOne.eq_def]
    exact ⟨rfl, rfl⟩
  · refine prefixTrap (n := 16) enough n large (shared.fixed.funcs[5]!) rfl rfl rfl ?_
    have code : (shared.fixed.funcs[5]!).body.take 16 =
        [.constI64 2, .localSet 6, .localGet 4, .localSet 5,
         .block 0 1 [.localGet 5, .localGet 6, .divUI64] [] [.i64],
         .constI64 2, .localSet 6, .localGet 4, .localSet 5,
         .block 0 1 [.localGet 5, .localGet 6, .remUI64] [] [.i64],
         .addI64, .localSet 5, .localGet 4, .localTee 6, .constI64 536870912, .geUI64] := rfl
    rw [code]
    simp only [exec, execOne.eq_def]
    exact ⟨rfl, rfl⟩

#print axioms shared.oversize
