import TestSupport.Numerical.ReuseFiles
import TestSupport.TranslationFile
import Verified.Wasi.ReflectValidity

open Verified.Memory Performance.Numerical

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file workspace Performance.Numerical.reuse.module aggressive "reuse.wasm"

def workspace.fixed : Wasm.Module := { workspace.module with funcs := functions_in% "reuse.wasm" }
theorem workspace.same : workspace.module = workspace.fixed :=
  Translation.identify workspace.file
    (Translation.parts workspace.fixed workspace.bytes workspace.sections workspace.bodies workspace.data
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

run_cmd Verified.Wasi.Reflect.emitValidity `workspace.typed ``workspace.fixed
theorem workspace.validity : Wasm.Encoding.Spec.Validity.Module workspace.module := by
  rw [workspace.same]
  exact workspace.typed.validity

theorem workspace.leaves : Resident.Leaves workspace.module := by
  rw [workspace.same]
  unfold Resident.Leaves
  decide +kernel

theorem workspace.sessions : Resident.Checked workspace.bytes :=
  Resident.checked workspace.file

#print axioms workspace.leaves
#print axioms workspace.sessions
