import TestSupport.Numerical.Limits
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

open Performance.Depth Performance Wasm

theorem workspace.normBound (d : UInt64) :
    Covers (d.toNat + 5) [(3,d)] [(3,d)] (workspace.fixed.funcs[2]!).body := by
  refine prefixAt 2 1 (by omega) rfl ?_
  refine copiedLoop 3 9 10 2 d (by simp) rfl rfl le_rfl rfl rfl rfl (fun _ => rfl) ?_
  refine prefixAt 4 1 (by omega) rfl ?_
  refine copiedLoop 3 10 11 2 d (by simp) rfl rfl le_rfl rfl rfl rfl (fun _ => rfl) ?_
  refine prefixAt 13 1 (by omega) rfl ?_
  refine copiedLoop 3 8 9 2 d (by simp) rfl rfl le_rfl rfl rfl rfl (fun _ => rfl) ?_
  exact tailAt 1 (by omega) rfl

theorem workspace.linearBound (k h : UInt64) :
    Covers (h.toNat + k.toNat + 8) [(3,k),(6,h)] [(3,k),(6,h)] ((workspace.fixed.funcs[3]!).body.drop 12) := by
  refine prefixAt 2 1 (by omega) rfl ?_
  refine loopAt 7 6 h (k.toNat + 5) (by simp) rfl (by omega) rfl ?_ (tailAt 1 (by omega) rfl)
  intro i
  refine prefixAt 12 2 (by omega) rfl ?_
  refine copiedLoop 3 13 14 4 k (by simp) rfl rfl le_rfl rfl rfl rfl (fun _ => rfl) ?_
  exact tailAt 2 (by omega) rfl

#print axioms workspace.normBound
#print axioms workspace.linearBound

theorem workspace.depth : WorkspaceLimits workspace.module := by
  rw [workspace.same]
  intro env s x y b z k n f
  constructor
  · refine sufficient (finished (a := [(3,k)]) (workspace.fixed.funcs[2]!) rfl rfl ?_)
    exact workspace.normBound k _ le_rfl _ _ _ _ (Holds.cons.mpr ⟨rfl, by simp [Holds]⟩)
  · rw [← half_nat n]
    refine sufficient (finished (a := [(3,k),(6,half n)]) (workspace.fixed.funcs[3]!) rfl rfl ?_)
    refine startAt 12 (by omega) ?_ (workspace.linearBound k (half n))
    have code : (workspace.fixed.funcs[3]!).body.take 12 =
        [.constI64 2, .localSet 7, .localGet 4, .localSet 6,
         .block 0 1 [.localGet 6, .localGet 7, .divUI64] [] [.i64],
         .constI64 2, .localSet 7, .localGet 4, .localSet 6,
         .block 0 1 [.localGet 6, .localGet 7, .remUI64] [] [.i64],
         .addI64, .localSet 6] := rfl
    rw [code]
    simp only [exec, execOne.eq_def]
    exact Holds.cons.mpr ⟨rfl, Holds.cons.mpr ⟨rfl, by simp [Holds]⟩⟩

#print axioms workspace.depth
