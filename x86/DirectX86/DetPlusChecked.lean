import DirectX86.ControlCompiler
import DirectX86.DetPlusObject

/-! The generic compiler rule handles the unmodified two-function file.
This proof does not import the example-specific native body proof. -/

set_option Elab.async false

namespace LeanExe.X86.DetPlus
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

private def compiled : Image := ⟨obj.text, #[0,305]⟩

theorem certified_wrapper : Object.compileChecked wasm = .ok obj.contents := by
  refine (Object.checked_eq decoded image).mpr ⟨exact_object, ?_⟩
  decide +kernel

theorem installed_wrapper :
    ∃ pos, locate obj exe .code = some pos ∧ OutOfLine source compiled exe pos 1 wrapper := by
  obtain ⟨_, entries, pos, tab, loc, calls⟩ :=
    files.checked_executions (by decide +kernel) certified_wrapper
  have table : obj.entries = some #[0,305] := by decide +kernel
  rw [table] at tab
  cases tab
  have usesCall : compiled.nested source 1 wrapper = true := by decide +kernel
  have call : compiled.contract source exe pos 1 wrapper := calls 1 wrapper rfl
  have single : needsSeries source wrapper ≠ true := by decide +kernel
  have simple : Control.usesRoute source wrapper = false := by decide +kernel
  have directGraph : Control.recursive source wrapper = false := by decide +kernel
  rw [Image.contract, show Typed.useScalar source wrapper = false by decide, Bool.false_and,
    ite_eq_right Bool.false_ne_true, directGraph, Bool.false_and, ite_eq_right Bool.false_ne_true,
    simple, Bool.false_and, ite_eq_right Bool.false_ne_true,
    ite_eq_left usesCall, ite_eq_right single] at call
  exact ⟨pos, loc, call⟩

theorem computed_value (ws : Words) {y : UInt64} (h : WordResult source 1 4 ws y) :
    y = 1 + (ws 0 * ws 3 - ws 1 * ws 2) := by
  refine h.unique ⟨1, ?_⟩
  intro α fuel st env
  exact DetPlus.run (ws 0) (ws 1) (ws 2) (ws 3) fuel st env

#print axioms certified_wrapper
#print axioms installed_wrapper
#print axioms computed_value

end LeanExe.X86.DetPlus
