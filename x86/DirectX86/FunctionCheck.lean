module

public import DirectX86.Artifact

@[expose] public section

namespace LeanExe.X86.Native
open Wasm

def extraWords (m : Module) (idx : Nat) (fn : Function) : Nat :=
  match selected m idx fn.numParams with
  | none => 0
  | some t => peak t

/-- Project the two validation results for a single source function. -/
theorem compile_function {m : Module} {depth i : Nat} {fn : Function} {image : Image}
    (h : compile m depth = .ok image) (atFn : m.funcs[i]? = some fn) :
    let idx := m.imports.length + i
    image.frameOK idx fn (extraWords m idx fn) = true ∧
      ∀ t, selected m idx fn.numParams = some t → image.bodyOK idx fn t = true := by
  have ok := (compile_checks h).2 (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr atFn)
  cases sel : selected m (m.imports.length + i) fn.numParams <;>
    simp [Image.functionOK, extraWords, sel] at ok ⊢ <;> exact ok

end LeanExe.X86.Native
