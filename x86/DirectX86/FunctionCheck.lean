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
    simp [Image.functionOK, extraWords, sel] at ok ⊢
  · exact ok.1
  · exact ok.1

theorem compile_register {m : Module} {depth i : Nat} {fn : Function} {image : Image}
    {t : Runtime.Tree fn.numParams}
    (h : compile m depth = .ok image) (atFn : m.funcs[i]? = some fn)
    (sel : selected m (m.imports.length + i) fn.numParams = some t) :
    image.registerOK (m.imports.length + i) t = true := by
  have ok := (compile_checks h).2 (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr atFn)
  simp only [Image.functionOK, sel, Bool.and_eq_true] at ok
  exact ok.2

theorem compile_expression {m : Module} {depth i : Nat} {fn : Function} {image : Image}
    (h : compile m depth = .ok image) (atFn : m.funcs[i]? = some fn)
    (stack : selected m (m.imports.length + i) fn.numParams = none) :
    image.expressionOK (m.imports.length + i) fn = true := by
  have ok := (compile_checks h).2 (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr atFn)
  simp only [Image.functionOK, stack, Bool.and_eq_true] at ok
  exact ok.2

end LeanExe.X86.Native
