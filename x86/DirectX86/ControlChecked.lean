module

public import DirectX86.ControlParse
public import DirectX86.ControlExecution

/-! A single executable check for every definition. Use a total proof
when available. Otherwise recover a decomposition of the source and
check it against the actual installed frame and branch destinations. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native
open LeanExe.X86.Link

def Image.dynamic (im : Image) (idx : Nat) (fn : Function) : Bool :=
  let k := fn.params.length
  match Control.parse 64 fn.body with
  | none => false
  | some split =>
    decide (fn.params = List.replicate k .i64) && fn.locals.isEmpty &&
      decide (fn.results = [.i64]) &&
      Dynamic.validate im.code im.entries idx k split.main split.rest

def Image.checkExecution (im : Image) (m : Module) : Bool :=
  m.imports.isEmpty && m.funcs.zipIdx.all fun (fn, i) =>
    im.verifyCall m i fn || im.dynamic (m.imports.length+i) fn

theorem Image.checkExecution_iff {m : Module} {im : Image} :
    im.checkExecution m = true ↔ m.imports = [] ∧
      ∀ i fn, m.funcs[i]? = some fn →
        im.verifyCall m i fn = true ∨ im.dynamic (m.imports.length+i) fn = true := by
  rw [checkExecution, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true]
  refine and_congr_right fun _ => ⟨fun all i fn h => ?_, ?_⟩
  · exact Bool.or_eq_true_iff.mp (all (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr h))
  · rintro each ⟨fn, i⟩ mem
    exact Bool.or_eq_true_iff.mpr (each i fn (List.mk_mem_zipIdx_iff_getElem?.mp mem))

theorem Image.executions {m : Module} {im : Image} {e : Disk} {code : Nat}
    (image : compile m = .ok im) (ok : im.checkExecution m = true)
    (same : im.code.data.toList = e.bytes code im.code.size) :
    ∀ i fn, m.funcs[i]? = some fn → Execution m im.code im.entries e code i fn := by
  intro i fn lookup
  by_cases total : im.verifyCall m i fn = true
  · exact (Image.call image same lookup total).execution
  have stack : selected m (m.imports.length+i) fn.numParams = none := by
    cases sel : selected m (m.imports.length+i) fn.numParams with
    | none => rfl
    | some t => simp [verifyCall, hasCallProof, sel] at total
  have valid := ((checkExecution_iff.mp ok).2 i fn lookup).resolve_left total
  unfold dynamic at valid
  dsimp only at valid
  split at valid <;> try contradiction
  rename_i split parsed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at valid
  obtain ⟨⟨⟨params, locals⟩, results⟩, checks⟩ := valid
  exact (Dynamic.valid image same lookup params locals results split.eq checks).execution stack

#print axioms Image.checkExecution_iff
#print axioms Image.executions

end LeanExe.X86.Native
