module

public import DirectX86.SourceEval

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

theorem Eval.prepend (first : Path a b i) (rest : Eval e f p base output n k b c)
    (len : d ≤ i+k := by omega) : Eval e f p base output n d a c := by
  cases rest with
  | fall ok loc out path => exact .fall ok loc out (first.trans path)
  | branch ok loc label out path =>
    obtain ⟨_,_,_,hit,last⟩ := path
    exact .branch ok loc label out ⟨_,_,_,hit,first.trans last⟩
  | leave ok out path => exact .leave ok out (first.trans path)
  | trap reason path => exact .trap reason (first.trans path)
  | short prog => exact .short (prog.prepend first)

theorem Eval.restart {x : Config α} {kind : StepKind}
    (first : Path a b 2) (entry : Step x kind b) (rest : Eval e f p base output n 1 x c)
    (same : x.store.runtime = b.store.runtime := by rfl)
    (flat : change kind = .same := by rfl) :
    Eval e f p base output (n+1) 1 a c := by
  cases rest with
  | fall ok loc out path => exact .fall ok loc out (first.trans (path.next entry same flat))
  | branch ok loc label out path =>
    obtain ⟨_,_,_,hit,last⟩ := path
    exact .branch ok loc label out ⟨_,_,_,hit,first.trans (last.next entry same flat)⟩
  | leave ok out path => exact .leave ok out (first.trans (path.next entry same flat))
  | trap reason path => exact .trap reason (first.trans (path.next entry same flat))
  | short prog =>
    apply Eval.short
    cases n with
    | zero => exact ⟨_,first.forget.lower (by decide)⟩
    | succ n => exact (prog.next entry).prepend first

theorem ChecksCode.nil : ChecksCode e n f [] input input := by
  intro st l base ok loc args
  rw [exec]
  exact .fall ok loc args .refl

theorem ChecksCode.cons (one : Checks e n f op input ts) (more : ChecksCode e n f p ts output) :
    ChecksCode e n f (op::p) input output := by
  intro st l base ok loc args
  have h := one (p := p) ok loc args
  rw [exec]
  generalize execOne n e.m st l op e.h.env = c at h ⊢
  cases h with
  | fall good locals out path => exact Eval.prepend path (more good locals out)
  | branch good locals label out path => exact .branch good locals label out path
  | leave good out path => exact .leave good out path
  | trap reason path => exact .trap reason path
  | short prog => exact .short prog

def ValidOps (e : Env α) (n : Nat) :=
  ∀ {f : Frame} {op input output},
    Encoding.Spec.Validity.Instruction (f.context e.m) op input output →
    Native.scalarInstruction op = true → Checks e n f op input output

theorem ValidOps.code (h : ValidOps e n)
    (ok : Encoding.Spec.Validity.Program (f.context e.m) p input output)
    (allowed : Native.scalarProgram p = true) :
    ChecksCode e n f p input output := by
  induction p generalizing input with
  | nil => cases ok; exact ChecksCode.nil
  | cons hd tl ih =>
    simp only [Native.scalarProgram, Bool.and_eq_true] at allowed
    cases ok with
    | cons head tail => exact ChecksCode.cons (h head allowed.1) (ih tail allowed.2)

#print axioms Eval.restart
#print axioms ValidOps.code

end LeanExe.X86.Execution.Fuel
