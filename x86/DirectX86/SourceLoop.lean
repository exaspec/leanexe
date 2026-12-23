module

public import DirectX86.SourceBlock

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {body yes no : Program}

theorem Checks.iff
    (thn : ∀ p base, ChecksCode e n (f.enter false ts yes p base) yes [] ts)
    (els : ∀ p base, ChecksCode e n (f.enter false ts no p base) no [] ts) :
    Checks e (n+1) f (.iff 0 ts.length yes no [] ts) [.i32] ts := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨v,eq,ty⟩ := args.one
  change vs = _ at eq
  subst vs
  obtain ⟨x,rfl⟩ := type_i32 ty
  let selected := if x ≠ 0 then yes else no
  have test : ChecksCode e n (f.enter false ts selected p base) selected [] ts := by
    unfold selected
    split
    · exact thn _ _
    · exact els _ _
  have checked := test ok (l := ⟨ps,ls,base⟩) loc (Stack.empty (base := base))
  rw [execOne.eq_def]
  exact Eval.block (.single (.iff rfl)) checked

def loopOp (ts : List ValueType) (body : Program) : Wasm.Instruction :=
  .loop 0 ts.length body [] ts

def loopResult (e : Env α) (n : Nat) (body : Program) (ts : List ValueType)
    (base : List Value) : Continuation α → Continuation α
  | .Fallthrough st l => .Fallthrough st (resume l ts base)
  | .Break 0 st l =>
    execOne n e.m st { l with values := base } (loopOp ts body) e.h.env
  | .Break (i+1) st l => .Break i st l
  | other => other

theorem Eval.loop (first : Path a b 1)
    (inside : Eval e (f.enter true ts body p base) [] base ts n 0 b c)
    (again : Checks e n f (loopOp ts body) [] ts) :
    Eval e f p base ts (n+1) 1 a (loopResult e n body ts base c) := by
  cases inside with
  | fall ok loc out path =>
    exact .fall ok loc (resumed out.take) (first.trans (path.trans Frame.exit (d := 1)))
  | @branch i t r us ok loc label out path =>
    cases i with
    | zero =>
      obtain ⟨_,_,_,target,rest⟩ := path
      cases target
      have next := again (l := {r with values := base}) (p := p) ok loc
        (Stack.empty (base := base))
      exact Eval.restart (first.trans rest) .loop next
    | succ i => exact .branch ok loc label out (Frame.outer path first)
  | leave ok out path => exact .leave ok out (first.trans path)
  | trap reason path => exact .trap reason (first.trans path)
  | short prog => exact .short (prog.prepend first)

theorem Checks.loop
    (test : ∀ p base, ChecksCode e n (f.enter true ts body p base) body [] ts)
    (again : Checks e n f (loopOp ts body) [] ts) :
    Checks e (n+1) f (.loop 0 ts.length body [] ts) [] ts := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  have h : vs = base := args.nil
  subst vs
  have checked := test p base ok (l := ⟨ps,ls,base⟩) loc (Stack.empty (base := base))
  rw [execOne.eq_def]
  exact Eval.loop (.single .loop) checked again

#print axioms Checks.iff
#print axioms Checks.loop

end LeanExe.X86.Execution.Fuel
