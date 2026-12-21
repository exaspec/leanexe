module

public import DirectX86.SourceBranches

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {loop : Bool} {body yes no : Program}

def inner (loop : Bool) (ts : List ValueType) := if loop then [] else ts

def Frame.enter (f : Frame) (loop : Bool) (ts : List ValueType)
    (body p : Program) (base : List Value) : Frame :=
  { f with
    labels := inner loop ts :: f.labels
    control := ⟨if loop then .loop else .block,0,ts.length,body,p,base⟩ :: f.control
    depth := congrArg Nat.succ f.depth
    ordinary := by
      intro c mem
      rcases mem with _ | ⟨_,tail⟩
      · cases loop <;> rfl
      · exact f.ordinary _ tail }

def resume (l : Locals) (ts : List ValueType) (base : List Value) :=
  { l with values := l.values.take ts.length ++ base }

theorem resumed (out : typed (l.values.take ts.length) ts.reverse) :
    Stack ts base (resume l ts base).values := ⟨_,rfl,out⟩

theorem Frame.exit :
    Path (e.active (f.enter loop ts body p base) st l [])
      (e.active f st (resume l ts base) p) 1 := by
  exact .single (.exitControl (by cases loop <;> rfl))

theorem Frame.outer (path : (f.enter loop ts body p base).jump e t r (i+1) b)
    (first : Path a b 1) : f.jump e t r i a := by
  obtain ⟨_,_,_,target,rest⟩ := path
  exact ⟨_,_,_,target,first.trans rest⟩

def blockResult (ts : List ValueType) (base : List Value) : Continuation α → Continuation α
  | .Fallthrough st l | .Break 0 st l => .Fallthrough st (resume l ts base)
  | .Break (i+1) st l => .Break i st l
  | other => other

theorem Eval.block (first : Path a b 1)
    (inside : Eval e (f.enter false ts body p base) [] base ts n 0 b c) :
    Eval e f p base ts (n+1) 1 a (blockResult ts base c) := by
  cases inside with
  | fall ok loc out path =>
    exact .fall ok loc (resumed out.take) (first.trans (path.trans (Frame.exit)
      (d := 1)))
  | @branch i t r us ok loc label out path =>
    cases i with
    | zero =>
      cases label
      obtain ⟨_,_,_,target,rest⟩ := path
      cases target
      exact .fall ok loc (resumed out) (first.trans rest)
    | succ i => exact .branch ok loc label out (Frame.outer path first)
  | leave ok out path => exact .leave ok out (first.trans path)
  | trap reason path => exact .trap reason (first.trans path)
  | short prog => exact .short (prog.prepend first)

theorem Checks.block
    (test : ∀ p base, ChecksCode e n (f.enter false ts body p base) body [] ts) :
    Checks e (n+1) f (.block 0 ts.length body [] ts) [] ts := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  have h : vs = base := args.nil
  subst vs
  have checked := test p base ok (l := ⟨ps,ls,base⟩) loc (Stack.empty (base := base))
  rw [execOne.eq_def]
  exact Eval.block (.single .block) checked

#print axioms Eval.block
#print axioms Checks.block

end LeanExe.X86.Execution.Fuel
