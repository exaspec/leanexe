module

public import DirectX86.SourceSequence

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {fn : Function} {calls : List CallFrame}

def Here (calls : List CallFrame) := ∀ c ∈ calls, c.returningInstance = ⟨0⟩

def entry (fn : Function) (calls : List CallFrame) (same : Here calls) : Frame :=
  ⟨fn.params ++ fn.locals,fn.results,[fn.results],[],calls,rfl,by simp,same⟩

inductive Invocation (e : Env α) (f : Frame) (base : List Value)
    (n : Nat) (a : Config α) : Result α → Prop
  | success {t : Store α} {vs : List Value} (ok : e.good t) (out : typed vs f.results.reverse)
      (path : Path a (e.endCall f t vs) 0 (.exit f.calls)) :
      Invocation e f base n a (.Success (vs ++ base) t)
  | trap {t : Store α} (reason : TrapReason) (path : Path a ⟨.trapped reason,e.store t⟩ 0 .any) :
      Invocation e f base n a (.Trap t reason.message)
  | short (prog : Advances a n) : Invocation e f base n a .OutOfFuel

theorem Frame.finish (empty : f.control = []) :
    Path (e.active f st l []) (e.endCall f st (l.values.take f.results.length)) 1 (.exit f.calls) := by
  unfold Env.active Env.endCall
  rw [empty]
  cases eq : f.calls with
  | nil =>
    have step := Step.finish (store := e.store st) (locals := l)
      (arity := f.results.length) (remainder := [])
    simpa only [Env.backTo,List.append_nil] using Path.single (tag := .exit []) step
  | cons c cs =>
    exact .single (.returnFromCallFallthrough (f.same c (by rw [eq]; exact .head _)))

theorem Frame.top {same : Here calls}
    (hit : (entry fn calls same).labels[i]? = some ts)
    (path : (entry fn calls same).jump e t l i a) :
    (i = 0 ∧ ts = fn.results) ∧
      Path a (e.endCall (entry fn calls same) t (l.values.take fn.results.length)) 0 (.exit calls) := by
  cases i with
  | succ i => cases hit
  | zero =>
    cases hit
    obtain ⟨p,cs,vs,target,rest⟩ := path
    cases target
    refine ⟨⟨rfl,rfl⟩,?_⟩
    have last := Frame.finish (f := entry fn calls same) (e := e) (st := t)
      (l := {l with values := l.values.take fn.results.length}) rfl
    simp only [entry,List.take_take,Nat.min_self] at last
    exact rest.trans last

theorem ValidOps.invoke (ops : ValidOps e n) (same : Here calls)
    (inside : ¬i < e.m.imports.length)
    (hit : e.m.funcs[i-e.m.imports.length]? = some fn)
    (good : e.good st) (args : Stack fn.params base vs) :
    Invocation e (entry fn calls same) base n
      (e.active (entry fn calls same) st (fn.toLocals (vs.take fn.numParams).reverse) fn.body)
      (run n e.m i st vs e.h.env) := by
  have mem := List.mem_of_getElem? hit
  obtain ⟨_,_,_,body⟩ := e.valid.functions fn mem
  obtain ⟨locals, code⟩ := Native.scalar_function e.valid.scalar mem
  have checked := ops.code (f := entry fn calls same) body code good (l := fn.toLocals (vs.take fn.numParams).reverse)
    (args.args.append (typed.zero locals)) (Stack.empty (base := []))
  have absent : e.m.imports[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt inside)
  rw [run,absent]
  simp only [hit,Function.numParams,args.drop] at checked ⊢
  generalize exec n e.m st (fn.toLocals (vs.take fn.params.length).reverse) fn.body e.h.env = r
    at checked ⊢
  cases checked with
  | fall ok loc out path =>
    exact .success ok out.take (path.trans (Frame.finish (f := entry fn calls same) rfl))
  | branch ok loc label out path =>
    obtain ⟨⟨rfl,rfl⟩,last⟩ := Frame.top label path
    exact .success ok out last
  | leave ok out path => exact .success ok out (path.lower (by decide))
  | trap reason path => exact .trap reason (path.lower (by decide))
  | short prog => exact .short prog

#print axioms Frame.top
#print axioms ValidOps.invoke

end LeanExe.X86.Execution.Fuel
