module

public import DirectX86.SourceActivation

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {fn : Function} {decl : ImportDecl}

def caller (f : Frame) (l : Locals) (p : Program) (base : List Value) : CallFrame :=
  ⟨{l with values := base},p,f.results.length,[],f.control,⟨0⟩⟩

theorem caller.here : Here (caller f l p base :: f.calls) := by
  intro c mem
  rcases mem with _ | ⟨_,tail⟩
  · rfl
  · exact f.same _ tail

def relay (l : Locals) : Result α → Continuation α
  | .Success vs t => .Fallthrough t { l with values := vs }
  | .Trap t msg => .Trap t msg
  | .Invalid msg => .Invalid msg
  | .OutOfFuel => .OutOfFuel
  | .Thrown tag args t => .Throwing tag args t l

theorem Checks.defined (ops : ValidOps e n) (inside : ¬i < e.m.imports.length)
    (hit : e.m.funcs[i-e.m.imports.length]? = some fn) :
    Checks e (n+1) f (.call i) fn.params fn.results := by
  intro st l base p ok loc args
  have same := caller.here (f := f) (l := l) (p := p) (base := base)
  let callee := entry fn _ same
  have call : Path (e.active f st l (.call i :: p)) (e.active callee st
      (fn.toLocals (l.values.take fn.numParams).reverse) fn.body) 1 .push := by
    have drop : l.values.drop fn.numParams = base := args.drop
    subst base
    exact .single (.call inside hit)
  have checked := ops.invoke same inside hit ok args
  have eqCall : execOne (n+1) e.m st l (.call i) e.h.env =
      relay l (run n e.m i st l.values e.h.env) := by rw [execOne.eq_def]; rfl
  rw [eqCall]
  generalize run n e.m i st l.values e.h.env = r at checked ⊢
  cases checked with
  | @success t vs good ty path =>
    exact Eval.fall (r := {l with values := vs ++ base}) good loc ⟨vs,rfl,ty⟩ (call.call path)
  | trap reason path => exact .trap reason (call.appendAny path)
  | short prog => exact .short (prog.prepend call)

theorem Checks.imported (hit : e.m.imports[i]? = some decl) :
    Checks e (n+1) f (.call i) decl.params decl.results := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  have typedArgs : typed (vs.take decl.params.length).reverse decl.params := args.args
  obtain ⟨hf,found,reply⟩ := e.resolves _ _ hit
  have valid := reply st _ typedArgs ok.1 ok.2
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have openMod : ¬ Closed (e.active f st ⟨ps,ls,vs⟩ (.call i :: p)) := by
    intro absent
    change e.m.imports = [] at absent
    simp [absent] at lt
  have eqCall : execOne (n+1) e.m st ⟨ps,ls,vs⟩ (.call i) e.h.env =
      match hf.invoke st (vs.take decl.params.length).reverse with
      | .Return xs t => .Fallthrough t ⟨ps,ls,xs.take decl.results.length ++ vs.drop decl.params.length⟩
      | .Trap t msg => .Trap t msg
      | .Throw t tag xs => .Throwing tag xs t ⟨ps,ls,vs⟩ := by
    rw [execOne.eq_def]
    simp only [run,hit,found]
    cases hf.invoke st (vs.take decl.params.length).reverse <;> rfl
  rw [eqCall]
  cases answer : hf.invoke st (vs.take decl.params.length).reverse with
  | Return xs t =>
    rw [answer] at valid
    obtain ⟨types,good⟩ := show typed xs.reverse decl.results ∧ e.good t from valid
    have len : xs.length = decl.results.length := by simpa using types.length
    refine .fall good loc ?_ (.single (.callHostReturn lt eq found answer) (ok := fun h => False.elim (openMod h)))
    change Stack _ base (xs.take _ ++ vs.drop _)
    have drop : vs.drop decl.params.length = base := args.drop
    rw [drop,← len,List.take_length]
    exact ⟨xs,rfl,by simpa using types.rev⟩
  | Trap t msg =>
    exact .trap (.host msg) (.single (.callHostTrap lt eq found answer) (ok := fun h => False.elim (openMod h)))
  | Throw t tag xs =>
    rw [answer] at valid
    contradiction

theorem Checks.call {ty : FuncType} (ops : ValidOps e n)
    (found : (Encoding.Spec.Validity.functionTypes e.m)[i]? = some ty) :
    Checks e (n+1) f (.call i) ty.params ty.results := by
  unfold Encoding.Spec.Validity.functionTypes at found
  by_cases lt : i < e.m.imports.length
  · rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map] at found
    obtain ⟨decl,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    exact Checks.imported hit
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt lt),
      List.length_map,List.getElem?_map] at found
    obtain ⟨fn,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    exact Checks.defined ops lt hit

#print axioms Checks.call

end LeanExe.X86.Execution.Fuel
