module

public import DirectX86.SourceInvoke
public import DirectX86.SourceLoop

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {fn : Function} {im : Native.Image} {start : Source α}

def Settled (m : Module) (im : Native.Image) (start : Source α) (n : Nat) (res : Result α) :=
  (res = .OutOfFuel ∧ Advances start.config n) ∨
  ∃ bound xs last out, Prefix m im bound start xs last ∧ terminal last out ∧ result last out = res

theorem Settled.corresponds {m : Module} {res : Result α} (hit : Settled m im start n res) :
    Corresponds m im start res := hit.imp_left And.left

theorem Settled.safe {m : Module} {r : Nat → Result α}
    (all : ∀ n, Settled m im start n (r n)) : start.config.Safe := by
  intro ks b path
  rcases all (ks.length+1) with ⟨_,progress⟩ | ⟨_,_,_,_,p,endAt,_⟩
  · exact Advances.safe path progress
  · exact p.safe endAt path

theorem ValidOps.result (ops : ValidOps e n) (found : e.m.funcs[i]? = some fn)
    (good : e.good st) (ok : typed vs fn.params) :
    let j := e.m.imports.length+i
    Settled e.m im (definedStart e.m im e.h j fn st vs) n (run n e.m j st vs.reverse e.h.env) := by
  let j := e.m.imports.length+i
  let f := entry fn [] (by simp [Here])
  have args : Stack fn.params [] vs.reverse := ⟨_,(List.append_nil _).symm,ok.rev⟩
  have path : Invocation e f [] n (e.active f st (fn.toLocals vs) fn.body)
      (run n e.m j st vs.reverse e.h.env) := by
    have hit : e.m.funcs[j-e.m.imports.length]? = some fn := by
      simpa [j] using found
    have checked := ops.invoke (calls := []) (by simp [Here]) (Nat.not_lt_of_ge
      (Nat.le_add_right _ _)) hit good args
    have len : fn.numParams = vs.reverse.length := by simp [Function.numParams,ok.length]
    rw [len,List.take_length,List.reverse_reverse] at checked
    exact checked
  change Settled e.m im (definedStart e.m im e.h j fn st vs) n (run n e.m j st vs.reverse e.h.env)
  generalize run n e.m j st vs.reverse e.h.env = res at path ⊢
  cases path with
  | @success t xs _ _ path =>
    obtain ⟨_,steps,_⟩ := path
    obtain ⟨_,_,_,p⟩ := toPrefix e.m im [allocate e.m im j] steps
    exact .inr ⟨_,_,_,.done xs,p,rfl,by rw [List.append_nil]; rfl⟩
  | trap reason path =>
    obtain ⟨_,steps,_⟩ := path
    obtain ⟨_,_,_,p⟩ := toPrefix e.m im [allocate e.m im j] steps
    exact .inr ⟨_,_,_,.trapped reason,p,rfl,rfl⟩
  | short prog => exact .inl ⟨rfl,prog⟩

#print axioms Settled.safe
#print axioms ValidOps.result

end LeanExe.X86.Execution.Fuel
