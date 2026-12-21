module

public import DirectX86.SyntaxTree

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Syntax
open Wasm Wasm.SmallStep

set_option maxRecDepth 12000

variable {α : Type} {m : Module} {e : Fuel.Env α} {test : Wasm.Instruction → Bool}
    {i : Wasm.Instruction} {p q : Program} {n j : Nat} {cs : List ControlFrame}
    {fs : List CallFrame} {r : RuntimeEnv α} {f : ControlFrame} {caller : CallFrame}

theorem Active.next (h : Active m test r (i::p) n cs fs) : Active m test r p n cs fs :=
  {h with code := h.code.cons.2.2}

theorem Active.excluded (h : Active m test r (i::p) n cs fs)
    (bad : ∀ nested, Depth.permits (fun _ => 0) 0 nested i = false) : False := by
  obtain ⟨d,eq⟩ := h.code.cons.2.1
  exact Bool.noConfusion (eq.symm.trans (bad _))

theorem Active.branch {a d : Nat} {vs xs : List Value} {rest}
    (h : Active m test r p n cs fs)
    (jump : branchTarget? a d cs vs = some (q, rest, xs)) :
    Active m test r q n rest fs :=
  {h with code := (h.labels.branch jump).1, labels := (h.labels.branch jump).2}

theorem Active.exit (h : Active m test r p n (f::cs) fs) :
    Active m test r f.continuation n cs fs :=
  {h with code := h.labels.2.1, labels := h.labels.2.2}

theorem Active.enter (h : Active m test r (i::p) n cs fs)
    (cont : f.continuation = p) (eq : f.body = q)
    (sub : ∀ nested, Depth.permits (fun _ => 0) 0 nested i = true → nested q = true) :
    Active m test r q n (f::cs) fs := by
  obtain ⟨_,⟨d,valid⟩,tail⟩ := h.code.cons
  have body : Code test q := ⟨d,sub _ valid⟩
  exact { h with code := body, labels := ⟨eq.symm ▸ body,cont.symm ▸ tail,h.labels⟩ }

theorem Active.returning (h : Active m test r p n cs (caller::fs)) :
    caller.returningInstance = r.entry ∧
      Active m test r caller.continuation caller.resultArity caller.control fs := by
  obtain ⟨id,result,code,labels,saved⟩ := h.saved
  exact ⟨id,{h with result,code,labels,saved}⟩

theorem Active.call {fn : Wasm.Function}
    (h : Active m test r (.call j::p) n cs fs) (all : Checked m test)
    (found : r.currentModule.funcs[j - r.currentModule.imports.length]? = some fn)
    (same : caller.returningInstance = r.entry) (cont : caller.continuation = p)
    (labels : caller.control = cs) (arity : caller.resultArity = n) :
    Active m test r fn.body fn.results.length [] (caller::fs) := by
  rw [h.same] at found
  have mem := List.mem_of_getElem? found
  exact {h with
    code := all fn mem
    result := ⟨fn,mem,rfl⟩
    labels := trivial
    saved := ⟨same,arity.symm ▸ h.result,cont.symm ▸ h.next.code,labels.symm ▸ h.labels,h.saved⟩}

theorem Active.thrown (h : Active m test r p n cs fs)
    (body : f.body = []) (cont : f.continuation = []) :
    Active m test r [] n (f::cs) fs :=
  {h with code := empty,labels := ⟨body.symm ▸ empty,cont.symm ▸ empty,h.labels⟩}

theorem Active.unwind {handler : ControlFrame}
    (h : Active m test r [] n (f::handler::cs) fs) :
    Active m test r [] n (f::cs) fs :=
  {h with labels := ⟨h.labels.1,h.labels.2.1,h.labels.2.2.2.2⟩}

theorem Active.unwindCall (h : Active m test r [] n [f] (caller::fs)) :
    Active m test r [] caller.resultArity (f::caller.control) fs :=
  {h.returning.2 with code := empty, labels := ⟨h.labels.1,h.labels.2.1,h.returning.2.labels⟩}

#print axioms Active.call
#print axioms Active.unwindCall

end LeanExe.X86.Execution.Sim.Syntax
