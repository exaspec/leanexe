module

public import DirectX86.SyntaxStep

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Syntax
open Wasm Wasm.SmallStep

set_option maxRecDepth 12000

variable {α : Type} {m : Module} {e : Fuel.Env α} {test : Wasm.Instruction → Bool}
    {i : Wasm.Instruction} {p q : Program} {n j : Nat} {cs : List ControlFrame}
    {fs : List CallFrame} {r : RuntimeEnv α} {f : ControlFrame} {caller : CallFrame}

theorem host_length (e : Fuel.Env α) : e.m.imports.length ≤ e.h.env.funcs.length := by
  by_contra! missing
  obtain ⟨_,hit,_⟩ := e.resolves _ _ (List.getElem?_eq_getElem missing)
  rw [List.getElem?_eq_none (by exact Nat.le_refl _)] at hit
  contradiction

theorem Checked.holds {cfg : Config α} (all : Checked e.m test) (path : FromEntry e cfg) :
    Holds e.m test cfg := by
  induction path with
  | start found =>
    have mem := List.mem_of_getElem? found
    exact ⟨rfl,host_length e,⟨_,mem,rfl⟩,all _ mem,trivial,trivial⟩
  | step _ act ih => exact preserve all act ih

theorem Checked.used (all : Checked e.m test) (used : Uses e i) : test i = true := by
  obtain ⟨_,_,_,_,_,_,path⟩ := used
  exact (all.holds path).code.cons.1

theorem Checked.arity (all : Checked e.m test) (hit : Arity e n) : HasResult e.m n := by
  obtain ⟨_,_,_,_,_,path⟩ := hit
  exact (all.holds path).result

#print axioms Checked.used
#print axioms Checked.arity

end LeanExe.X86.Execution.Sim.Syntax
