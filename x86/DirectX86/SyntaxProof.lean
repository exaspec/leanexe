module

public import DirectX86.SyntaxStep

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open Wasm Wasm.SmallStep

variable {α : Type} {e : Fuel.Env α}

inductive FromEntry (e : Fuel.Env α) : Config α → Prop where
  | start {j : Nat} {fn : Wasm.Function} {st : Store α} {args : List Value}
      (hit : e.m.funcs[j]? = some fn) :
      FromEntry e ⟨.running ⟨fn.toLocals args,fn.body,fn.results.length,[],[],[]⟩,e.store st⟩
  | step {a b : Config α} {kind : StepKind} (before : FromEntry e a) (one : Step a kind b) :
      FromEntry e b

theorem FromEntry.move {im : Native.Image} {src dst : Source α} {xs : List (Request α)}
    (before : FromEntry e src.config) (one : Move e.m im src xs dst) :
    FromEntry e dst.config := by
  cases one with
  | step act => exact before.step act

namespace Syntax

set_option maxRecDepth 12000

variable {m : Module} {test : Wasm.Instruction → Bool}
    {i : Wasm.Instruction} {p q : Program} {n j : Nat} {cs : List ControlFrame}
    {fs : List CallFrame} {r : RuntimeEnv α} {f : ControlFrame} {caller : CallFrame}

def Uses (e : Fuel.Env α) (op : Wasm.Instruction) : Prop :=
  ∃ st l prog arity cs calls,
    FromEntry e ⟨.running ⟨l,op::prog,arity,[],cs,calls⟩,e.store st⟩

def Arity (e : Fuel.Env α) (n : Nat) : Prop :=
  ∃ st l prog cs calls, FromEntry e ⟨.running ⟨l,prog,n,[],cs,calls⟩,e.store st⟩

theorem Checked.holds {cfg : Config α} (all : Checked e.m test) (path : FromEntry e cfg) :
    Holds e.m test cfg := by
  induction path with
  | start found =>
    have mem := List.mem_of_getElem? found
    exact ⟨rfl,e.resolves.length,⟨_,mem,rfl⟩,all _ mem,trivial,trivial⟩
  | step _ act ih => exact preserve all act ih

theorem Checked.used (all : Checked e.m test) (used : Uses e i) : test i = true := by
  obtain ⟨_,_,_,_,_,_,path⟩ := used
  exact (all.holds path).code.cons.1

theorem Checked.arity (all : Checked e.m test) (hit : Arity e n) : HasResult e.m n := by
  obtain ⟨_,_,_,_,_,path⟩ := hit
  exact (all.holds path).result

#print axioms Checked.used
#print axioms Checked.arity

end Syntax
end LeanExe.X86.Execution.Sim
