module

public import DirectX86.SourceEval
public import DirectX86.DepthCode

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Syntax
open Wasm Wasm.SmallStep

set_option maxRecDepth 12000

variable {α : Type} {m : Module} {e : Fuel.Env α} {test : Wasm.Instruction → Bool}
    {i : Wasm.Instruction} {p q : Program} {n j : Nat} {cs : List ControlFrame}
    {fs : List CallFrame} {r : RuntimeEnv α} {f : ControlFrame} {caller : CallFrame}

def check (test : Wasm.Instruction → Bool) : Nat → Program → Bool
  | 0, _ => false
  | d+1, p => p.all fun op => test op && Depth.permits (fun _ => 0) 0 (check test d) op

def Code (test : Wasm.Instruction → Bool) (p : Program) : Prop := ∃ d, check test d p = true

def Checked (m : Module) (test : Wasm.Instruction → Bool) : Prop :=
  ∀ fn ∈ m.funcs, Code test fn.body

theorem checked {d : Nat} (all : m.funcs.all (fun fn => check test d fn.body) = true) :
    Checked m test := fun _ member => ⟨d,List.all_eq_true.mp all _ member⟩

theorem empty : Code test [] := ⟨1,rfl⟩

theorem Code.cons (h : Code test (i :: p)) :
    test i = true ∧ (∃ d, Depth.permits (fun _ => 0) 0 (check test d) i = true) ∧
      Code test p := by
  obtain ⟨_|d,ok⟩ := h
  · contradiction
  rw [check,List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.1,⟨d,ok.1.2⟩,d+1,ok.2⟩

def Labels (test : Wasm.Instruction → Bool) : List ControlFrame → Prop
  | [] => True
  | f :: rest => Code test f.body ∧ Code test f.continuation ∧ Labels test rest

theorem Labels.branch {a depth : Nat} {vs xs : List Value} {rest}
    (h : Labels test cs)
    (jump : branchTarget? a depth cs vs = some (p, rest, xs)) :
    Code test p ∧ Labels test rest := by
  induction cs generalizing depth with
  | nil =>
    cases depth with
    | zero => cases jump; exact ⟨empty, trivial⟩
    | succ => contradiction
  | cons f cs ih =>
    obtain ⟨body,cont,sub⟩ := h
    cases depth with
    | succ d => exact ih sub jump
    | zero =>
      rw [branchTarget?] at jump
      cases kind : f.kind <;> rw [kind] at jump <;> cases jump
      · exact ⟨cont,sub⟩
      · exact ⟨body,body,cont,sub⟩
      · exact ⟨cont,sub⟩

def HasResult (m : Module) (n : Nat) : Prop := ∃ fn ∈ m.funcs, fn.results.length = n

def Saved (m : Module) (test : Wasm.Instruction → Bool) (id : ModuleInstanceId) :
    List CallFrame → Prop
  | [] => True
  | c :: rest => c.returningInstance = id ∧ HasResult m c.resultArity ∧
    Code test c.continuation ∧ Labels test c.control ∧ Saved m test id rest

structure Active (m : Module) (test : Wasm.Instruction → Bool) (r : RuntimeEnv α)
    (p : Program) (n : Nat) (cs : List ControlFrame) (fs : List CallFrame) : Prop where
  same : r.currentModule = m
  resolved : m.imports.length ≤ r.currentHost.funcs.length
  result : HasResult m n
  code : Code test p
  labels : Labels test cs
  saved : Saved m test r.entry fs

def Holds (m : Module) (test : Wasm.Instruction → Bool) (x : Config α) :=
  match x.expr with
  | .running t => Active m test x.store.runtime t.code t.resultArity t.control t.calls
  | _ => True

#print axioms Labels.branch

end LeanExe.X86.Execution.Sim.Syntax
