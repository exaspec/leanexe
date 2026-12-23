module

public import DirectX86.SuspendCall
public import DirectX86.ImportRun

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

variable {cs : List ControlFrame} {calls : List CallFrame} {ty₀ : FuncType}
    {child : Site} {args rest : List Value} {first : Nat} {status : UInt32}


structure Root (e : Fuel.Env α) (X : Setting) where
  image : Native.Image
  labels : Builder
  gen : Generated e.m image labels
  stable : e.h.stable X
  responsive : e.h.responsive e.m image X
  site : Site
  origin : Machine

variable {g : Root e X} {stack : List Activation} {s : Site} {origin : Machine}
    {fn : Wasm.Function} {out : ObservableOutcome} {why : TrapReason}
    {src dst : Source α} {xs : List (Request α)} {lab : Builder}

abbrev Root.hostAt (g : Root e X) := Execution.callbackAt e.m g.image X g.site e.h

abbrev Root.host (g : Root e X) := g.hostAt g.site.budget.toNat

structure Emitted (g : Root e X) (c : Context e X) : Prop where
  image : c.view.image = g.image
  gen : Generated e.m c.view.image c.view.labels

def saved (c : Context e X) (l : Locals) (prog : Program) (cs : List ControlFrame) :
    CallFrame :=
  ⟨l,prog,c.view.frame.results.length,[],cs,⟨0⟩⟩

def current (c : Context e X) (stack : List Activation) := (⟨c.debit,false⟩ : Activation) :: stack

inductive Callers (g : Root e X) :
    Site → Machine → Stack → List CallFrame → List Activation → Prop where
  | root {rs : Stack} : Callers g g.site g.origin rs [] []
  | push {c : Context e X} {calls : List CallFrame} {stack : List Activation}
      {i : Nat} {ty : FuncType} {child : Site} {origin : Machine} {l : Locals}
      {prog : Program} {cs : List ControlFrame}
      (code : Emitted g c)
      (prev : Callers g c.site c.origin c.view.frame.results calls stack)
      (back : ReturnsTo c i ty child origin l prog cs) :
      Callers g child origin ty.results (saved c l prog cs :: calls) (current c stack)

def cost (stack : List Activation) := (stack.map Activation.bytes).sum

theorem cost.current_eq : cost (current c stack) = c.debit + cost stack := by
  simp [cost,current]

theorem Callers.budget (trail : Callers g s origin rs calls stack) :
    s.budget.toNat + cost stack = g.site.budget.toNat := by
  induction trail with
  | root => simp [cost]
  | push _ _ back ih => rw [cost.current_eq, ← Nat.add_assoc, back.budget, ih]

theorem Callers.stackBytes (trail : Callers g s origin rs calls stack) :
    g.site.stackBytes ≤ s.stackBytes + cost stack := by
  induction trail with
  | root => simp [cost]
  | push _ _ back ih =>
    have := back.space
    rw [cost.current_eq]
    omega

theorem Callers.bound (trail : Callers g s origin rs calls stack) :
    s.code = g.site.code ∧ s.instancePtr = g.site.instancePtr ∧
    s.stackLow = g.site.stackLow ∧ s.stackTop ≤ g.site.stackTop := by
  induction trail with
  | root => exact ⟨rfl,rfl,rfl,Nat.le_refl _⟩
  | push _ _ back ih =>
    exact ⟨back.nest.code.trans ih.1, back.nest.shared.trans ih.2.1,
      back.nest.low.trans ih.2.2.1, Nat.le_trans back.nest.top ih.2.2.2⟩

theorem Callers.unwind (trail : Callers g s origin rs calls stack)
    (ok : e.h.admits t.host) (bad : status ≠ 0)
    (done : Returned e.m g.image X s e.h origin t status [] z) :
    Quiet X z (Returned e.m g.image X g.site e.h g.origin t status []) := by
  induction trail generalizing z with
  | root => exact Quiet.same done
  | push code _ back ih =>
    rw [← code.image] at done
    exact Quiet.thenDo (back.failure ok bad done) fun _ reply => ih (code.image ▸ reply)

#print axioms Callers.budget
#print axioms Callers.bound
#print axioms Callers.unwind

end LeanExe.X86.Execution.Sim
