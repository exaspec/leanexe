module

public import DirectX86.Callers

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

variable {g : Root e X} {stack : List Activation} {s : Site} {origin : Machine}
    {fn : Wasm.Function} {out : ObservableOutcome} {why : TrapReason}
    {src dst : Source α} {xs : List (Request α)} {lab : Builder}

inductive FromEntry (e : Fuel.Env α) : Config α → Prop where
  | start {j : Nat} {fn : Wasm.Function} {st : Store α} {args : List Value}
      (hit : e.m.funcs[j]? = some fn) :
      FromEntry e ⟨.running ⟨fn.toLocals args,fn.body,fn.results.length,[],[],[]⟩,e.store st⟩
  | step {a b : Config α} {kind : StepKind} (before : FromEntry e a) (one : Step a kind b) :
      FromEntry e b

theorem FromEntry.move (before : FromEntry e src.config) (one : Move e.m im src xs dst) :
    FromEntry e dst.config := by
  cases one with
  | step act => exact before.step act

def active (c : Context e X) (st : Store α) (l : Locals) (prog : Program)
    (cs : List ControlFrame) (calls : List CallFrame) (stack : List Activation) : Source α :=
  ⟨ActiveConfig c st l prog cs calls, current c stack⟩

abbrev Root.result (g : Root e X) (t : Store α) (out : ObservableOutcome) :=
  matchesResult e.m g.image X g.site e.h g.origin t out

abbrev Root.short (g : Root e X) (st : Store α) :=
  Returned e.m g.image X g.site e.h g.origin st 4 []

inductive Matched (g : Root e X) : Source α → Nat → Machine → Prop where
  | running {c : Context e X} {st : Store α} {l : Locals} {prog : Program}
      {cs : List ControlFrame} {calls : List CallFrame} {stack : List Activation} {y : Machine}
      (code : Emitted g c)
      (trail : Callers g c.site c.origin c.view.frame.results calls stack)
      (act : Visit c st l prog cs y) :
      Matched g (active c st l prog cs calls stack) (work prog cs) y
  | finished {src : Source α} {out : ObservableOutcome} {z : Machine}
      (last : terminal src out) (ok : g.result src.config.store.wasm out z) :
      Matched g src 0 z
  | delay {src dst : Source α} {k : Nat} {y : Machine}
      (move : Move e.m g.image src [] dst) (fits : dst.charges.sum ≤ g.site.budget.toNat)
      (rest : Matched g dst k y) : Matched g src (k+1) y

def Next (g : Root e X) (src : Source α) (k : Nat) (y : Machine) : Prop :=
  ∀ ⦃xs dst⦄, Move e.m g.image src xs dst →
    (dst.charges.sum ≤ g.site.budget.toNat → dst.charges.sum ≤ g.site.stackBytes →
      Segment X (g.hostAt src.charges.sum) (Matched g dst) k xs y) ∧
    (g.site.budget.toNat < dst.charges.sum →
      Execution.Runs X g.host (g.short src.config.store.wasm) [] y)

theorem Next.byMove (move : Move e.m g.image src xs dst)
    (step : dst.charges.sum ≤ g.site.budget.toNat → dst.charges.sum ≤ g.site.stackBytes →
      Segment X (g.hostAt src.charges.sum) (Matched g dst) k xs y)
    (insufficient : g.site.budget.toNat < dst.charges.sum →
      Execution.Runs X g.host (g.short src.config.store.wasm) [] y) :
    Next g src k y := by
  intro rest after other
  obtain ⟨rfl,rfl⟩ := move.unique other
  exact ⟨step,insufficient⟩

theorem Next.fitting (move : Move e.m g.image src xs dst)
    (fits : dst.charges.sum ≤ g.site.budget.toNat)
    (step : Segment X (g.hostAt src.charges.sum) (Matched g dst) k xs y) :
    Next g src k y :=
  Next.byMove move (fun _ _ => step) fun lt => False.elim (Nat.not_lt_of_ge fits lt)

theorem Callers.fits (trail : Callers g c.site c.origin c.view.frame.results calls stack) :
    cost (current c stack) ≤ g.site.budget.toNat := by
  rw [cost.current_eq,← trail.budget]
  exact Nat.add_le_add_right c.alloc.enough _

theorem Matched.terminal (ok : Matched g src k y) (last : Execution.terminal src out) :
    g.result src.config.store.wasm out y := by
  cases ok with
  | running =>
    unfold Execution.terminal active ActiveConfig at last
    cases out <;> contradiction
  | finished same value => exact same.same last ▸ value
  | delay move _ _ => exact False.elim (last.noMove move)

def Bodies (g : Root e X) : Prop :=
  ∀ {c : Context e X} {st l prog cs calls stack y},
    Emitted g c → Callers g c.site c.origin c.view.frame.results calls stack →
    FromEntry e (ActiveConfig c st l prog cs calls) →
    Visit c st l prog cs y → Next g (active c st l prog cs calls stack) (work prog cs) y

theorem Matched.next (body : Bodies g)
    (ok : Matched g src k y) (path : FromEntry e src.config) : Next g src k y := by
  cases ok with
  | running code trail act => exact body code trail path act
  | finished last val =>
    intro _ _ move
    exact False.elim (last.noMove move)
  | delay move fits rest =>
    exact Next.fitting move fits (.inl ⟨rfl,_,Nat.lt_succ_self _,rest⟩)

#print axioms Next.fitting
#print axioms Matched.terminal
#print axioms Matched.next

end LeanExe.X86.Execution.Sim
