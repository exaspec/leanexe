module

public import DirectX86.CallPoint
public import DirectX86.EntryCharge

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

def invocation (e : Fuel.Env α) (im : Native.Image) (j : Nat) (fn : Wasm.Function)
    (st : Store α) (args : List Value) (calls : List CallFrame) (stack : List Activation) :
    Source α :=
  ⟨⟨.running ⟨fn.toLocals args,fn.body,fn.results.length,[],[],calls⟩,e.store st⟩,
    allocate e.m im (e.m.imports.length+j) :: stack⟩

def Entries (g : Root e X) : Prop :=
  ∀ {j fn st args calls stack s origin}, e.m.funcs[j]? = some fn → typed args fn.params →
    Callers g s origin fn.results calls stack →
    Entry e g.image X s (e.m.imports.length+j) st args origin →
    charge e.m g.image (e.m.imports.length+j) ≤ s.budget.toNat →
    charge e.m g.image (e.m.imports.length+j) ≤ s.stackBytes →
    Execution.Runs X g.host
      (Related (Matched g (invocation e g.image j fn st args calls stack))) [] origin

theorem Callers.space (trail : Callers g s origin rs calls stack) :
    (invocation e g.image j fn st args calls stack).charges.sum ≤ g.site.budget.toNat ↔
      charge e.m g.image (e.m.imports.length+j) ≤ s.budget.toNat := by
  rw [← trail.budget]
  simp only [invocation,Source.charges,List.map_cons,List.sum_cons,allocate,cost,Nat.add_le_add_iff_right]

theorem Callers.available (trail : Callers g s origin rs calls stack)
    (fits : (invocation e g.image j fn st args calls stack).charges.sum ≤ g.site.stackBytes) :
    charge e.m g.image (e.m.imports.length+j) ≤ s.stackBytes := by
  have below := Nat.le_trans fits trail.stackBytes
  exact Nat.le_of_add_le_add_right (show charge e.m g.image (e.m.imports.length+j) + cost stack ≤
    s.stackBytes + cost stack by simpa only [invocation,Source.charges,List.map_cons,List.sum_cons,
      allocate,cost] using below)

theorem Callers.reject (trail : Callers g s origin rs calls stack)
    (found : e.m.funcs[j]? = some fn)
    (entry : Entry e g.image X s (e.m.imports.length+j) st args origin)
    (low : s.budget.toNat < charge e.m g.image (e.m.imports.length+j)) :
    Execution.Runs X g.host (g.short st) [] origin := by
  have run := stack_failure (x := origin) (h := e.h) g.gen.built found entry.ready
    entry.start.2.1 entry.start.2.2.1 low
  exact (run.silent (second := g.host)).bind (ys := []) fun _ bad =>
    trail.unwind entry.start.2.2.2.1 (by decide) bad g.host

theorem definedMove (found : e.m.funcs[j]? = some fn)
    (types : typed args fn.params) (parts : l.values = args.reverse ++ rest) :
    Move e.m im (active c st l (.call (e.m.imports.length+j)::prog) cs calls stack) []
      (invocation e im j fn st args (saved c {l with values := rest} prog cs::calls)
        (current c stack)) := by
  obtain ⟨take,drop⟩ := take_args types parts
  have step := Step.call (store := e.store st) (functionIndex := e.m.imports.length+j)
    (fn := fn) (values := l.values) (params := l.params) (localValues := l.locals)
    (code := prog) (arity := c.view.frame.results.length) (remainder := [])
    (controls := cs) (calls := calls) (Nat.not_lt_of_ge (Nat.le_add_right _ _))
    (by change e.m.funcs[e.m.imports.length+j-e.m.imports.length]? = _; rwa [Nat.add_sub_cancel_left])
  rw [Function.numParams,take,drop] at step
  exact Move.step step

#print axioms Callers.space
#print axioms Callers.reject
#print axioms definedMove

end LeanExe.X86.Execution.Sim
