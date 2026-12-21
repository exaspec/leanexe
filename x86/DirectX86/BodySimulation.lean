module

public import DirectX86.Matched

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

def Starting (g : Root e X) (src : Source α) (k : Nat) (y : Machine) : Prop :=
  FromEntry e src.config ∧
  (Matched g src k y ∨ Execution.Instruction X y (Execution.Runs X g.host (Related (Matched g src)) []))

theorem Starting.related (path : FromEntry e src.config)
    (run : Execution.Runs X g.host (Related (Matched g src)) [] x) :
    Related (Starting g src) x := by
  cases run with
  | done same => exact ⟨same.choose,path,.inl same.choose_spec⟩
  | compute act rest => exact ⟨0,path,.inr (act.mono rest)⟩

theorem Starting.beginAt (ready : Starting g src k y) :
    Execution.Runs X g.host (Related (Matched g src)) [] y := by
  rcases ready.2 with here | first
  · exact .done ⟨k,here⟩
  · exact .compute first fun _ r => r

theorem Starting.step (body : Bodies g) :
    StepRule e.m g.image g.site.budget.toNat X g.host (Starting g) := by
  intro a b xs k y start _ move enough
  have path := start.1
  have after := path.move move
  have lift : ∀ z, Related (Matched g b) z → Related (Starting g b) z :=
    fun _ ⟨i,h⟩ => ⟨i,after,.inl h⟩
  rcases start.2 with here | first
  · rcases (here.next body path move).1 enough with ⟨rfl,i,lt,ok⟩ | act
    · exact .inl ⟨rfl,i,lt,after,.inl ok⟩
    · exact .inr (act.mono fun _ p => p.mono lift)
  · right
    refine first.mono fun z before => Execution.Runs.bind (xs := []) (ys := xs) before ?_
    rintro w ⟨j,ok⟩
    exact ((ok.next body path move).1 enough).runs.mono lift

theorem Bodies.simulation (body : Bodies g) (safe : src.config.Safe)
    (initial : FromEntry e src.config)
    (beginAt : src.charges.sum ≤ g.site.budget.toNat →
      Execution.Runs X g.host (Related (Matched g src)) [] g.origin)
    (short : g.site.budget.toNat < src.charges.sum →
      Execution.Runs X g.host (g.short src.config.store.wasm) [] g.origin) :
    Execution.Simulation e.m g.image X g.site e.h g.origin src := by
  refine Simulation.of_steps (Starting.step body) safe
    (fun fits => Starting.related initial (beginAt fits)) short ?_ ?_
  · rintro b y out ⟨k,start⟩ _ last
    exact start.beginAt.mono (fun _ ⟨_,ok⟩ => ok.terminal last)
  · rintro b d y ⟨k,start⟩ _ move low
    have path := start.1
    exact start.beginAt.bind (ys := []) (fun _ ⟨_,ok⟩ => (ok.next body path move).2 low)

#print axioms Bodies.simulation

end LeanExe.X86.Execution.Sim
