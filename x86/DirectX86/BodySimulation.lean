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
  FromEntry e src.config ∧ Covered e.m g.image g.site src ∧
  (Matched g src k y ∨ Execution.Instruction X y (Execution.Runs X g.host (Related (Matched g src)) []))

theorem Starting.related (path : FromEntry e src.config)
    (covered : Covered e.m g.image g.site src)
    (run : Execution.Runs X g.host (Related (Matched g src)) [] x) :
    Related (Starting g src) x := by
  cases run with
  | done same => exact ⟨same.choose,path,covered,.inl same.choose_spec⟩
  | compute act rest => exact ⟨0,path,covered,.inr (act.mono rest)⟩

theorem Starting.beginAt (ready : Starting g src k y) :
    Execution.Runs X g.host (Related (Matched g src)) [] y := by
  rcases ready.2.2 with here | first
  · exact .done ⟨k,here⟩
  · exact .compute first fun _ r => r

theorem Starting.step (body : Bodies g) (le : n ≤ g.site.budget.toNat) :
    StepRule e.m g.image n X (g.hostAt n) (Starting g) := by
  intro a b xs k y start before move enough
  have limit := Nat.le_trans before le
  have fits := Nat.le_trans enough le
  have path := start.1
  have after := path.move move
  have covered : Covered e.m g.image g.site b :=
    fun _ _ tail => start.2.1 _ _ (.cons limit move tail)
  have room := covered _ _ (.nil fits)
  have lift : ∀ z, Related (Matched g b) z → Related (Starting g b) z :=
    fun _ ⟨i,h⟩ => ⟨i,after,covered,.inl h⟩
  rcases start.2.2 with here | first
  · rcases (here.next body path move).1 fits room with ⟨rfl,i,lt,ok⟩ | act
    · exact .inl ⟨rfl,i,lt,after,covered,.inl ok⟩
    · exact .inr (act.mono fun _ p => (p.relax before).mono lift)
  · right
    refine first.mono fun _ pre => Execution.Runs.bind (xs := []) (ys := xs) pre.silent ?_
    rintro w ⟨j,ok⟩
    exact (((ok.next body path move).1 fits room).runs.relax before).mono lift

theorem Bodies.simulation (body : Bodies g) (safe : src.config.Safe)
    (initial : FromEntry e src.config)
    (covered : Covered e.m g.image g.site src)
    (beginAt : src.charges.sum ≤ g.site.budget.toNat → src.charges.sum ≤ g.site.stackBytes →
      Execution.Runs X g.host (Related (Matched g src)) [] g.origin)
    (short : g.site.budget.toNat < src.charges.sum →
      Execution.Runs X g.host (g.short src.config.store.wasm) [] g.origin) :
    Execution.Simulation e.m g.image X g.site e.h g.origin src := by
  refine Simulation.of_steps (fun le => Starting.step body le) safe
    (fun fits => Starting.related initial covered (beginAt fits (covered _ _ (.nil fits)))) short ?_ ?_
  · rintro b y out ⟨k,start⟩ _ last
    exact start.beginAt.mono (fun _ ⟨_,ok⟩ => ok.terminal last)
  · rintro b d y ⟨k,start⟩ _ move low
    have path := start.1
    exact start.beginAt.bind (ys := []) (fun _ ⟨_,ok⟩ => (ok.next body path move).2 low)

#print axioms Bodies.simulation

end LeanExe.X86.Execution.Sim
