module

public import DirectX86.SegmentBind
public import DirectX86.Resumption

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

def Outputs (c : Context e X) : Prop :=
  ∀ {st ws vs y}, InFrame c.alloc st ws c.ret y →
    Fits ws c.view.frame.locals.length c.view.frame.results.reverse vs →
    Quiet X y (TransfersResults c.alloc st vs.reverse)

theorem Outputs.short (small : c.view.frame.results.length ≤ 1) : Outputs c := by
  intro st ws vs y here fit
  exact Quiet.same (here.shortExit c.exits rfl small c.room fit c.results)

theorem Quiet.beforeSegment {pred : Machine → Prop} {P : Nat → Machine → Prop}
    {host : Request α → Machine → (Machine → Prop) → Prop}
    (run : Quiet X y pred) (thenDo : ∀ z, pred z → Segment X host P k xs z) :
    Segment X host P k xs y := by
  cases run host with
  | done now => exact thenDo y now
  | compute first rest =>
    exact .inr (first.mono fun a h =>
      (rest a h).bind (ys := xs) fun z reached => (thenDo z reached).runs)

theorem Callers.transfer (code : Emitted g c)
    (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (here : InFrame c.alloc st ws p y)
    (travel : Travel c.view.image (c.size/8) p c.ret ws us n)
    (fit : Fits us c.view.frame.locals.length c.view.frame.results.reverse vs)
    (out : Outputs c) {frame : Activation} :
    Segment X (g.hostAt (cost (current c stack))) (Matched g (backTo e st vs calls frame stack)) k [] y := by
  have types := typed.rev (stack_values fit).1
  rw [List.reverse_reverse] at types
  refine segment_before (here.travel travel) ?_
  intro b w endAt
  refine (out endAt fit).beforeSegment ?_
  rintro z ⟨_,run⟩
  refine segment_after run ?_
  rintro r v ⟨done,vals⟩
  exact trail.resume here.1.admits types (code.image ▸ done) vals (g.hostAt _)

theorem Callers.leave (code : Emitted g c)
    (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (act : Visit c st l prog cs y) (last : leaving prog cs) (out : Outputs c) :
    Next g (active c st l prog cs calls stack) (work prog cs) y := by
  obtain ⟨ws,p,here,vars,live⟩ := act
  have move := returnStep (im := g.image) (c := c) (st := st) (l := l) (stack := stack)
    last trail.same
  have fits := trail.fits
  rw [cost.current_eq] at fits
  refine Next.fitting move (backTo.within fits) ?_
  rcases last with ⟨rfl,rfl⟩ | ⟨tail,rfl⟩
  · obtain ⟨fit,join⟩ := live.finish
    obtain ⟨_,run⟩ := join.travel (ws := ws) (n := c.size/8)
    have eq : c.view.frame.results.length = l.values.length := by
      simpa using fit.length.symm
    rw [eq,List.take_length]
    exact trail.transfer code here run fit out
  · obtain ⟨us,k,run,_,fit⟩ := live.returned c.room
    exact trail.transfer code here run fit out

#print axioms Outputs.short
#print axioms Callers.leave

end LeanExe.X86.Execution.Sim
