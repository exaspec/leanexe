module

public import DirectX86.Matched
public import DirectX86.DepthStep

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

theorem nonzero (code : reported e.h why = some status) : status ≠ 0 := by
  cases why <;> simp only [reported, Option.some.injEq, reduceCtorEq] at code <;>
    (subst status; first | exact e.h.nonzero _ | decide)

theorem Callers.fault (code : Emitted g c)
    (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (step : Fails c op st l why) (err : reported e.h why = some status)
    (ok : e.h.admits st.host)
    (run : Quiet X y (Returned e.m c.view.image X c.site e.h c.origin st status []))
    (same : ∀ j, op ≠ .call j) :
    Next g (active c st l (op::prog) cs calls stack) (work (op::prog) cs) y := by
  have move := Execution.Move.step (m := e.m) (im := g.image) (stack := current c stack)
    (step prog cs calls)
  rw [Depth.unchanged same] at move
  refine Next.fitting move trail.fits ?_
  have all : Quiet X y (Returned e.m g.image X g.site e.h g.origin st status []) :=
    Quiet.thenDo run (fun _ reply =>
    trail.unwind ok (nonzero err) (code.image ▸ reply))
  refine Quiet.segment all (Nat.lt_of_le_of_lt (Nat.zero_le _) (work.next op)) ?_
  exact fun _ bad => .finished (out := .trapped why) rfl ⟨status,err,bad⟩

theorem Callers.simple (code : Emitted g c)
    (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (act : Visit c st l (op::prog) cs y)
    (kind : straight op = true) (same : ∀ j, op ≠ .call j) (proof : Handles c op) :
    Next g (active c st l (op::prog) cs calls stack) (work (op::prog) cs) y := by
  obtain ⟨a,b,base,ts,rs,one,ws,le,state,go⟩ := act.plain kind
  cases proof one le state with
  | next step height run =>
    have move := Execution.Move.step (m := e.m) (im := g.image) (stack := current c stack)
      (step prog cs calls)
    rw [Depth.unchanged same] at move
    exact Next.fitting move trail.fits (Quiet.segment run (work.next op)
      fun _ after => .running code trail (go.visit height after))
  | trap step err run => exact trail.fault code step err state.here.1.admits run same

theorem Callers.trap (code : Emitted g c)
    (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (act : Visit c st l (.unreachable::prog) cs y) :
    Next g (active c st l (.unreachable::prog) cs calls stack) (work (.unreachable::prog) cs) y := by
  obtain ⟨ws,p,here,vars,_,_,_,_,_,_,_,_,pass⟩ := act
  obtain ⟨_,_,_,_,rfl,pending,_,_⟩ := pass.cons
  refine trail.fault code (why := .unreachable) (status := 1) (fun _ _ _ => .unreachable)
    rfl here.1.admits ?_ (by simp)
  have fail := here.fail (pending.trap.1.trap (.inl rfl) c.exits.exit)
  intro β host
  exact Quiet.reaches fail (fun _ _ r => r) host

#print axioms Callers.simple
#print axioms Callers.trap

end LeanExe.X86.Execution.Sim
