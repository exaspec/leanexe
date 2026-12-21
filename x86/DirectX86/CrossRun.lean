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

theorem Callers.cross (code : Emitted g c)
    (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (act : Visit c st l prog cs y)
    (go : ∀ {ws p}, Running c.view e.m c.ret ws cs l.values prog p →
      Crosses c.view e.m c.ret (c.size/8) ws p cs l.values prog) :
    Next g (active c st l prog cs calls stack) (work prog cs) y := by
  obtain ⟨ws,p,here,vars,live⟩ := act
  obtain ⟨after,values,body,us,q,n,move,run,decrease,kept,endAt⟩ := go live
  have source := move (e.store st) (current c stack) l.params l.locals [] calls
  rw [code.image] at source
  refine Next.fitting source trail.fits (Segment.reaches (here.travel run) decrease ?_)
  rintro ⟨b,w,f⟩ h rfl
  exact Matched.running (l := {l with values}) code trail
    ⟨us,q,h,vars.change kept _,endAt⟩

#print axioms Callers.cross

end LeanExe.X86.Execution.Sim
