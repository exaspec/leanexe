module

public import DirectX86.ResumeCall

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

structure Entry (e : Fuel.Env α) (im : Native.Image) (X : Setting) (s : Site) (i : Nat)
    (st : Store α) (args : List Value) (x : Machine) : Prop where
  ready : Ready e.m im i X s args st x.a x.v
  start : Start e.m im X s e.h i st args x

theorem Visit.call (active : Visit c st l (.call i :: prog) cs y)
    (gen : Generated e.m c.view.image c.view.labels) :
    ∃ ty args rest child, Execution.signature e.m i = some ty ∧ typed args ty.params ∧
      l.values = args.reverse ++ rest ∧
      Reaches X (fun b w =>
        Entry e c.view.image X child i st args ⟨b,w,y.f⟩ ∧
        ReturnsTo c i ty child ⟨b,w,y.f⟩ {l with values := rest} prog cs) 3 y.a y.v := by
  obtain ⟨a,b,base,ts,rs,one,ws,_,state,go⟩ := active.plain rfl
  change Seen c.view (Native.call e.m c.view.frame base ts i) a rs b at one
  obtain ⟨ty,tail,rfl,level,rfl,ops⟩ := one.call gen c.exits c.room
  obtain ⟨args,rest,values,types,fit,params⟩ := split_args state.fit
  obtain ⟨target,entry,code⟩ := ops.destination
  refine ⟨ty,args,rest,dest c (c.view.frame.locals.length+tail.length) a.code.size ty,
    ops.signature,types,values,
    (state.here.enter code ops.window entry ops.signature types (Nat.le_refl _) params).mono ?_⟩
  intro b w entered
  exact ⟨⟨entered.ready,entered.start⟩,returns_to ops entered.suspended go level
    ⟨state.vars.types,state.vars.read⟩ fit⟩

#print axioms Visit.call

end LeanExe.X86.Execution.Sim
