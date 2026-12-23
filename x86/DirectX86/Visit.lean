module

public import DirectX86.LocalState
public import DirectX86.CallEvidence
public import DirectX86.ChildStatus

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

def Visit (c : Context e X) (st : Store α) (l : Locals) (prog : Program)
    (cs : List ControlFrame) (y : Machine) : Prop :=
  ∃ ws p, InFrame c.alloc st ws p y ∧ LocalsAt c.view ws l ∧
    Running c.view e.m c.ret ws cs l.values prog p

def ContinueAt (c : Context e X) (ws : Words) (base : Nat) (rs : Stack)
    (prog : Program) (cs : List ControlFrame) (q : Nat) : Prop :=
  ∃ targets expected stop,
    Scopes c.view e.m c.ret ws targets cs base expected stop ∧
    Remainder c.view e.m targets base expected stop rs prog q

theorem ContinueAt.visit (go : ContinueAt c ws base rs prog cs q)
    (height : base ≤ rs.length) (after : After c ws base t r rs q z) :
    Visit c t r prog cs z := by
  obtain ⟨_,_,_,scope,tail⟩ := go
  obtain ⟨us,kept,state⟩ := after
  exact ⟨us,q,state.here,state.vars,_,_,_,_,_,scope.keep kept,height,state.fit,tail⟩

theorem Visit.plain (active : Visit c st l (op::prog) cs y) (kind : Slot.straight op = true) :
    ∃ a b base ts rs, Seen c.view (Native.plain e.m c.view.frame base ts op) a rs b ∧
      ∃ ws, base ≤ ts.length ∧ StateAt c st l ts ws a.code.size y ∧
      ContinueAt c ws base rs prog cs b.code.size := by
  obtain ⟨ws,p,here,vars,_,_,_,_,_,scope,height,fit,part⟩ := active
  cases part with
  | pass pending check join =>
    obtain ⟨rs,b,one,rest⟩ := pending.plain kind
    exact ⟨_,_,_,_,_,one,ws,height,⟨here,vars,fit⟩,_,_,_,scope,.pass rest check join⟩

theorem ContinueAt.resume (go : ContinueAt c ws base (rs.reverse ++ ts) prog cs q)
    (vars : LocalsAt c.view ws l) (height : base ≤ ts.length)
    (fit : Fits ws c.view.frame.locals.length ts l.values)
    (here : InFrame c.alloc t us q z) (ok : typed vs rs)
    (values : ExactWords us (c.view.frame.locals.length+ts.length) vs)
    (same : ∀ i, i < c.view.frame.locals.length+ts.length → us i = ws i) :
    Visit c t {l with values := vs.reverse ++ l.values} prog cs z := by
  have kept : Intact c.view.frame.locals.length ts.length ws us :=
    fun j lt => same _ (by omega)
  refine go.visit (by rw [List.length_append]; omega) ⟨us,kept.shorten height,here,
    vars.change (fun j lt => same _ (by omega)) _,?_⟩
  have all := ExactWords.stack (typed.rev ok) (by
    rw [List.reverse_reverse]
    exact values) (intact_fit fit kept)
  exact all

theorem split_args (fit : Fits ws k (ps.reverse ++ ts) vs) :
    ∃ args rest, vs = args.reverse ++ rest ∧ typed args ps ∧
      Fits ws k ts rest ∧ AtWords ws (k+ts.length) args := by
  obtain ⟨types,vals⟩ := stack_values fit
  obtain ⟨args,rest,rfl,ty,tail⟩ := types.split
  rw [List.reverse_append] at vals
  have ok := typed.rev ty
  rw [List.reverse_reverse] at ok
  refine ⟨args.reverse,rest,by rw [List.reverse_reverse],ok,?_,?_⟩
  · have t : ExactWords ws (k+([] : Stack).length) rest.reverse := by
      intro i v read
      exact vals _ _ (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1])
    simpa only [List.append_nil] using ExactWords.stack tail t .nil
  · refine ExactWords.represents ?_ ok
    intro i v hit
    have length : rest.reverse.length = ts.length := by simpa using typed.length tail
    rw [Nat.add_assoc]
    apply vals
    rw [List.getElem?_append_right (by omega),length,Nat.add_sub_cancel_left]
    exact hit

#print axioms Visit.plain
#print axioms ContinueAt.resume
#print axioms split_args

end LeanExe.X86.Execution.Sim
