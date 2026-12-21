module

public import DirectX86.DirectLocals
public import DirectX86.ShortResult
public import DirectX86.ControlStep
public import DirectX86.StepSimulation
public import DirectX86.SourceLocal

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

structure Context {α : Type} (e : Fuel.Env α) (X : Setting) where
  view : View
  size : Nat
  debit : Nat
  stop : Nat
  ret : Nat
  site : Site
  origin : Machine
  alloc : Allocation e.m view.image X site e.h origin size debit stop
  room : view.slots ≤ size/8
  results : view.frame.results.length ≤ site.count
  exits : Departures view ret stop

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

def Quiet (X : Setting) (x : Machine) (post : Machine → Prop) : Prop :=
  ∀ ⦃β : Type⦄ (host : Request β → Machine → (Machine → Prop) → Prop),
    Execution.Runs X host post [] x

variable {P Q : Machine → Prop}

theorem Quiet.same (here : P x) : Quiet X x P := fun _ _ => .done here

theorem Quiet.thenDo (run : Quiet X x P) (rest : ∀ y, P y → Quiet X y Q) :
    Quiet X x Q :=
  fun _ host => (run host).bind (ys := []) fun y hit => rest y hit host

theorem Quiet.reaches {p : IntRegs → MachineView → Prop}
    (run : Reaches X p n x.a x.v)
    (after : ∀ b w, p b w → P ⟨b,w,x.f⟩) : Quiet X x P := by
  intro β host
  refine (of_reaches run x.f).mono ?_
  rintro ⟨b,w,g⟩ ⟨done,eq⟩
  change g = x.f at eq
  subst g
  exact after b w done

theorem Quiet.segment {host : Request α → Machine → (Machine → Prop) → Prop}
    {next : Nat → Machine → Prop} (run : Quiet X x P) (lt : i < k)
    (post : ∀ y, P y → next i y) : Segment X host next k [] x := by
  cases run host with
  | done here => exact .inl ⟨rfl,i,lt,post _ here⟩
  | compute first rest =>
    exact .inr (first.mono fun y got => (rest _ got).mono fun _ endAt => ⟨i,post _ endAt⟩)

structure LocalsAt (v : View) (ws : Words) (l : Locals) : Prop where
  types : typed (l.params ++ l.locals) v.frame.locals
  read : AtWords ws 0 (l.params ++ l.locals)

structure StateAt (c : Context e X) (st : Store α) (l : Locals) (ts : Stack)
    (ws : Words) (p : Nat) (y : Machine) : Prop where
  here : InFrame c.alloc st ws p y
  vars : LocalsAt c.view ws l
  fit : Fits ws c.view.frame.locals.length ts l.values

def ActiveConfig (c : Context e X) (st : Store α) (l : Locals) (prog : Program)
    (cs : List ControlFrame) (calls : List CallFrame) : Config α :=
  ⟨.running ⟨l,prog,c.view.frame.results.length,[],cs,calls⟩,e.store st⟩

def Advances (c : Context e X) (op : Wasm.Instruction) (st : Store α) (l : Locals)
    (t : Store α) (r : Locals) :=
  ∀ prog cs calls, Step (ActiveConfig c st l (op::prog) cs calls) (.instruction op)
    (ActiveConfig c t r prog cs calls)

def Fails (c : Context e X) (op : Wasm.Instruction) (st : Store α) (l : Locals)
    (why : TrapReason) :=
  ∀ prog cs calls, Step (ActiveConfig c st l (op::prog) cs calls) (.instruction op)
    ⟨.trapped why,e.store st⟩

def After (c : Context e X) (ws : Words) (base : Nat) (t : Store α) (r : Locals)
    (rs : Stack) (q : Nat) (z : Machine) :=
  ∃ us, Intact c.view.frame.locals.length base ws us ∧ StateAt c t r rs us q z

inductive Progress (c : Context e X) (op : Wasm.Instruction) (st : Store α)
    (l : Locals) (ws : Words) (base : Nat) (rs : Stack) (q : Nat) (y : Machine) : Prop where
  | next {t : Store α} {r : Locals} (step : Advances c op st l t r) (height : base ≤ rs.length)
      (run : Quiet X y (After c ws base t r rs q)) : Progress c op st l ws base rs q y
  | trap {why status} (step : Fails c op st l why) (code : reported e.h why = some status)
      (run : Quiet X y (Returned e.m c.view.image X c.site e.h c.origin st status [])) :
      Progress c op st l ws base rs q y

def Handles (c : Context e X) (op : Wasm.Instruction) : Prop :=
  ∀ {base ts rs a b st l ws y},
    Seen c.view (plain e.m c.view.frame base ts op) a rs b →
    base ≤ ts.length → StateAt c st l ts ws a.code.size y →
    Progress c op st l ws base rs b.code.size y

#print axioms Quiet.segment

end LeanExe.X86.Execution.Sim
