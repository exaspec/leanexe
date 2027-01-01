module

public import DirectX86.SourceOperands
public import DirectX86.SourceDistance

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

open Wasm.Encoding.Spec.Validity (functionTypes globalTypes)

structure ScalarValid (m : Module) : Prop extends Encoding.Spec.Validity.Module m where
  scalar : Native.scalarModule m = true

structure Env (α : Type) where
  m : Module
  h : Host α
  valid : ScalarValid m
  resolves : h.resolved m

structure Frame where
  locals : List ValueType
  results : List ValueType
  labels : List (List ValueType)
  control : List ControlFrame
  calls : List CallFrame
  depth : labels.length = control.length + 1
  ordinary : ∀ c ∈ control, c.kind.isThrowing = false
  same : ∀ c ∈ calls, c.returningInstance = ⟨0⟩

variable {α : Type}

def Frame.context (f : Frame) (m : Module) : Encoding.Spec.Validity.Context :=
  ⟨functionTypes m,f.locals,globalTypes m,f.labels,f.results,m.memory.isSome⟩

def Env.store (e : Env α) (st : Store α) := machineStore e.m e.h.env st

def Env.active (e : Env α) (f : Frame) (st : Store α) (l : Locals) (p : Program) : Config α :=
  ⟨.running ⟨l,p,f.results.length,[],f.control,f.calls⟩,e.store st⟩

def Env.backTo (e : Env α) (calls : List CallFrame) (st : Store α) (vs : List Value) : Config α :=
  match calls with
  | [] => ⟨.done vs,e.store st⟩
  | c :: cs => ⟨.running ⟨{ c.locals with values := vs ++ c.locals.values },
      c.continuation,c.resultArity,c.callerRemainder,c.control,cs⟩,e.store st⟩

def Env.endCall (e : Env α) (f : Frame) (st : Store α) (vs : List Value) : Config α :=
  e.backTo f.calls st vs

def Env.good (e : Env α) (st : Store α) := Shape e.m st ∧ e.h.admits st.host

def Frame.localTypes (f : Frame) (l : Locals) := typed (l.params ++ l.locals) f.locals

def Frame.jump (f : Frame) (e : Env α) (st : Store α) (l : Locals) (i : Nat)
    (a : Config α) : Prop :=
  ∃ code cs vs, branchTarget? f.results.length i f.control l.values = some (code,cs,vs) ∧
    Path a ⟨.running ⟨{ l with values := vs },code,f.results.length,[],cs,f.calls⟩,e.store st⟩ 1

inductive Eval (e : Env α) (f : Frame) (p : Program) (base : List Value)
    (output : List ValueType) (fuel ticks : Nat) (a : Config α) : Continuation α → Prop
  | fall {t r} (ok : e.good t) (loc : f.localTypes r) (out : Stack output base r.values)
      (path : Path a (e.active f t r p) ticks) : Eval e f p base output fuel ticks a (.Fallthrough t r)
  | branch {i t r ts} (ok : e.good t) (loc : f.localTypes r) (label : f.labels[i]? = some ts)
      (out : typed (r.values.take ts.length) ts.reverse) (path : f.jump e t r i a) :
      Eval e f p base output fuel ticks a (.Break i t r)
  | leave {t vs} (ok : e.good t) (out : typed (vs.take f.results.length) f.results.reverse)
      (path : Path a (e.endCall f t (vs.take f.results.length)) 1 (.exit f.calls)) :
      Eval e f p base output fuel ticks a (.Return t vs)
  | trap {t} (reason : TrapReason)
      (path : Path a ⟨.trapped reason,e.store t⟩ 1 .any) :
      Eval e f p base output fuel ticks a (.Trap t reason.message)
  | short (prog : Advances a fuel) : Eval e f p base output fuel ticks a .OutOfFuel

def Checks (e : Env α) (n : Nat) (f : Frame) (op : Wasm.Instruction)
    (input output : List ValueType) : Prop :=
  ∀ {st l base p}, e.good st → f.localTypes l → Stack input base l.values →
    Eval e f p base output n 1 (e.active f st l (op :: p)) (execOne n e.m st l op e.h.env)

def ChecksCode (e : Env α) (n : Nat) (f : Frame) (p : Program)
    (input output : List ValueType) : Prop :=
  ∀ {st l base}, e.good st → f.localTypes l → Stack input base l.values →
    Eval e f [] base output n 0 (e.active f st l p) (exec n e.m st l p e.h.env)

variable {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

theorem Checks.zero : Checks e 0 f op input output := by
  intro st l base p _ _ _
  rw [execOne.eq_def]
  exact .short .zero

theorem Checks.frame (check : Checks e n f op input output) :
    Checks e n f op (ts ++ input) (ts ++ output) := by
  intro st l base p ok loc args
  obtain ⟨mid,lower,upper⟩ := args.split
  have h := check (p := p) ok loc upper
  generalize execOne n e.m st l op e.h.env = c at h ⊢
  cases h with
  | fall good locals out path => exact .fall good locals (lower.join out) path
  | branch good locals label out path => exact .branch good locals label out path
  | leave good out path => exact .leave good out path
  | trap reason path => exact .trap reason path
  | short prog => exact .short prog

#print axioms Checks.zero
#print axioms Checks.frame

end LeanExe.X86.Execution.Fuel
