module

public import DirectX86.InstanceState
public import Interpreter.Wasm.SmallStep

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

structure Request (α : Type) where
  index : Nat
  store : Store α
  args : List Value

variable {α : Type}

/-- A host step consumes the arguments on top of the operand stack. -/
def effects (c : Config α) (k : StepKind) : List (Request α) :=
  match c.expr, k with
  | .running t, .host i =>
    let n := (c.store.runtime.currentModule.imports[i]?.map (·.params.length)).getD 0
    [⟨i, c.store.wasm, (t.locals.values.take n).reverse⟩]
  | _, _ => []

def charge (m : Module) (im : Native.Image) (i : Nat) : Nat :=
  if i < m.imports.length then 0
  else Native.readWord im.code (im.entries[i]?.getD 0 + 1)

structure Activation where
  bytes : Nat
  inlines : Bool

def specialized (m : Module) (i : Nat) : Bool :=
  if i < m.imports.length then false else
  match m.funcs[i-m.imports.length]? with
  | some fn => (Native.selected m i fn.numParams).isSome
  | none => false

def allocate (m : Module) (im : Native.Image) (i : Nat) : Activation :=
  ⟨charge m im i, specialized m i⟩

def nested (m : Module) (im : Native.Image) (stack : List Activation) (i : Nat) : Activation :=
  if stack.head?.any (·.inlines) then ⟨0, true⟩ else allocate m im i

theorem nested_le (m : Module) (im : Native.Image) (s : List Activation) (i : Nat) :
    (nested m im s i).bytes ≤ charge m im i := by
  unfold nested
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

def live (m : Module) (im : Native.Image) (stack : List Activation) :
    StepKind → List Activation
  | .instruction (.call i) => nested m im stack i :: stack
  | .administrative .returnFromCall => stack.tail
  | _ => stack

structure Source (α : Type) where
  config : Config α
  frames : List Activation

def Source.charges (a : Source α) := a.frames.map Activation.bytes

variable (m : Module) (im : Native.Image)

inductive Move : Source α → List (Request α) → Source α → Prop
  | step {a b : Config α} {k : StepKind} {stack}
      (act : SmallStep.Step a k b) :
      Move ⟨a, stack⟩ (effects a k) ⟨b, live m im stack k⟩

/-- Every visited activation fits, including the very first entry. -/
inductive Prefix (budget : Nat) : Source α → List (Request α) → Source α → Prop
  | nil {a : Source α} (fits : a.charges.sum ≤ budget) : Prefix budget a [] a
  | cons {a b c : Source α} {xs ys} (fits : a.charges.sum ≤ budget)
      (now : Move m im a xs b) (rest : Prefix budget b ys c) :
      Prefix budget a (xs ++ ys) c

def beginCall (host : HostEnv α) (i : Nat) (st : Store α)
    (args : List Value) (start : Source α) : Prop :=
  initConfig ⟨m, host, #[]⟩ i st args.reverse = .ok start.config ∧
    start.frames = [allocate m im i]

/-- The entry guard uses the budget.  The live charges before rejection
can have a smaller upper bound, for example when every frame is aligned. -/
def StoppedAt (budget limit : Nat) (start : Source α) (trace : List (Request α))
    (st : Store α) : Prop :=
  (budget < start.charges.sum ∧ trace = [] ∧ st = start.config.store.wasm) ∨
  ∃ a b : Source α, Prefix m im limit start trace a ∧ Move m im a [] b ∧
    budget < b.charges.sum ∧ st = a.config.store.wasm

abbrev Stopped (budget : Nat) := @StoppedAt α m im budget budget

def Infinite (budget : Nat) (start : Source α) (run : Nat → Source α)
    (trace : Nat → List (Request α)) : Prop :=
  run 0 = start ∧ ∀ n, (run n).charges.sum ≤ budget ∧
    Move m im (run n) (trace n) (run (n+1))

def terminal (s : Source α) (out : ObservableOutcome) : Prop :=
  s.config.expr = out.toExpr

def result (s : Source α) : ObservableOutcome → Result α
  | .done values => .Success values s.config.store.wasm
  | .trapped why => .Trap s.config.store.wasm why.message

theorem Prefix.steps {budget : Nat} {a b : Source α} {xs}
    (h : Prefix m im budget a xs b) :
    ∃ ks, SmallStep.Steps a.config ks b.config := by
  induction h with
  | nil => exact ⟨_, .refl _⟩
  | cons _ now _ ih =>
    obtain ⟨ks, rest⟩ := ih
    cases now with
    | step act => exact ⟨_, .cons act rest⟩

#print axioms Prefix.steps

end LeanExe.X86.Execution
