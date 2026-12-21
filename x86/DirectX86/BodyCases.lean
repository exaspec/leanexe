module

public import DirectX86.SimpleRun
public import DirectX86.CrossRun
public import DirectX86.DefinedStep
public import DirectX86.ReturnRun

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

def Uses (e : Fuel.Env α) (op : Wasm.Instruction) : Prop :=
  ∃ st l prog arity cs calls,
    FromEntry e ⟨.running ⟨l,op::prog,arity,[],cs,calls⟩,e.store st⟩

def Arity (e : Fuel.Env α) (n : Nat) : Prop :=
  ∃ st l prog cs calls, FromEntry e ⟨.running ⟨l,prog,n,[],cs,calls⟩,e.store st⟩

def Operations (e : Fuel.Env α) (X : Setting) : Prop :=
  ∀ {c : Context e X} {op}, Uses e op → straight op = true → (∀ i, op ≠ .call i) → Handles c op

def Results (e : Fuel.Env α) (X : Setting) : Prop :=
  ∀ {c : Context e X}, Arity e c.view.frame.results.length → Outputs c

theorem bodies (entries : Entries g) (ops : Operations e X) (results : Results e X) : Bodies g := by
  intro c st l prog cs calls stack y code trail path act
  have out : Outputs c := results (c := c) ⟨st,l,prog,cs,calls,path⟩
  cases prog with
  | nil =>
    cases cs with
    | nil => exact trail.leave code act (.inl ⟨rfl,rfl⟩) out
    | cons => exact trail.cross code act fun h => h.leave
  | cons op prog =>
    by_cases kind : straight op = true
    · by_cases call : ∃ i, op = .call i
      · obtain ⟨i,rfl⟩ := call
        exact trail.call code act entries
      have same : ∀ i, op ≠ .call i := fun i eq => call ⟨i,eq⟩
      exact trail.simple code act kind same (ops ⟨st,l,prog,_,cs,calls,path⟩ kind same)
    unfold straight at kind
    split at kind
    · exact trail.trap code act
    · exact trail.leave code act (.inr ⟨_,rfl⟩) out
    · exact trail.cross code act fun h => h.jump c.room
    · exact trail.cross code act fun h => h.conditional c.room
    · exact trail.cross code act fun h => h.enterBlock
    · exact trail.cross code act fun h => h.enterLoop
    · exact trail.cross code act fun h => h.enterIf c.room
    · contradiction

#print axioms bodies

end LeanExe.X86.Execution.Sim
