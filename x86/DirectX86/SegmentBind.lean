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

variable {pred : IntRegs → MachineView → Prop} {P : Nat → Machine → Prop}
    {host : Request α → Machine → (Machine → Prop) → Prop}

theorem segment_after (run : Reaches X pred (n+1) x.a x.v)
    (post : ∀ r w, pred r w → Execution.Runs X host (Related P) xs ⟨r,w,x.f⟩) :
    Segment X host P k xs x := by
  refine .inr ((first_of_reaches run x.f).mono ?_)
  rintro y ⟨tail,eq⟩
  refine Execution.Runs.bind (xs := []) (ys := xs) (of_reaches tail y.f) ?_
  rintro ⟨r,w,f⟩ ⟨p,same⟩
  change f = y.f at same
  rw [same,eq]
  exact post r w p

theorem segment_before (run : Reaches X pred n x.a x.v)
    (post : ∀ r w, pred r w → Segment X host P k xs ⟨r,w,x.f⟩) :
    Segment X host P k xs x := by
  cases n with
  | zero => exact post x.a x.v run
  | succ n => exact segment_after run fun r w got => (post r w got).runs

#print axioms segment_after
#print axioms segment_before

end LeanExe.X86.Execution.Sim
