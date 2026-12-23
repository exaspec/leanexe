module

public import DirectX86.Matched
public import DirectX86.CallBalance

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

open Fuel

variable {frame : Activation} {kind : StepKind} {ks : List StepKind} {cfg final : Config α}

def inlined (frame : Activation) (stack : List Activation) : Nat → List Activation
  | 0 => stack
  | n+1 => List.replicate n ⟨0,true⟩ ++ frame::stack

theorem inlined_cost : cost (inlined frame stack (n+1)) = frame.bytes + cost stack := by
  simp [inlined,cost,List.map_replicate]

theorem inlined_le (n : Nat) : cost (inlined frame stack n) ≤ frame.bytes + cost stack := by
  cases n with
  | zero => exact Nat.le_add_left _ _
  | succ => exact Nat.le_of_eq inlined_cost

theorem inlined_live (active : frame.inlines = true) :
    live m im (inlined frame stack (n+1)) kind = inlined frame stack ((change kind).after n) := by
  have top : (inlined frame stack (n+1)).head?.any Activation.inlines = true := by
    cases n with
    | zero => exact active
    | succ n => simp only [inlined,List.replicate_succ,List.cons_append,List.head?_cons]; rfl
  unfold live
  split
  · rw [nested,ite_eq_left top]
    simp only [change,Change.after,inlined,List.replicate_succ,List.cons_append]
  · cases n with
    | zero => rfl
    | succ n => simp only [inlined,List.replicate_succ,List.cons_append,List.tail_cons,change,Change.after]
  · rename_i noncall nonret
    have fixed : change kind = .same := by
      unfold change
      split
      · exact False.elim (noncall _ rfl)
      · exact False.elim (nonret rfl)
      · rfl
    rw [fixed]
    rfl

theorem internal_empty (ok : internal kind = true) : effects cfg kind = [] := by
  unfold effects
  cases kind <;> first | contradiction | (cases cfg.expr <;> rfl)

theorem delay (live : frame.inlines = true) (fits : frame.bytes + cost stack ≤ g.site.budget.toNat)
    (path : Steps cfg ks final) (order : Balanced ks n k)
    (done : Related (Matched g ⟨final,inlined frame stack k⟩) z) :
    Related (Matched g ⟨cfg,inlined frame stack n⟩) z := by
  induction path generalizing n with
  | refl =>
    cases order
    exact done
  | cons first _ ih =>
    cases order with
    | @cons kind tail start stop ok rest =>
      have move := Move.step (m := e.m) (im := g.image) (stack := inlined frame stack (start+1)) first
      rw [internal_empty ok,inlined_live live] at move
      obtain ⟨rank,next⟩ := ih rest done
      refine ⟨rank+1,.delay move ?_ next⟩
      change cost (inlined frame stack _) ≤ _
      exact Nat.le_trans (inlined_le _) fits

#print axioms inlined_live
#print axioms delay

end LeanExe.X86.Execution.Sim
