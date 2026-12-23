module

public import DirectX86.Within

@[expose] public section

namespace LeanExe.X86.Execution.Depth
open Wasm Wasm.SmallStep

set_option maxRecDepth 12000

def permits (peak : Nat → Nat) (n : Nat) (nested : Program → Bool) : Wasm.Instruction → Bool
  | .block _ _ body .. | .loop _ _ body .. => nested body
  | .iff _ _ yes no .. => nested yes && nested no
  | .call k => peak k ≤ n
  | .tryTable .. | .throwI .. | .throwRef | .returnCall .. | .callIndirect ..
  | .returnCallIndirect .. | .callRef .. | .returnCallRef .. | .memOp .. => false
  | _ => true

def check (peak : Nat → Nat) (n : Nat) : Nat → Program → Bool
  | 0, _ => false
  | d+1, p => p.all (permits peak n (check peak n d))

def Code (peak : Nat → Nat) (n : Nat) (p : Program) : Prop := ∃ d, check peak n d p = true

def plain : ControlKind → Bool
  | .block | .loop => true
  | _ => false

def Labels (peak : Nat → Nat) (n : Nat) : List ControlFrame → Prop
  | [] => True
  | f :: rest => plain f.kind = true ∧ Code peak n f.body ∧
    Code peak n f.continuation ∧ Labels peak n rest

variable {peak : Nat → Nat} {n : Nat} {p q : Program} {i : Wasm.Instruction} {cs : List ControlFrame}

theorem empty : Code peak n [] := ⟨1, rfl⟩

theorem Code.cons (h : Code peak n (i :: p)) :
    (∃ d, permits peak n (check peak n d) i = true) ∧ Code peak n p := by
  obtain ⟨d, ok⟩ := h
  cases d with
  | zero => contradiction
  | succ d =>
    rw [check, List.all_cons, Bool.and_eq_true] at ok
    exact ⟨⟨d, ok.1⟩, ⟨d+1, ok.2⟩⟩

theorem Code.no (h : Code peak n (i :: p))
    (bad : ∀ nested, permits peak n nested i = false) : False := by
  obtain ⟨d, ok⟩ := h.cons.1
  exact Bool.noConfusion (ok.symm.trans (bad _))

theorem Code.called {k : Nat} (h : Code peak n (.call k :: p)) : peak k ≤ n := by
  obtain ⟨_, ok⟩ := h.cons.1
  exact of_decide_eq_true ok

theorem Labels.branch {a depth : Nat} {vs xs : List Value} {rest}
    (h : Labels peak n cs)
    (jump : branchTarget? a depth cs vs = some (p, rest, xs)) :
    Code peak n p ∧ Labels peak n rest := by
  induction cs generalizing depth with
  | nil =>
    cases depth with
    | zero => cases jump; exact ⟨empty, trivial⟩
    | succ => contradiction
  | cons f cs ih =>
    obtain ⟨ok, body, cont, sub⟩ := h
    cases depth with
    | succ d => exact ih sub jump
    | zero =>
      rw [branchTarget?] at jump
      cases kind : f.kind <;> rw [kind] at jump <;> cases jump
      · exact ⟨cont, sub⟩
      · exact ⟨body, ok, body, cont, sub⟩
      · exact ⟨cont, sub⟩

#print axioms Labels.branch

end LeanExe.X86.Execution.Depth
