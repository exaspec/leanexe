module

public import DirectX86.SyntaxProof
public import Verified.CodeMask

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

register_simp_attr x86_code

def fixedWidth : Wasm.Instruction → Bool
  | .f64PromoteF32 | .f32DemoteF64 => false
  | _ => true

def Code (p : Program) : Prop := Syntax.Code fixedWidth p

variable {d k : Nat} {p q : Program} {i : Wasm.Instruction}

theorem raise (ok : Syntax.check fixedWidth d p = true) (le : d ≤ k) :
    Syntax.check fixedWidth k p = true := by
  induction d generalizing k p with
  | zero => contradiction
  | succ d ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Syntax.check, List.all_eq_true] at ok ⊢
      intro op mem
      obtain ⟨test,sub⟩ := Bool.and_eq_true_iff.mp (ok op mem)
      refine Bool.and_eq_true_iff.mpr ⟨test,?_⟩
      have more := Nat.le_of_succ_le_succ le
      unfold Depth.permits at sub ⊢
      split at sub <;> first
        | exact sub
        | exact ih sub more
        | exact Bool.and_eq_true_iff.mpr
            ⟨ih (Bool.and_eq_true_iff.mp sub).1 more, ih (Bool.and_eq_true_iff.mp sub).2 more⟩

theorem append : Code (p ++ q) ↔ Code p ∧ Code q := by
  constructor
  · rintro ⟨_|d, ok⟩
    · contradiction
    rw [Syntax.check, List.all_append, Bool.and_eq_true] at ok
    exact ⟨⟨d+1,ok.1⟩,⟨d+1,ok.2⟩⟩
  · rintro ⟨⟨d,a⟩,⟨k,b⟩⟩
    refine ⟨d+k+1,?_⟩
    rw [Syntax.check, List.all_append, Bool.and_eq_true]
    exact ⟨raise a (by omega : d ≤ d+k+1),raise b (by omega : k ≤ d+k+1)⟩

def Op (i : Wasm.Instruction) : Prop :=
  fixedWidth i = true ∧ ∃ d, Depth.permits (fun _ => 0) 0 (Syntax.check fixedWidth d) i = true

theorem nil : Code [] := Syntax.empty

theorem cons : Code (i :: p) ↔ Op i ∧ Code p := by
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := Syntax.Code.cons h
    exact ⟨⟨a,b⟩,c⟩
  · rintro ⟨⟨a,d,b⟩,c⟩
    exact (append (p := [i]) (q := p)).mpr ⟨⟨d+1,by simp only [Syntax.check, List.all_cons, a, b,
      List.all_nil, Bool.and_self]⟩, c⟩

theorem branch {n m ps rs} : Op (.iff n m p q ps rs) ↔ Code p ∧ Code q := by
  constructor
  · rintro ⟨_,d,h⟩
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨⟨d,a⟩,⟨d,b⟩⟩
  · rintro ⟨⟨d,a⟩,⟨k,b⟩⟩
    exact ⟨rfl,d+k,Bool.and_eq_true_iff.mpr
      ⟨raise a (Nat.le_add_right ..),raise b (Nat.le_add_left ..)⟩⟩

theorem block {n m ps rs} : Op (.block n m p ps rs) ↔ Code p :=
  ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩

theorem loop {n m ps rs} : Op (.loop n m p ps rs) ↔ Code p :=
  ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩

theorem choose (c : Prop) [Decidable c] :
    Code (if c then p else q) ↔ (if c then Code p else Code q) := by split <;> rfl

theorem simple (a : fixedWidth i = true)
    (b : Depth.permits (fun _ => 0) 0 (fun _ => false) i = true) : Op i :=
  ⟨a,0,b⟩

theorem each {α : Type} {f : α → Wasm.Instruction} {xs : List α}
    (all : ∀ x, Op (f x)) : Code (xs.map f) := by
  induction xs with
  | nil => exact nil
  | cons x _ ih => exact cons.mpr ⟨all x, ih⟩

theorem parts {α : Type} {f : α → Program} {xs : List α}
    (all : ∀ x, Code (f x)) : Code (xs.flatMap f) := by
  induction xs with
  | nil => exact nil
  | cons x _ ih => exact append.mpr ⟨all x, ih⟩

#print axioms append
#print axioms cons

end LeanExe.X86.Execution.Sim.Fixed
