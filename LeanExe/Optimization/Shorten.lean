module

public import LeanExe.Optimization.Walk
public import LeanExe.ProofKit.Locals

@[expose] public section

namespace LeanExe.Optimization.Shorten

open Wasm

/-- At zero fuel even an inert instruction exhausts the budget. Keep one
nop when removing a guard would leave the whole frame empty. -/
def witness : Program → Program
  | [] => [.nop]
  | rest => rest

theorem branch_false (label : Nat) (tail : Program) :
    SameCode (.const 0 :: .br_if label :: tail) (witness tail) := by
  intro fuel m σ st s env
  apply Or.inl
  cases fuel with
  | zero => cases tail <;> simp only [witness, exec, execOne.eq_def]
  | succ _ =>
    simp only [exec, execOne.eq_def]
    cases tail with
    | nil => simp only [witness, exec, execOne.eq_def]
    | cons => rfl

theorem branch_true (c : UInt32) (h : c ≠ 0) (label : Nat) (tail : Program) :
    SameCode (.const c :: .br_if label :: tail) [.br label] := by
  intro fuel m σ st s env
  apply Or.inl
  cases fuel with
  | zero => simp only [exec, execOne.eq_def]
  | succ _ =>
    simp only [exec, execOne.eq_def]

def branches : Rule
  | .const c, .br_if label :: tail =>
    if h : c = 0 then ⟨witness tail, by subst c; exact branch_false label tail⟩
    else ⟨[.br label], branch_true c h label tail⟩
  | _, _ => ⟨_, SameCode.refl _⟩

/-- These operations are total even for overflowing operands. In particular
the arithmetic is UInt64 arithmetic, with no assumption about overflow. -/
def constants : Rule
  | .constI64 a, .constI64 b :: .addI64 :: tail =>
    ⟨.constI64 (a + b) :: tail, by
      intro f m σ st s env
      apply Or.inl
      cases f <;> simp only [exec, execOne.eq_def]⟩
  | .constI64 a, .constI64 b :: .subI64 :: tail =>
    ⟨.constI64 (a - b) :: tail, by
      intro f m σ st s env
      apply Or.inl
      cases f <;> simp only [exec, execOne.eq_def]⟩
  | .constI64 a, .constI64 b :: .mulI64 :: tail =>
    ⟨.constI64 (a * b) :: tail, by
      intro f m σ st s env
      apply Or.inl
      cases f <;> simp only [exec, execOne.eq_def]⟩
  | .constI64 a, .eqzI64 :: tail =>
    ⟨.const (if a = 0 then 1 else 0) :: tail, by
      intro f m σ st s env
      apply Or.inl
      cases f <;> simp only [exec, execOne.eq_def]⟩
  | .constI64 a, .wrapI64 :: tail =>
    ⟨.const (UInt32.ofNat (a.toNat % 2 ^ 32)) :: tail, by
      intro f m σ st s env
      apply Or.inl
      cases f <;> simp only [exec, execOne.eq_def]⟩
  | _, _ => ⟨_, SameCode.refl _⟩

/-- Read back the value just written, in either the parameter or local part
of the frame. An invalid slot stays invalid. -/
theorem forward (i : Nat) (tail : Program) :
    SameCode (.localSet i :: .localGet i :: tail) (.localTee i :: tail) := by
  intro fuel m σ st s env
  cases fuel with
  | zero =>
    apply Or.inl
    simp only [exec, execOne.eq_def]
  | succ f =>
    cases hv : s.values with
    | nil =>
      simp only [exec, execOne.eq_def, hv]
      exact .inr ⟨_, _, rfl, rfl⟩
    | cons v vs =>
      by_cases hi : i < (s.params ++ s.locals).length
      · obtain ⟨after, set, frame, stack⟩ := ProofKit.Locals.set?_append s i v hi
        have read : ({ after with values := vs } : Locals).get i = some v := by
          rw [ProofKit.Locals.get_append]
          change (after.params ++ after.locals)[i]? = some v
          rw [frame, List.getElem?_set_self hi]
        apply Or.inl
        simp only [exec, execOne.eq_def, hv, set, read]
        rw [← hv, ← stack]
      · simp only [List.length_append] at hi
        have miss : s.set? i v = none := by
          simp only [Locals.set?, ite_eq_right hi, ite_eq_right (show ¬ i < s.params.length by omega)]
        simp only [exec, execOne.eq_def, hv, miss]
        exact .inr ⟨_, _, rfl, rfl⟩

def locals : Rule
  | .localSet i, .localGet j :: tail =>
    if h : i = j then ⟨.localTee i :: tail, by subst j; exact forward i tail⟩
    else ⟨_, SameCode.refl _⟩
  | _, _ => ⟨_, SameCode.refl _⟩

end LeanExe.Optimization.Shorten
