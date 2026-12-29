module

public import TestSupport.Translation

@[expose] public section

open Wasm LeanExe.Optimization

namespace Translation

private theorem mulEq (x a k : UInt64) (h : a.toNat = 2 ^ (k.toNat % 64) + 1) :
    x * a = (x <<< (k % 64)) + x := by
  rw [← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_shiftLeft,
    Nat.shiftLeft_eq, h, Nat.mul_add, Nat.mul_one]
  simp

def factor (block : Bool) (a : UInt64) : Instruction :=
  if block then Specialize.one [.constI64 a] else .constI64 a

theorem scaled (m : Module) (block : Bool) (x : Nat) (a k : UInt64)
    (h : a.toNat = 2 ^ (k.toNat % 64) + 1) (tail : Program) :
    Context.Same m (.localGet x :: factor block a :: .mulI64 :: tail)
      (.localGet x :: factor block k :: .shlI64 :: .localGet x :: .addI64 :: tail) := by
  intro fuel σ st s env
  cases fuel with
  | zero => simp only [exec, execOne.eq_def]; exact .inl rfl
  | succ f =>
    cases hx : s.get x with
    | none => simp only [exec, execOne.eq_def, hx]; exact .inl rfl
    | some v =>
      cases block <;> cases f <;> cases v <;>
        simp only [factor, Bool.false_eq_true, ↓reduceIte, Specialize.one, exec,
          execOne.eq_def, List.take_succ_cons, List.take_zero, List.drop_zero,
          List.cons_append, List.nil_append, Stable.get_stack, hx, mulEq _ _ _ h] <;>
        first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩

theorem called {m : Module} {id : Nat} {a k b : UInt64} {locals : List ValueType}
    {tid : Option Nat}
    (internal : m.imports[id]? = none)
    (callee : m.funcs[id - m.imports.length]? = some (IntegerCalls.direct a b locals tid))
    (h : a.toNat = 2 ^ (k.toNat % 64) + 1) (x : Nat) (tail : Program) :
    Context.Same m (.localGet x :: .call id :: tail)
      (.localGet x :: Specialize.one [.constI64 k] :: .shlI64 :: .localGet x ::
        .addI64 :: .constI64 b :: .addI64 :: tail) := by
  intro fuel σ st s env
  exact (IntegerCalls.inlineDirect internal callee x tail fuel st s env).trans
    (scaled m true x a k h (.constI64 b :: .addI64 :: tail) fuel st s env)

#print axioms scaled
#print axioms called
end Translation
