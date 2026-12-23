module

public import DirectX86.SymbolicEval

@[expose] public section

open Wasm X86.Demo
namespace LeanExe.X86.Runtime.Structured

variable {n : Nat} {α : Type} (a : Fin n → UInt64)
  (m : Module) (fuel : Nat) (st : Store α) (env : HostEnv α)

theorem bit_false : Sym.eval a (.bit (.const 0)) = .i32 0 := by
  have z : test a (.const 0) = false := by
    change (0 : BitVec 64).msb = false
    decide +kernel
  simp [Sym.eval, z]

theorem bit_true : Sym.eval a (.bit (.const (-1))) = .i32 1 := by
  have z : test a (.const (-1)) = true := by
    change (-1 : BitVec 64).msb = true
    decide +kernel
  simp [Sym.eval, z]

theorem value_bin (op : BinOp) (x y : Tree n) :
    value a (binary op x y) = (op.eval (x.close a).eval (y.close a).eval).toUInt64 := by
  simp only [value, close_binary]

set_option maxHeartbeats 1000000 in
theorem basic_ok {s u : State n} {i : Instruction} (ok : basic s i = some u) :
    execOne (fuel+1) m st (s.eval a) i env = .Fallthrough st (u.eval a) := by
  unfold basic at ok
  split at ok <;> try contradiction
  · cases ok; rw [execOne.eq_def]
  · split at ok <;> cases ok
    rename_i v vs hs
    simp only [execOne.eq_def, State.eval, hs, List.map_cons]
  · obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [execOne.eq_def]
    simp only [get_eval, found, Option.map_some]
    rfl
  · split at ok <;> try contradiction
    rename_i v vs hs
    obtain ⟨r, wrote, rfl⟩ := Option.map_eq_some_iff.mp ok
    have stack : (s.eval a).values = v.eval a :: vs.map (Sym.eval a) := by
      simp [State.eval, hs]
    rw [execOne.eq_def]
    simp only [stack, put_eval a wrote]
    rfl
  · split at ok <;> try contradiction
    rename_i v vs hs
    have stack : (s.eval a).values = v.eval a :: vs.map (Sym.eval a) := by
      simp [State.eval, hs]
    rw [execOne.eq_def]
    simp only [stack, put_eval a ok]
  · cases ok
    simp [execOne.eq_def, State.eval, State.push, Sym.eval, value, Tree.close, Expr.eval]
  · split at ok <;> try split at ok
    all_goals try contradiction
    all_goals
      cases ok
      simp_all only [execOne.eq_def, State.eval, State.push, List.map_cons, bit_false, bit_true]
  all_goals
    try unfold arithmetic at ok
    try unfold compare at ok
    split at ok <;> try contradiction
    rename_i hs
    cases ok
    simp only [execOne.eq_def, State.eval, hs, List.map_cons, Sym.eval,
      test_less, test_equal, test_not, value_bin]
    try simp only [test_zero]
    try rfl
  all_goals
    rename_i x _
    cases hx : test a x <;> simp [value, test] at hx ⊢ <;> simp [Tree.close, Expr.eval, hx] <;> rfl

#print axioms basic_ok

end LeanExe.X86.Runtime.Structured
