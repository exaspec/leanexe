module

public import DirectX86.SourceEval

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {u v : ValueType}

theorem Checks.nop : Checks e (n+1) f .nop [] [] := by
  intro st l base p ok loc args
  rw [execOne.eq_def]
  exact .fall ok loc args (.single .nop)

theorem Checks.unreachable : Checks e (n+1) f .unreachable input output := by
  intro st l base p _ _ _
  rw [execOne.eq_def]
  exact .trap .unreachable (.single .unreachable)

theorem Checks.drop : Checks e (n+1) f .drop [u] [] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨v,eq,_⟩ := args.one
  change vs = _ at eq
  subst vs
  rw [execOne.eq_def]
  exact .fall ok loc Stack.empty (.single .drop)

theorem Checks.const (x : UInt32) : Checks e (n+1) f (.const x) [] [.i32] := by
  intro st l base p ok loc args
  rw [execOne.eq_def]
  exact .fall ok loc (by rw [← args.nil]; exact Stack.push trivial) (.single .const)

theorem Checks.constI64 (x : UInt64) : Checks e (n+1) f (.constI64 x) [] [.i64] := by
  intro st l base p ok loc args
  rw [execOne.eq_def]
  exact .fall ok loc (by rw [← args.nil]; exact Stack.push trivial) (.single .constI64)

theorem Checks.f32Const (x : UInt32) : Checks e (n+1) f (.f32Const x) [] [.f32] := by
  intro st l base p ok loc args
  rw [execOne.eq_def]
  exact .fall ok loc (by rw [← args.nil]; exact Stack.push trivial) (.single (.scalarFloat0 rfl))

theorem Checks.f64Const (x : UInt64) : Checks e (n+1) f (.f64Const x) [] [.f64] := by
  intro st l base p ok loc args
  rw [execOne.eq_def]
  exact .fall ok loc (by rw [← args.nil]; exact Stack.push trivial) (.single (.scalarFloat0 rfl))

end LeanExe.X86.Execution.Fuel
