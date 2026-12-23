module

public import DirectX86.SymbolicPath

/-! Delimit branches exactly as in Wasm. A loop restart keeps its input
arity. Exiting a block or loop keeps its result arity. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Runtime.Structured

variable {n : Nat} {α : Type} {a : Fin n → UInt64}
  {m : Module} {fuel : Nat} {st : Store α} {env : HostEnv α}
  {step : Step n} (ih : Correct a m st env fuel step)
  (s : State n) (pa ra : Nat) (p : Program) (ps rs : List ValueType)

include ih

theorem scope_ok :
    Sound a st (scope step s pa ra p)
      (execOne (fuel+1) m st (s.eval a) (.block pa ra p ps rs) env) := by
  intro k gas t h
  unfold scope at h
  obtain ⟨e, l, u, run, next, eq⟩ := seq_ok ih p s _ gas t h
  refine ⟨e.leave ra (s.stack.drop pa), l, u, ?_, next, eq⟩
  rw [execOne.eq_def]
  simp only [run]
  cases e with
  | branch j v =>
    cases j <;> simp [Exit.eval, Exit.leave, State.join, State.eval, List.map_take, List.map_drop]
  | _ => simp [Exit.eval, Exit.leave, State.join, State.eval, List.map_take, List.map_drop]

theorem loop_ok :
    Sound a st (repeatBody step s pa ra p ps rs)
      (execOne (fuel+1) m st (s.eval a) (.loop pa ra p ps rs) env) := by
  intro k gas t h
  unfold repeatBody at h
  obtain ⟨e, l, u, run, next, eq⟩ := seq_ok ih p s _ gas t h
  rw [execOne.eq_def]
  simp only [run]
  cases e with
  | next v =>
    refine ⟨.next (v.join ra (s.stack.drop pa)), l, u, ?_, next, eq⟩
    simp [Exit.eval, State.join, State.eval, List.map_take, List.map_drop]
  | done vs => exact ⟨.done vs, l, u, rfl, next, eq⟩
  | branch j v =>
    cases j with
    | succ i => exact ⟨.branch i v, l, u, rfl, next, eq⟩
    | zero =>
      obtain ⟨out, left, w, restart, cont, val⟩ :=
        ih (v.join pa (s.stack.drop pa)) (.loop pa ra p ps rs) k l u next
      refine ⟨out, left, w, ?_, cont, eq.trans val⟩
      simpa only [Exit.eval, State.join, State.eval, List.map_append, List.map_take, List.map_drop]
        using restart

theorem if_ok (x : Tree n) (vs : List (Sym n)) (yes no : Program) :
    Sound a st (fork x (scope step {s with stack := vs} pa ra yes)
      (scope step {s with stack := vs} pa ra no))
      (execOne (fuel+1) m st (({s with stack := .bit x :: vs} : State n).eval a)
        (.iff pa ra yes no ps rs) env) := by
  have h := sound_fork (x := x) (scope_ok ih {s with stack := vs} pa ra yes ps rs)
    (scope_ok ih {s with stack := vs} pa ra no ps rs)
  cases flag : test a x <;>
    simpa [execOne.eq_def, State.eval, Sym.eval, flag, show (1 : UInt32) ≠ 0 by decide] using h

#print axioms scope_ok
#print axioms loop_ok
#print axioms if_ok

end LeanExe.X86.Runtime.Structured
