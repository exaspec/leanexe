module

public import DirectX86.SymbolicScope

/-! The callee receives the argument prefix in reverse order. It may
overwrite parameters, use private locals and exit through an outer
branch. Only the declared results replace the caller's operands. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Runtime.Structured

variable {n : Nat} {α : Type} {a : Fin n → UInt64}
  {m : Module} {fuel : Nat} {st : Store α} {env : HostEnv α}
  {step : Step n} (ih : Correct a m st env fuel step)
  (empty : m.imports = []) {i : Nat} {f : Function} (lookup : m.funcs[i]? = some f)

include ih empty lookup

theorem invoke_ok (s : State n) {k : Resume n} {gas : Nat} {t : Tree n}
    (h : invoke step f s k gas = some t) :
    ∃ vs left u, Wasm.run fuel m i st (s.stack.map (Sym.eval a)) env =
        .Success (vs.map (Sym.eval a)) st ∧
      k (.next {s with stack := vs}) left = some u ∧ value a t = value a u := by
  unfold invoke at h
  obtain ⟨ls, init, h⟩ := Option.bind_eq_some_iff.mp h
  let b : State n := ⟨(s.stack.take f.numParams).reverse, ls, []⟩
  obtain ⟨e, l, u, run, next, eq⟩ := seq_ok ih f.body b _ gas t h
  obtain ⟨vs, results, cont⟩ := Option.bind_eq_some_iff.mp next
  refine ⟨vs.take f.results.length ++ s.stack.drop f.numParams, l, u, ?_, cont, eq⟩
  have start : b.eval a =
      f.toLocals (((s.stack.map (Sym.eval a)).take f.numParams).reverse) := by
    simp only [b, State.eval, List.map_reverse, List.map_take, zeros_eval a init, List.map_nil,
      Function.toLocals]
  rw [start] at run
  simp only [Wasm.run, empty, List.getElem?_nil, List.length_nil, Nat.sub_zero, lookup, run]
  cases e with
  | branch j v =>
    cases j <;> cases results <;>
      simp [Exit.eval, State.eval, List.map_append, List.map_take, List.map_drop]
  | _ => cases results <;> simp [Exit.eval, State.eval, List.map_append, List.map_take, List.map_drop]

theorem call_ok (s : State n) :
    Sound a st (invoke step f s) (execOne (fuel+1) m st (s.eval a) (.call i) env) := by
  intro k gas t h
  obtain ⟨vs, left, u, run, cont, eq⟩ := invoke_ok ih empty lookup s h
  refine ⟨.next {s with stack := vs}, left, u, ?_, cont, eq⟩
  simp only [execOne.eq_def, State.eval, run, Exit.eval]

#print axioms invoke_ok
#print axioms call_ok

end LeanExe.X86.Runtime.Structured
