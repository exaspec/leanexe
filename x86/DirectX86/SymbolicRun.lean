module

public import DirectX86.SymbolicCall
public import DirectX86.Simulation

/-! One induction covers all nesting of function calls, blocks, branches,
conditionals, and loop restarts. The independent work budget is erased
from the conclusion. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Runtime.Structured

variable {n : Nat} {α : Type} {a : Fin n → UInt64}
  {m : Module} {fuel : Nat} {st : Store α} {env : HostEnv α} {step : Step n}

theorem dispatch_ok (empty : m.imports = []) (ih : Correct a m st env fuel step) :
    Correct a m st env (fuel+1) (dispatch m step) := by
  intro s i
  unfold dispatch
  split
  · exact scope_ok ih _ _ _ _ _ _
  · exact loop_ok ih _ _ _ _ _ _
  · split
    · rename_i x vs hs
      have frame : s.eval a = ({s with stack := .bit x :: vs} : State n).eval a := by rw [← hs]
      rw [frame]
      exact if_ok ih s _ _ _ _ x vs _ _
    · intro _ _ _ h; contradiction
  · rw [execOne.eq_def]
    exact sound_send a st _
  · split
    · rename_i j _ x vs hs
      have h := sound_fork (x := x)
        (sound_send a st (.branch j {s with stack := vs}))
        (sound_send a st (.next {s with stack := vs}))
      cases flag : test a x <;>
        simpa [execOne.eq_def, State.eval, hs, Sym.eval, Exit.eval, flag] using h
    · intro _ _ _ h; contradiction
  · rw [execOne.eq_def]
    exact sound_send a st _
  · split
    · rename_i f lookup
      exact call_ok ih empty lookup s
    · intro _ _ _ h; contradiction
  · split
    · rename_i x b v vs hs
      have h := sound_fork (x := x)
        (sound_send a st (.next {s with stack := v :: vs}))
        (sound_send a st (.next {s with stack := b :: vs}))
      cases flag : test a x <;>
        simpa [execOne.eq_def, State.eval, hs, Sym.eval, Exit.eval, flag,
          show (1 : UInt32) ≠ 0 by decide] using h
    · intro _ _ _ h; contradiction
  · intro k gas t h
    obtain ⟨u, ok, next⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨.next u, gas, t, basic_ok a m fuel st env ok, next, rfl⟩

theorem translate_ok (empty : m.imports = []) (depth extra : Nat) :
    Correct a m st env (extra + depth) (translate m depth) := by
  induction depth with
  | zero => intro _ _ _ _ _ h; contradiction
  | succ d ih =>
    intro s i k gas t h
    cases gas with
    | zero => contradiction
    | succ l => exact dispatch_ok empty ih s i k l t h

theorem lower_ok {idx : Nat} {t : Tree n} (ok : lower m idx n = some t)
    (args : Fin n → UInt64) (extra : Nat) (st : Store α) (env : HostEnv α) :
    Wasm.run (extra+64) m idx st (params args).reverse env =
      .Success [.i64 (value args t)] st := by
  unfold lower at ok
  obtain ⟨f, lookup, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i sig
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u, built, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have correct : Correct args m st env (extra+64) (translate m 64) :=
    translate_ok sig.1 64 extra
  obtain ⟨vs, l, w, run, cont, val⟩ := invoke_ok correct sig.1 lookup (entry n) built
  have shape : vs = [.word w] := by
    simp only [finish, Exit.result, bind, Option.bind] at cont
    split at cont <;> cases cont
    rfl
  have start : (entry n).stack.map (Sym.eval args) = (params args).reverse := by
    simp [entry, params, List.map_reverse, List.map_ofFn, Function.comp_def, Sym.eval, value,
      Tree.close, X86.Demo.Expr.eval]
  rw [start, shape] at run
  rw [run, val]
  rfl

#print axioms dispatch_ok
#print axioms translate_ok
#print axioms lower_ok

end LeanExe.X86.Runtime.Structured
