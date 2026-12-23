module

public import DirectX86.SymbolicBasic

/-! The continuation selected at translation time agrees with the path
through the Wasm interpreter at every instantiation of the arguments.
The remaining work allowance is unrelated to the interpreter's fuel. -/

@[expose] public section

open Wasm X86.Demo
namespace LeanExe.X86.Runtime.Structured

variable {n : Nat} {α : Type} {a : Fin n → UInt64}
  {m : Module} {fuel : Nat} {st : Store α} {env : HostEnv α}

def Sound (a : Fin n → UInt64) (st : Store α) (plan : Plan n) (r : Continuation α) : Prop :=
  ∀ k gas t, plan k gas = some t →
    ∃ e left u, r = Exit.eval a st e ∧ k e left = some u ∧ value a t = value a u

theorem sound_send (a : Fin n → UInt64) (st : Store α) (e : Exit n) :
    Sound a st (send e) (e.eval a st) := by
  intro k gas t h
  exact ⟨e, gas, t, rfl, h, rfl⟩

theorem sound_fork {x : Tree n} {yes no : Plan n} {r s : Continuation α}
    (hy : Sound a st yes r) (hn : Sound a st no s) :
    Sound a st (fork x yes no) (if test a x then r else s) := by
  intro k gas t h
  unfold fork at h
  split at h
  · rename_i c
    have eq : test a (.const c) = c.toBitVec.msb := rfl
    rw [eq]
    split at h
    · rename_i pos
      rw [ite_eq_left pos]
      exact hy _ _ _ h
    · rename_i neg
      rw [ite_eq_right neg]
      exact hn _ _ _ h
  · obtain ⟨y, py, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, pz, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    split
    · rename_i pos
      obtain ⟨e, l, u, run, jump, eq⟩ := hy _ _ _ py
      refine ⟨e, l, u, run, jump, ?_⟩
      unfold test at pos
      simp only [value, Tree.close, Expr.eval, ite_eq_left pos]
      exact eq
    · rename_i neg
      obtain ⟨e, l, u, run, jump, eq⟩ := hn _ _ _ pz
      refine ⟨e, l, u, run, jump, ?_⟩
      unfold test at neg
      simp only [value, Tree.close, Expr.eval, ite_eq_right neg]
      exact eq

def Correct (a : Fin n → UInt64) (m : Module) (st : Store α) (env : HostEnv α) (fuel : Nat)
    (step : Step n) : Prop :=
  ∀ s i, Sound a st (step s i) (execOne fuel m st (s.eval a) i env)

variable {step : Step n}

theorem seq_ok (ih : Correct a m st env fuel step) (p : Program) (s : State n) :
    Sound a st (seq step p s) (exec fuel m st (s.eval a) p env) := by
  induction p generalizing s with
  | nil =>
    rw [exec, seq]
    exact sound_send a st (.next s)
  | cons i p rest =>
    intro k gas t h
    rw [seq] at h
    obtain ⟨e, l, u, run, next, eq⟩ := ih s i _ gas t h
    rw [exec, run]
    cases e with
    | next v =>
      obtain ⟨e, left, w, done, cont, val⟩ := rest v k l u next
      exact ⟨e, left, w, done, cont, eq.trans val⟩
    | branch j v => exact ⟨.branch j v, l, u, rfl, next, eq⟩
    | done vs => exact ⟨.done vs, l, u, rfl, next, eq⟩

#print axioms sound_fork
#print axioms seq_ok

end LeanExe.X86.Runtime.Structured
