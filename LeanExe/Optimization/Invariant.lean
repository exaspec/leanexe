module

public import LeanExe.Optimization.Stable

@[expose] public section

namespace LeanExe.Optimization

open Wasm

/-- A local rewrite with a fact about the current frame. -/
def Under (P : Locals → Prop) (p q : Program) : Prop :=
  ∀ (fuel : Nat) (m : Module) {σ : Type} (st : Store σ) (s : Locals) (env : HostEnv σ),
    P s → StepEq (exec fuel m st s p env) (exec fuel m st s q env)

namespace Under

variable {P : Locals → Prop} {p q : Program} {i : Instruction}

theorem cons (h : Under P p q)
    (keep : ∀ f m {σ : Type} (st : Store σ) s env st' s', P s →
      execOne f m st s i env = .Fallthrough st' s' → P s') :
    Under P (i :: p) (i :: q) := by
  intro f m σ st s env inv
  simp only [exec]
  cases e : execOne f m st s i env with
  | Fallthrough st' s' => exact h f m st' s' env (keep f m st s env st' s' inv e)
  | _ => exact .inl rfl

theorem atLoop (h : Under P p q)
    (keep : ∀ f m {σ : Type} (st : Store σ) s env st' s' vs, P s →
      exec f m st s p env = .Break 0 st' s' → P {s' with values := vs})
    (tail : Program) :
    Under P (.block 0 0 [.loop 0 0 p] :: tail) (.block 0 0 [.loop 0 0 q] :: tail) := by
  intro f m σ st s env inv
  have again : ∀ fuel (r : Store σ) t, P t →
      StepEq (execOne fuel m r t (.loop 0 0 p) env) (execOne fuel m r t (.loop 0 0 q) env) := by
    intro fuel
    induction fuel with
    | zero => intro r t _; exact SimOne.zero m m _ _ r t env
    | succ n ih =>
      intro r t ht
      rw [execOne_loop_succ, execOne_loop_succ n m r t env 0 0 q]
      rcases h n m r t env ht with same | ⟨x,y,e,e'⟩
      · rw [← same]
        cases e : exec n m r t p env with
        | Break k r' t' =>
          cases k with
          | zero => exact ih r' _ (keep n m r t env r' t' _ ht e)
          | succ => exact .inl rfl
        | _ => exact .inl rfl
      · rw [e,e']; exact .inr ⟨_, _, rfl, rfl⟩
  cases f with
  | zero => apply Or.inl; simp only [exec, execOne.eq_def]
  | succ n =>
    have rel := again n st s inv
    simp only [exec, execOne.eq_def (inst := .block 0 0 [.loop 0 0 p]),
      execOne.eq_def (inst := .block 0 0 [.loop 0 0 q])]
    rcases rel with same | ⟨x,y,e,e'⟩
    · rw [same]; exact .inl rfl
    · rw [e,e']; exact .inr ⟨_, _, rfl, rfl⟩

end Under

end LeanExe.Optimization
