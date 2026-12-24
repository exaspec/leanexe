module

public import LeanExe.Base
public import Interpreter.Wasm.Semantics.Lemmas

@[expose] public section

/-! Local program rewrites preserve the interpreter's states and control
transfers. Only the diagnostic string for invalid Wasm may differ. In
particular, traps, exceptions, host effects and fuel exhaustion are exact. -/

namespace LeanExe.Optimization

open Wasm

variable {α : Type}

def StepEq (a b : Continuation α) : Prop :=
  a = b ∨ ∃ x y, a = .Invalid x ∧ b = .Invalid y

def ResultEq (a b : Result α) : Prop :=
  a = b ∨ ∃ x y, a = .Invalid x ∧ b = .Invalid y

theorem StepEq.trans {a b c : Continuation α} (ab : StepEq a b) (bc : StepEq b c) :
    StepEq a c := by
  rcases ab with rfl | ⟨x, y, rfl, rfl⟩
  · exact bc
  rcases bc with rfl | ⟨_, z, _, rfl⟩
  · exact .inr ⟨x, y, rfl, rfl⟩
  · exact .inr ⟨x, z, rfl, rfl⟩

theorem ResultEq.exact_of_valid {a b : Result α} (h : ResultEq a b)
    (ok : ∀ msg, a ≠ .Invalid msg) : a = b := by
  rcases h with eq | ⟨x, _, err, _⟩
  · exact eq
  · exact (ok x err).elim

def Sim (fuel : Nat) (m n : Module) (p q : Program) : Prop :=
  ∀ {σ : Type} (st : Store σ) (s : Locals) (env : HostEnv σ),
    StepEq (exec fuel m st s p env) (exec fuel n st s q env)

def SimOne (fuel : Nat) (m n : Module) (i j : Instruction) : Prop :=
  ∀ {σ : Type} (st : Store σ) (s : Locals) (env : HostEnv σ),
    StepEq (execOne fuel m st s i env) (execOne fuel n st s j env)

variable {fuel : Nat} {m n : Module} {p q r t : Program} {i j : Instruction}

theorem Sim.cons (a : SimOne fuel m n i j) (b : Sim fuel m n p q) :
    Sim fuel m n (i :: p) (j :: q) := by
  intro σ st s env
  simp only [exec]
  rcases a st s env with eq | ⟨x, y, e, e'⟩
  · rw [eq]
    cases execOne fuel n st s j env with
    | Fallthrough state after => exact b state after env
    | _ => exact .inl rfl
  · rw [e, e']
    exact .inr ⟨x, y, rfl, rfl⟩

theorem Sim.block (h : Sim fuel m n p q) (a b : Nat) (pt rt : List ValueType) :
    SimOne (fuel + 1) m n (.block a b p pt rt) (.block a b q pt rt) := by
  intro σ st s env
  simp only [execOne.eq_def]
  rcases h st s env with eq | ⟨x, y, e, e'⟩
  · rw [eq]; exact .inl rfl
  · rw [e, e']; exact .inr ⟨x, y, rfl, rfl⟩

theorem Sim.iff (yes : Sim fuel m n p q) (no : Sim fuel m n r t)
    (a b : Nat) (pt rt : List ValueType) :
    SimOne (fuel + 1) m n (.iff a b p r pt rt) (.iff a b q t pt rt) := by
  intro σ st s env
  simp only [execOne.eq_def]
  split
  next _ cond vs _ =>
    have h : Sim fuel m n (if cond ≠ 0 then p else r) (if cond ≠ 0 then q else t) := by
      split
      · exact yes
      · exact no
    rcases h st { s with values := vs } env with eq | ⟨x, y, e, e'⟩
    · rw [eq]; exact .inl rfl
    · rw [e, e']; exact .inr ⟨x, y, rfl, rfl⟩
  next => exact .inl rfl

theorem Sim.loop (h : Sim fuel m n p q) (a b : Nat) (pt rt : List ValueType)
    (again : SimOne fuel m n (.loop a b p pt rt) (.loop a b q pt rt)) :
    SimOne (fuel + 1) m n (.loop a b p pt rt) (.loop a b q pt rt) := by
  intro σ st s env
  rw [execOne_loop_succ fuel m st s env a b p pt rt, execOne_loop_succ fuel n st s env a b q pt rt]
  rcases h st s env with eq | ⟨x, y, e, e'⟩
  · rw [eq]
    cases exec fuel n st s q env with
    | Break k st' s' =>
      cases k with
      | zero => exact again st' _ env
      | succ _ => exact .inl rfl
    | _ => exact .inl rfl
  · rw [e, e']; exact .inr ⟨x, y, rfl, rfl⟩

theorem SimOne.zero (m n : Module) (i j : Instruction) : SimOne 0 m n i j := by
  intro σ st s env
  simp only [execOne.eq_def]
  exact .inl rfl

/-- A local equivalence works inside any function and at any stack height. -/
def SameCode (p q : Program) : Prop := ∀ fuel m, Sim fuel m m p q

theorem SameCode.refl (p : Program) : SameCode p p :=
  fun _ _ _ _ _ _ => .inl rfl

theorem SameCode.trans (h : SameCode p q) (k : SameCode q r) : SameCode p r :=
  fun f m _ st s env => (h f m st s env).trans (k f m st s env)

end LeanExe.Optimization
