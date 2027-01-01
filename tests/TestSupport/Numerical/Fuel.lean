module

public import LeanExe.Pipeline.Aborts
public import Mathlib.Data.Nat.Find

@[expose] public section

open Wasm

namespace Performance.Fuel

variable {σ : Type} {env : HostEnv σ} {m : Module} {idx : Nat} {s : Store σ}
  {args : List Value} {post : Store σ → List Value → Prop} {aborts : Bool}

def finished : Result σ → Bool
  | .OutOfFuel => false
  | _ => true

def Allowed (aborts : Bool) (post : Store σ → List Value → Prop) (r : Result σ) : Prop :=
  (∃ vs st, r = .Success vs st ∧ post st vs) ∨ Trapped aborts r

theorem enough (h : Runs aborts env m idx s args post) :
    ∃ n, finished (run n m idx s args env) = true := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  rcases h n le_rfl with ⟨_, _, ok, _⟩ | trap
  · rw [ok]; rfl
  · cases aborts
    · exact False.elim trap
    · obtain ⟨_, trapped⟩ := trap
      rw [trapped]; rfl

/-- The least sufficient fuel for this call, including its initial store. -/
def required (h : Runs aborts env m idx s args post) : Nat :=
  Nat.find (enough h)

theorem exact_limit (h : Runs aborts env m idx s args post) (n : Nat) :
    required h ≤ n ↔ run n m idx s args env ≠ .OutOfFuel := by
  constructor
  · intro ge
    have found : finished (run (required h) m idx s args env) = true := Nat.find_spec (enough h)
    have done : run (required h) m idx s args env ≠ .OutOfFuel := by
      intro no
      rw [no] at found
      contradiction
    rw [run_fuel_mono ge done]
    exact done
  · intro done
    apply Nat.find_min' (enough h)
    cases e : run n m idx s args env <;> first | rfl | contradiction

theorem allowed (h : Runs aborts env m idx s args post) {n : Nat} (ge : required h ≤ n) :
    Allowed aborts post (run n m idx s args env) := by
  have done := (exact_limit h n).mp ge
  obtain ⟨k, hk⟩ := h
  have good := hk (max n k) (Nat.le_max_right _ _)
  rw [run_fuel_mono (Nat.le_max_left n k) done] at good
  exact good

variable {other : Module}

/-- One fuel budget for two implementations of the same specification. -/
theorem both (a : Runs aborts env m idx s args post) (b : Runs aborts env other idx s args post)
    {n : Nat} (ge : max (required a) (required b) ≤ n) :
    Allowed aborts post (run n m idx s args env) ∧ Allowed aborts post (run n other idx s args env) :=
  ⟨allowed a (max_le_iff.mp ge).1, allowed b (max_le_iff.mp ge).2⟩

#print axioms exact_limit
#print axioms both

end Performance.Fuel
