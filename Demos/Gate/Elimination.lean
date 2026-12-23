module

public import LeanExe.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Real recurrences used for both full and partial symmetric elimination. -/
namespace Demos.Gate.Model

/-- A symmetric function of two indices. -/
def Symm (A : ℕ → ℕ → ℝ) : Prop := ∀ i j, A i j = A j i

/-- The matrix after `k` steps of elimination: step `k` subtracts, from each entry `(i, j)` with
`i, j > k`, the entry `(i, k)` divided by the pivot times the entry `(j, k)`. -/
noncomputable def elimA (S : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => S
  | k + 1 => fun i j =>
    if k < i ∧ k < j then elimA S k i j - elimA S k i k / elimA S k k k * elimA S k j k
    else elimA S k i j

/-- The right-hand side after `k` steps of elimination. -/
noncomputable def elimR (S : ℕ → ℕ → ℝ) (ν : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => ν
  | k + 1 => fun i =>
    if k < i then elimR S ν k i - elimA S k i k / elimA S k k k * elimR S ν k k
    else elimR S ν k i

/-- The sum of `r_m² / p_m` over the first `k` steps. -/
noncomputable def quad (S : ℕ → ℕ → ℝ) (ν : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => quad S ν k + elimR S ν k k * elimR S ν k k / elimA S k k k

theorem symm_elimA {S : ℕ → ℕ → ℝ} (hS : Symm S) : ∀ k, Symm (elimA S k)
  | 0 => hS
  | k + 1 => fun i j => by
    have h := symm_elimA hS k
    simp only [elimA]
    by_cases hij : k < i ∧ k < j
    · rw [ite_eq_left hij, ite_eq_left ⟨hij.2, hij.1⟩, h i j]
      ring
    · rw [ite_eq_right hij, ite_eq_right (fun h' => hij ⟨h'.2, h'.1⟩), h i j]

theorem elimA_succ {S : ℕ → ℕ → ℝ} {k i j : ℕ} (hi : k < i) (hj : k < j) :
    elimA S (k + 1) i j = elimA S k i j - elimA S k i k / elimA S k k k * elimA S k j k := by
  simp only [elimA, ite_eq_left (And.intro hi hj)]

theorem elimR_succ {S : ℕ → ℕ → ℝ} {ν : ℕ → ℝ} {k i : ℕ} (hi : k < i) :
    elimR S ν (k + 1) i = elimR S ν k i - elimA S k i k / elimA S k k k * elimR S ν k k := by
  simp only [elimR, ite_eq_left hi]

end Demos.Gate.Model
