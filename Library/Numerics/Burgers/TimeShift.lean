module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The two corrections in tests/burgers/compare.py over the reals. A row is one
sine or cosine coefficient as a polynomial in time, in ascending powers.
We allow arbitrary rounded rows. Bounds on their coefficient errors and on
their jumps at joins suffice, independently of how they were computed.
-/

namespace Library.Numerics.Burgers.TimeShift

open Finset

noncomputable section

def eval (n : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑ i ∈ range n, c i * t ^ i

def shift (n : ℕ) (c : ℕ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range n, c j * j.choose i * a ^ (j - i)

theorem eval_shift (n : ℕ) (c : ℕ → ℝ) (a s : ℝ) :
    eval n (shift n c a) s = eval n c (a + s) := by
  simp only [eval, shift, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [add_comm a s, add_pow, mul_sum]
  have hsub : range (j + 1) ⊆ range n := range_mono (mem_range.mp hj)
  rw [← sum_subset hsub (f := fun i => c j * (j.choose i : ℝ) * a ^ (j - i) * s ^ i)
    (by
      intro i _ hi
      have hij : j < i := Nat.lt_of_not_ge fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h))
      simp [Nat.choose_eq_zero_of_lt hij])]
  exact sum_congr rfl fun i _ => by ring

def displacement (n : ℕ) (original rounded : ℕ → ℝ) (a dt : ℝ) : ℝ :=
  ∑ i ∈ range n, |shift n original a i - rounded i| * dt ^ i

theorem row_bound (n : ℕ) (c r : ℕ → ℝ) (a : ℝ) {s dt : ℝ} (hs : 0 ≤ s) (hd : s ≤ dt) :
    |eval n c (a + s) - eval n r s| ≤ displacement n c r a dt := by
  rw [← eval_shift, eval, eval, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hs i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hd i) (abs_nonneg _)

def field (m n : ℕ) (basis : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ range m, eval n (c k) t * basis k

variable {m n : ℕ} {basis : ℕ → ℝ} {c r : ℕ → ℕ → ℝ}

theorem field_bound (hb : ∀ k ∈ range m, |basis k| ≤ 1) {t s : ℝ} (cost : ℕ → ℝ)
    (h : ∀ k ∈ range m, |eval n (c k) t - eval n (r k) s| ≤ cost k) :
    |field m n basis c t - field m n basis r s| ≤ ∑ k ∈ range m, cost k := by
  rw [field, field, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb k hk)).trans (h k hk)

theorem slab_bound (hb : ∀ k ∈ range m, |basis k| ≤ 1) (a : ℝ) {s dt : ℝ}
    (hs : 0 ≤ s) (hd : s ≤ dt) :
    |field m n basis c (a + s) - field m n basis r s| ≤
      ∑ k ∈ range m, displacement n (c k) (r k) a dt :=
  field_bound hb _ fun k _ => row_bound n (c k) (r k) a hs hd

theorem join_bound (hb : ∀ k ∈ range m, |basis k| ≤ 1) (hn : 0 < n) (dt : ℝ) :
    |field m n basis c dt - field m n basis r 0| ≤
      ∑ k ∈ range m, |eval n (c k) dt - r k 0| := by
  refine field_bound hb _ fun k _ => ?_
  have h0 : eval n (r k) 0 = r k 0 := by
    unfold eval
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
  rw [h0]

#print axioms eval_shift
#print axioms slab_bound
#print axioms join_bound

end

end Library.Numerics.Burgers.TimeShift
