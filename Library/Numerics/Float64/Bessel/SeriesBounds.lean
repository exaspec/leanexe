module

public import Library.Numerics.Float64.Bessel.BesselOrderN
public import LeanExe.ProofKit.BesselConstants

@[expose] public section

/-!
Rational enclosures for the four power series defining the Bessel functions.
At x = 10 the series argument z = x² / 4 is 25, outside the unit interval
of the small-argument estimates. All four series have coefficients bounded
by (2k + 1) / k!². For |z| ≤ 25 this majorant decreases at least geometrically
from term 10 on, so twice its first omitted term bounds the whole tail.
-/

namespace Library.Numerics.Float64.Bessel.SeriesBounds

open LeanExe.ProofKit LeanExe.ProofKit.Bessel BesselConstants EntireSeries PolyBound PolyCalc
  TaylorRemainder

noncomputable def major (k : ℕ) : ℝ := (2 * k + 1) / (k.factorial : ℝ) ^ 2

theorem a0_le (k : ℕ) : |a0 k| ≤ major k := by
  rw [abs_a0, major]
  gcongr
  simp

theorem c0_le (k : ℕ) : |c0 k| ≤ major k := by
  rw [abs_c0, major]
  have h : (harmonic k : ℝ) ≤ k := by exact_mod_cast harmonic_le_self k
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

private theorem denom (k : ℕ) :
    (k.factorial : ℝ) ^ 2 ≤ (k.factorial : ℝ) * (k + 1).factorial := by
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ k)) (by positivity)

theorem a1_le (k : ℕ) : |a1 k| ≤ major k := by
  rw [abs_a1, major]
  exact div_le_div₀ (by positivity) (by simp) (by positivity) (denom k)

theorem c1_le (k : ℕ) : |c1 k| ≤ major k := by
  rw [abs_c1, major]
  have h : (harmonic k : ℝ) ≤ k := by exact_mod_cast harmonic_le_self k
  have h' : (harmonic (k + 1) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast harmonic_le_self (k + 1)
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) (denom k)

theorem major_step {k : ℕ} (hk : 10 ≤ k) : major (k + 1) * 25 ≤ major k * (1 / 2) := by
  unfold major
  rw [Nat.factorial_succ]
  push_cast
  have h : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hf := factorial_pos' k
  field_simp
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * k + 1 by positivity)
    (show (0 : ℝ) ≤ ((k : ℝ) + 1)^2 - 100 by nlinarith)]

def radius (z : ℚ) (n : ℕ) : ℚ :=
  (2 * n + 1) / (n.factorial : ℚ) ^ 2 * qabs z ^ n * 2

/-- The center is the exact rational evaluation of the truncated power series. -/
theorem series {a : ℕ → ℝ} (ha : Entire a) (hb : ∀ k, |a k| ≤ major k)
    (q : ℕ → ℚ) (hq : ∀ k, a k = q k) (z : ℚ) (hz : qabs z ≤ 25) (n : ℕ) (hn : 10 ≤ n) :
    Encl (psum a z) (evalQ ((List.range n).map q) z) (radius z n) := by
  have hz' : |(z : ℝ)| ≤ 25 := by rw [← qabs_cast]; exact_mod_cast hz
  have ht := (hasSum_nat_add_iff' (f := fun k => a k * (z : ℝ) ^ k) n).mpr
    (ha.summable z).hasSum
  have hg := hasSum_geometric_two.mul_left (major n * |(z : ℝ)| ^ n)
  have hm : ∀ k : ℕ, major (k + n) * |(z : ℝ)| ^ (k + n) ≤
      major n * |(z : ℝ)| ^ n * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + n = k + n + 1 by omega, pow_succ, pow_succ]
      have hm : 0 ≤ major (k + n + 1) := by unfold major; positivity
      calc
        _ = major (k + n + 1) * |(z : ℝ)| * |(z : ℝ)| ^ (k + n) := by ring
        _ ≤ major (k + n + 1) * 25 * |(z : ℝ)| ^ (k + n) := by gcongr
        _ ≤ major (k + n) * (1 / 2) * |(z : ℝ)| ^ (k + n) :=
          mul_le_mul_of_nonneg_right (major_step (by omega)) (by positivity)
        _ = major (k + n) * |(z : ℝ)| ^ (k + n) * (1 / 2) := by ring
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (by norm_num)
  have htail := ht.norm_le_of_bounded hg (fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_right (hb _) (by positivity)).trans (hm k))
  rw [Real.norm_eq_abs] at htail
  unfold Encl psum radius
  rw [evalQ_cast, eval_map_range]
  simp only [← hq]
  push_cast [qabs_cast]
  exact htail

#print axioms series

end Library.Numerics.Float64.Bessel.SeriesBounds
