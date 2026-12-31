module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Library.Numerics.Fourier.Fft.MixedExact

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open Finset
open scoped ComplexConjugate

namespace Exact

noncomputable def inverseTransform (n : ℕ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  dftRing (conj (root n 1)) n x k / n

theorem inverse_formula (n : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    inverseTransform n x k = (∑ j ∈ range n,
      x j * Complex.exp (2 * Real.pi * Complex.I * j * k / n)) / n := by
  rw [inverseTransform, dftRing]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow, root_pow, root, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast, neg_mul, mul_neg, neg_neg, Nat.cast_mul, ← mul_assoc]

theorem root_order {n : ℕ} (hn : 0 < n) : orderOf (root n 1) = n := by
  rw [root, Nat.cast_one, mul_one, neg_mul, neg_mul, neg_div, Complex.exp_neg]
  exact (Complex.isPrimitiveRoot_exp n hn.ne').inv.eq_orderOf.symm

theorem inverse_forward {n : ℕ} (x : ℕ → ℂ) {k : ℕ} (hk : k < n) :
    inverseTransform n (transform n x) k = x k := by
  have hn : 0 < n := by omega
  have u : root n 1 * conj (root n 1) = 1 := by
    rw [mul_comm, Complex.conj_mul', root_norm, Complex.ofReal_one, one_pow]
  have he : transform n x = dftRing (root n 1) n x := funext (transform_eq_ring _ _)
  rw [inverseTransform, he, dftRing_inversion_of_order (root_order hn) u x hk,
    mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]

theorem forward_inverse {n : ℕ} (x : ℕ → ℂ) {k : ℕ} (hk : k < n) :
    transform n (inverseTransform n x) k = x k := by
  have hn : 0 < n := by omega
  have u : conj (root n 1) * root n 1 = 1 := by
    rw [Complex.conj_mul', root_norm, Complex.ofReal_one, one_pow]
  have ord : orderOf (conj (root n 1)) = n := by
    rw [← inv_eq_of_mul_eq_one_left u]
    exact ((IsPrimitiveRoot.iff_orderOf.mpr (root_order hn)).inv.eq_orderOf).symm
  rw [transform_eq_ring]
  unfold inverseTransform
  rw [dftRing_div, dftRing_inversion_of_order ord u x hk,
    mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]

def reflected (n k : ℕ) := if k = 0 then 0 else n - k

theorem reflected_lt {n k : ℕ} (hk : k < n) : reflected n k < n := by
  unfold reflected
  split <;> omega

theorem inverse_reflected {n : ℕ} (x : ℕ → ℂ) {k : ℕ} (hk : k < n) :
    inverseTransform n x k = transform n x (reflected n k) / n := by
  rw [inverseTransform, transform_eq_ring, dftRing, dftRing]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm j k, mul_comm j (reflected n k), pow_mul, pow_mul]
  have he : conj (root n 1) ^ k = root n 1 ^ reflected n k := by
    unfold reflected
    split
    · subst k; simp
    · rw [← map_pow, root_pow, root_pow, ← root_reverse (by omega) hk.le, starRingEnd_self_apply]
  rw [he]

theorem inverse_diff (n : ℕ) (x y : ℕ → ℂ) (k : ℕ) :
    ‖inverseTransform n x k - inverseTransform n y k‖ ≤ (∑ j ∈ range n, ‖x j - y j‖) / n := by
  rw [inverseTransform, inverseTransform, ← sub_div, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (transform_diff (by rw [Complex.norm_conj, root_norm]) _ _ _ _) (by positivity)

#print axioms forward_inverse
#print axioms inverse_forward
#print axioms inverse_reflected
#print axioms inverse_diff

end Exact

end Library.Numerics.Fourier.Fft
