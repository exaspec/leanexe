module

public import Library.Numerics.Fourier.Fft.Join

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Packed

open Library.Numerics.Float64.Trig (invPi halfPi)

theorem reflected_sum (n : ℕ) (h : ℕ → ℂ) :
    ∑ k ∈ range n, (‖h k‖ + ‖h (n-k)‖) ≤ 2 * ∑ k ∈ range (n+1), ‖h k‖ := by
  rw [sum_add_distrib, two_mul]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun _ _ _ => norm_nonneg _)) ?_
  have inj : Set.InjOn (fun k => n-k) (range n : Finset ℕ) := by
    intro i hi j hj eq
    simp only [mem_coe, mem_range] at hi hj
    dsimp only at eq
    omega
  rw [← sum_image (f := fun k => ‖h k‖) inj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
  intro i hi
  obtain ⟨k, _, rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (by omega)

noncomputable def rejoinError (m : ℕ) (M E : ℝ) : ℝ :=
  100 * M / 2^53 + 2^m * (3*E + 1 / 2^1071)

/-- Each input bin occurs at most twice.  The contribution from floating-point
rounding scales with the sum of bin magnitudes. -/
theorem rejoin_total {z : Array Float} {m : ℕ} {h : ℕ → ℂ} {M E : ℝ}
    (hm : m < 28) (hw : ∀ k ≤ 2^m, ApproxAt z k (h k) E)
    (mass : ∑ k ∈ range (2^m+1), ‖h k‖ ≤ M) (limit : M ≤ 2^1000) (err : E ≤ 2^997)
    {n : UInt64} (hn : n.toNat = 2^m) :
    Total (rejoin invPi halfPi z n) (2^m) (Exact.repack m h) (2*M) (rejoinError m M E) := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have small : n.toNat < 2^63 := by omega
  have bound (i : ℕ) (hi : i ≤ 2^m) : ‖h i‖ ≤ M :=
    (single_le_sum (f := fun j => ‖h j‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hi))).trans mass
  let d (k : ℕ) := ‖h k‖ + ‖h (2^m-k)‖
  have total : ∑ k ∈ range (2^m), d k ≤ 2*M :=
    (reflected_sum _ _).trans (by gcongr)
  apply Total.of_points (d := fun k => (50 / 2^53) * d k + (3*E + 1 / 2^1071))
    ((pairs small _).1.trans (by rw [hn]))
  · intro k hk
    have a := hw k hk.le
    have b := hw (2^m-k) (Nat.sub_le _ _)
    have p := rejoin_point (h := h) (M := max ‖h k‖ ‖h (2^m-k)‖) hm hk a b
      (le_max_left _ _) (le_max_right _ _) (max_le ((bound k hk.le).trans limit)
        ((bound _ (Nat.sub_le _ _)).trans limit)) err hn
    apply p.mono
    have v : max ‖h k‖ ‖h (2^m-k)‖ ≤ d k :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact (joinError_le ((norm_nonneg _).trans (le_max_left _ _))
      ((norm_nonneg _).trans a.error)).trans (by linarith)
  · exact (sum_le_sum fun k _ => repack_norm m k h).trans total
  · rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    push_cast
    unfold rejoinError
    linarith

#print axioms rejoin_total

end Packed

end Library.Numerics.Fourier.Fft
