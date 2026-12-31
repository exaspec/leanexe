module

public import Library.Numerics.Fourier.Fft.Product

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

/-- A left-to-right sum of complex pairs.  Each input has its own size and error bounds. -/
@[inline] def accumulate (n : UInt64) (term : UInt64 → Float × Float) : Float × Float :=
  LeanExe.loop n (0.0, 0.0) fun j s =>
    let v := term j
    (s.1 + v.1, s.2 + v.2)

noncomputable def sumError (r : ℕ) (M E : ℝ) :=
  E + r * (3 / 2 ^ 53 * (M + E))

theorem accumulate_approx (n : ℕ) (hn : n ≤ 2 ^ 28)
    (term : UInt64 → Float × Float) (x : ℕ → ℂ) (a e : ℕ → ℝ)
    (mass : ∀ j < n, ‖x j‖ ≤ a j)
    (err : ∀ j < n, PairApprox (term (UInt64.ofNat j)) (x j) (e j))
    {M E : ℝ} (size : ∑ j ∈ range n, a j ≤ M) (error : ∑ j ∈ range n, e j ≤ E)
    (safe : M + E ≤ 2 ^ 1001) :
    PairApprox (accumulate (UInt64.ofNat n) term) (∑ j ∈ range n, x j) (sumError n M E) := by
  let A := fun r => ∑ j ∈ range r, a j
  let D := fun r => ∑ j ∈ range r, e j
  have posA (j : ℕ) (hj : j ∈ range n) := (norm_nonneg _).trans (mass j (mem_range.mp hj))
  have posD (j : ℕ) (hj : j ∈ range n) := (norm_nonneg _).trans (err j (mem_range.mp hj)).2.2
  have nn : 0 ≤ M + E := add_nonneg ((sum_nonneg posA).trans size) ((sum_nonneg posD).trans error)
  let d := 3 / 2 ^ 53 * (M + E)
  let P := fun (r : ℕ) (p : Float × Float) =>
    PairApprox p (∑ j ∈ range r, x j) (D r + r * d)
  have init : P 0 (0.0, 0.0) := by simpa [P, D] using PairApprox.zero
  have next : ∀ j p, j < n → P j p →
      P (j+1) (p.1 + (term (UInt64.ofNat j)).1, p.2 + (term (UInt64.ofNat j)).2) := by
    intro j p hj h
    have ha : A j + a j ≤ M := by
      rw [show A j + a j = A (j+1) from (sum_range_succ _ _).symm]
      exact (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i hi _ => posA i hi)).trans size
    have he : D j + e j ≤ E := by
      rw [show D j + e j = D (j+1) from (sum_range_succ _ _).symm]
      exact (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i hi _ => posD i hi)).trans error
    have hj' : (j : ℝ) ≤ 2 ^ 28 := by exact_mod_cast (hj.le.trans hn)
    have hrd : j * d ≤ (M + E) / 2 := by
      unfold d
      linarith [mul_le_mul_of_nonneg_right hj' nn]
    have hx : ‖∑ i ∈ range j, x i‖ ≤ A j :=
      (norm_sum_le _ _).trans (sum_le_sum fun i hi => mass i ((mem_range.mp hi).trans hj))
    have hsum := PairApprox.add h (err j hj) hx (mass j hj) (by linarith)
    unfold P
    rw [sum_range_succ, show D (j+1) = D j + e j from sum_range_succ _ _, Nat.cast_succ]
    apply hsum.mono
    rw [add_mul, one_mul]
    have hd : 2 * ((A j + (D j + j * d) + (a j + e j)) / 2 ^ 53) ≤ d := by
      dsimp only [d] at *
      linarith
    linarith
  have h : P n (accumulate (UInt64.ofNat n) term) := by
    have t : (UInt64.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
    have p : P (UInt64.ofNat n).toNat (accumulate (UInt64.ofNat n) term) :=
      loop_induction P init (by rw [t]; exact next)
    rw [t] at p
    exact p
  exact h.mono (add_le_add_left error _)

#print axioms accumulate_approx

end Library.Numerics.Fourier.Fft
