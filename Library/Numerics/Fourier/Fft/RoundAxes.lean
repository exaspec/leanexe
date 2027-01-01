module

public import Library.Numerics.Fourier.Fft.Backward

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Rectangle

theorem fft2_norm {a b p q : ℕ} (xs : Array Float) (hp : p < 2 ^ a) (hq : q < 2 ^ b) :
    ‖Exact.fft2 a b (fun i => sig (blockOf xs (2 ^ b) i)) p q‖ ≤ volume a b xs :=
  (Exact.fft_norm _ _ _ hp).trans (sum_le_sum fun _ _ => Exact.fft_norm _ _ _ hq)

noncomputable def roundBound (a b : ℕ) (xs : Array Float) :=
  backwardBound a b (2 ^ (a+b) * volume a b xs)
    (2 ^ (a+b) * rectangleRadius a b (blockOf xs (2^b)))

theorem round_safe {a b : ℕ} {xs : Array Float} (ha : a ≤ 28) (hb : b ≤ 28)
    (small : 2 ^ (a+b) * volume a b xs ≤ 2 ^ 993) :
    volume a b xs ≤ 2 ^ 997 ∧ 2 ^ (a+b) * volume a b xs +
      2 ^ (a+b) * rectangleRadius a b (blockOf xs (2^b)) ≤ 2 ^ 996 := by
  have ha' : (a : ℝ) ≤ 28 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 28 := by exact_mod_cast hb
  have hp : (2 : ℝ) ^ (a+b) ≤ 2 ^ 56 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hq : (2 : ℝ) ^ a ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) ha
  let M := volume a b xs
  let D := b * (36 / 2 ^ 53) * M + 2 ^ (a+b) / 2 ^ 1072
  have pos : 0 ≤ M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have hD : D ≤ M + 1 := by
    unfold D
    linarith [mul_le_mul_of_nonneg_right hb' pos]
  have hE : rectangleRadius a b (blockOf xs (2^b)) ≤ 3*M + 3 := by
    change (a : ℝ) * (36 / 2 ^ 53) * (M+D) + 2 ^ a / 2 ^ 1072 + D ≤ _
    have h := mul_le_mul_of_nonneg_right
      (by linarith : (a : ℝ) * (36 / 2 ^ 53) ≤ 1) (show 0 ≤ M+D by unfold D; positivity)
    linarith
  have low := le_mul_of_one_le_left pos (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := a+b))
  change 2 ^ (a+b) * M ≤ 2 ^ 993 at small
  exact ⟨low.trans (small.trans (by norm_num)), by
    change 2 ^ (a+b) * M + _ ≤ _
    linarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 ^ (a+b))]⟩

theorem roundtrip {a b : ℕ} {xs : Array Float} (ha : a ≤ 28) (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a) (fin : ∀ y ∈ xs, Finite y.toBits)
    (small : 2 ^ (a+b) * volume a b xs ≤ 2 ^ 993) :
    let h := UInt64.ofNat (2^a)
    let w := UInt64.ofNat (2^b)
    let out := backward h w (both h w xs)
    out.size = xs.size ∧ ∀ i < 2 ^ a, ∀ j < 2 ^ b,
      ApproxAt (blockOf out (2 ^ b) i) j (sig (blockOf xs (2 ^ b) i) j) (roundBound a b xs) := by
  let y := both (UInt64.ofNat (2^a)) (UInt64.ofNat (2^b)) xs
  let M := volume a b xs
  let D := rectangleRadius a b (blockOf xs (2^b))
  let x := fun i => sig (blockOf xs (2^b) i)
  obtain ⟨initial, safe⟩ := round_safe ha hb small
  have sy : y.size = xs.size := complete xs ha hb sz fin initial
  have ne : y ≠ #[] := by
    intro h
    rw [h, Array.size_empty, sz] at sy
    exact (by positivity : 0 < 2 * 2 ^ b * 2 ^ a).ne sy
  have forward := (pass xs ha hb sz ne).2
  have row (i : ℕ) (hi : i < 2^a) :
      Total (blockOf y (2^b) i) (2^b) (Exact.fft2 a b x i) (2^b*M) (2^b*D) := by
    apply Total.of_points (d := fun _ => D) (blockOf_size _ _ _) (forward i hi)
    · apply le_trans (sum_le_sum fun _ hj => fft2_norm xs hi (mem_range.mp hj))
      simp [M]
    · simp
  have sum (z : ℝ) : ∑ _ ∈ range (2 ^ a), 2 ^ b * z ≤ 2 ^ (a+b) * z := by
    simp [pow_add, mul_assoc]
  have res := inverse_pass ha hb (sy.trans sz) row (sum M) (sum D) (.inl safe)
  refine ⟨res.1.trans sy, ?_⟩
  intro i hi j hj
  have h := res.2 i hi j hj
  rw [Exact.ifft2_fft2 a b x hi hj] at h
  exact h

#print axioms roundtrip

end Rectangle

end Library.Numerics.Fourier.Fft
