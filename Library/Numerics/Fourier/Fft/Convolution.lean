module

public import Library.Numerics.Fourier.Fft.Phase
public import Library.Numerics.Fourier.Fft.Vector

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Exact

/-- Scale the spectrum of the kernel before multiplying by the input spectrum.
The last FFT can then run without a division. -/
noncomputable def scaledProduct (m : ℕ) (x y : ℕ → ℂ) (l : ℕ) : ℂ :=
  conj (fft m x l) * ifft m (fun j => conj (y j)) l

theorem scaledProduct_eq (m : ℕ) (x y : ℕ → ℂ) (l : ℕ) (hl : l < 2 ^ m) :
    scaledProduct m x y l = conj (fft m x l * fft m y l) / 2 ^ m := by
  rw [scaledProduct, inverse_conj m _ y (by simp) l hl, map_mul, mul_div_assoc]

theorem convolution_eq (m : ℕ) (x y : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) :
    conj (fft m (scaledProduct m x y) k) =
      ifft m (fun l => fft m x l * fft m y l) k := by
  rw [inverse_conj m _ (fun l => conj (fft m x l * fft m y l)) (fun _ _ => rfl) k hk,
    fft_eq_dft _ _ _ hk, fft_eq_dft _ _ _ hk]
  have eq : dft m (scaledProduct m x y) k =
      dft m (fun l => conj (fft m x l * fft m y l)) k / 2 ^ m := by
    rw [dft, dft, Finset.sum_div]
    exact sum_congr rfl fun j hj => by rw [scaledProduct_eq _ _ _ _ (mem_range.mp hj), div_mul_eq_mul_div]
  rw [eq, map_div₀, map_pow, map_ofNat]

noncomputable def padded (n : ℕ) (x : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j < n then x j * chirp n j else 0

noncomputable def convolution (m n : ℕ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  fft m (scaledProduct m (padded n x) (kernel n (2 ^ m))) k

theorem chirp_norm (n j : ℕ) : ‖chirp n j‖ = 1 := by rw [chirp_root, root_norm]

theorem kernel_norm (n N t : ℕ) : ‖kernel n N t‖ = 1 := by
  rw [kernel_chirp, Complex.norm_conj, chirp_norm]

theorem padded_mass {n m : ℕ} (hn : n ≤ 2 ^ m) (x : ℕ → ℂ) :
    ∑ j ∈ range (2 ^ m), ‖padded n x j‖ = ∑ j ∈ range n, ‖x j‖ := by
  rw [← sum_subset (s₁ := range n) (s₂ := range (2 ^ m)) (range_mono hn)
    (fun j _ hj => by simp [padded, mt mem_range.mpr hj])]
  exact sum_congr rfl fun j hj => by rw [padded, ite_eq_left (mem_range.mp hj),
    norm_mul, chirp_norm, mul_one]

theorem convolution_norm {n m k : ℕ} (x : ℕ → ℂ) (hn : n ≤ 2 ^ m) (hk : k < 2 ^ m) :
    ‖convolution m n x k‖ ≤ ∑ j ∈ range n, ‖x j‖ := by
  rw [convolution, ← Complex.norm_conj, convolution_eq _ _ _ _ hk, cyclic _ _ _ k hk,
    ← padded_mass hn x]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun j _ => by rw [norm_mul, kernel_norm, mul_one]

noncomputable def transform (n : ℕ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ range n, x j * Complex.exp (-2 * Real.pi * Complex.I * j * k / n)

theorem finish {m n k : ℕ} (x : ℕ → ℂ) (pad : 2 * n - 1 ≤ 2 ^ m) (hk : k < n) :
    conj (convolution m n x k) * chirp n k = transform n x k := by
  rw [convolution, convolution_eq _ _ _ _ (by omega), mul_comm, transform,
    ← bluestein_eq m n x k pad hk]
  rfl

#print axioms finish
#print axioms convolution_norm

end Exact

end Library.Numerics.Fourier.Fft
