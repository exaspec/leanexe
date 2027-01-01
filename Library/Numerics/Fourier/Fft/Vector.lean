module

public import Library.Numerics.Fourier.Fft.Product
public import Library.Numerics.Fourier.Fft.RoundRadius

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

theorem ApproxAt.pair {ys : Array Float} {k : ℕ} {z : ℂ} {E : ℝ}
    (h : ApproxAt ys k z E) : PairApprox (ys[2*k]!, ys[2*k+1]!) z E :=
  ⟨h.re, h.im, h.error⟩

/-- Sum bounds for the exact signal and for the error in its representation. -/
structure Total (ys : Array Float) (n : ℕ) (x : ℕ → ℂ) (M E : ℝ) : Prop where
  size : ys.size = 2 * n
  fin : ∀ j < n, Finite ys[2*j]!.toBits ∧ Finite ys[2*j+1]!.toBits
  mass : ∑ j ∈ range n, ‖x j‖ ≤ M
  error : ∑ j ∈ range n, ‖sig ys j - x j‖ ≤ E

/-- Bounds at each point of the spectrum. -/
structure Uniform (ys : Array Float) (n : ℕ) (x : ℕ → ℂ) (M E : ℝ) : Prop where
  size : ys.size = 2 * n
  norm : ∀ j < n, ‖x j‖ ≤ M
  approx : ∀ j < n, ApproxAt ys j (x j) E

theorem Uniform.total {ys : Array Float} {n : ℕ} {x : ℕ → ℂ} {M E : ℝ}
    (h : Uniform ys n x M E) : Total ys n x (n * M) (n * E) := by
  refine ⟨h.size, fun j hj => ⟨(h.approx j hj).re, (h.approx j hj).im⟩, ?_, ?_⟩
  · simpa using sum_le_sum (s := range n) (g := fun _ => M)
      (fun j hj => h.norm j (mem_range.mp hj))
  · simpa using sum_le_sum (s := range n) (g := fun _ => E)
      (fun j hj => (h.approx j (mem_range.mp hj)).error)

theorem Uniform.congr {ys : Array Float} {n : ℕ} {x y : ℕ → ℂ} {M E : ℝ}
    (h : Uniform ys n x M E) (eq : ∀ j < n, x j = y j) : Uniform ys n y M E :=
  ⟨h.size, fun j hj => (eq j hj) ▸ h.norm j hj, fun j hj => (eq j hj) ▸ h.approx j hj⟩

theorem Uniform.mono {ys : Array Float} {n : ℕ} {x : ℕ → ℂ} {M E B D : ℝ}
    (h : Uniform ys n x M E) (m : M ≤ B) (e : E ≤ D) : Uniform ys n x B D :=
  ⟨h.size, fun j hj => (h.norm j hj).trans m, fun j hj => (h.approx j hj).mono e⟩

theorem Exact.ifft_norm (m : ℕ) (x : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) :
    ‖ifft m x k‖ ≤ (∑ j ∈ range (2 ^ m), ‖x j‖) / 2 ^ m := by
  rw [inverse_conj m x (fun j => conj (x j)) (fun _ _ => rfl) k hk, norm_div, norm_pow,
    Complex.norm_ofNat, Complex.norm_conj]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Complex.norm_conj] using fft_norm m (fun j => conj (x j)) k hk

noncomputable def forwardError (m : ℕ) (M E : ℝ) : ℝ :=
  m * (36 / 2 ^ 53) * (M + E) + 2 ^ m / 2 ^ 1072 + E

noncomputable def backwardError (m : ℕ) (M E : ℝ) : ℝ :=
  (36 * m + 3) / 2 ^ 53 * (M + E) / 2 ^ m + 1 / 2 ^ 1071 + E / 2 ^ m

namespace Total

variable {ys : Array Float} {n m : ℕ} {x : ℕ → ℂ} {M E : ℝ}

theorem computed (h : Total ys n x M E) : ∑ j ∈ range n, ‖sig ys j‖ ≤ M + E := by
  refine le_trans ?_ (add_le_add h.mass h.error)
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub _ _

theorem of_points {d : ℕ → ℝ} (sz : ys.size = 2 * n)
    (h : ∀ j < n, ApproxAt ys j (x j) (d j))
    (mass : ∑ j ∈ range n, ‖x j‖ ≤ M) (err : ∑ j ∈ range n, d j ≤ E) :
    Total ys n x M E :=
  ⟨sz, fun j hj => ⟨(h j hj).re, (h j hj).im⟩, mass,
    (sum_le_sum (fun j hj => (h j (mem_range.mp hj)).error)).trans err⟩

theorem accept (h : Total ys (2 ^ m) x M E) (hm : m ≤ 28) (safe : M + E ≤ 2 ^ 998) :
    massOk ys 0 ys.size.toUInt64 = true :=
  Rectangle.accept_signal ys hm h.size h.fin (h.computed.trans safe)

theorem forward (h : Total ys (2 ^ m) x M E) (hm : m ≤ 28)
    (ok : massOk ys 0 ys.size.toUInt64 = true) :
    Uniform (fft ys) (2 ^ m) (Exact.fft m x) M (forwardError m M E) := by
  refine ⟨fftWith_size _ _ _ m h.size (by omega) ok,
    fun k hk => (Exact.fft_norm _ _ _ hk).trans h.mass, fun k hk => ?_⟩
  apply (fft_propagate ys m h.size hm ok x (fun j => ‖sig ys j - x j‖)
    (fun _ _ => le_rfl) k hk).mono
  exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left h.computed (by positivity)) _) h.error

theorem backward (h : Total ys (2 ^ m) x M E) (hm : m ≤ 28)
    (ok : massOk ys 0 ys.size.toUInt64 = true) :
    Uniform (ifft ys) (2 ^ m) (Exact.ifft m x) (M / 2 ^ m) (backwardError m M E) := by
  have pos : (0 : ℝ) ≤ 2 ^ m := by positivity
  refine ⟨ifftWith_size _ _ _ m h.size (by omega) ok,
    fun k hk => (Exact.ifft_norm _ _ _ hk).trans (div_le_div_of_nonneg_right h.mass pos),
    fun k hk => ?_⟩
  apply (ifft_propagate ys m h.size hm ok x (fun j => ‖sig ys j - x j‖)
    (fun _ _ => le_rfl) k hk).mono
  exact add_le_add ((inverseRadius_le _ m hm).trans (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.computed (by positivity)) pos) _))
    (div_le_div_of_nonneg_right h.error pos)

#print axioms forward
#print axioms backward

end Total

end Library.Numerics.Fourier.Fft
