module

public import Library.Numerics.Fourier.Spectral.RealProof
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

/-!
The mathematical objects of the bridge.  `coeffC L z k` is the Fourier coefficient
`(1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds` of a complex function, `sampledCoeff L N z k` the discrete
transform of the samples `z(jL/N)`, `j < N`, divided by `N`, and `Admissible L M₂ z` the class of
inputs of the error theorem: `z` with derivatives `z'` and `z''` at every real point, `z''`
integrable on `[0, L]`, `z(0) = z(L)` and `z'(0) = z'(L)`, and `‖z''‖ ≤ M₂` on `[0, L]`.
-/

namespace Library.Numerics.Fourier.Bridge

open Complex (I)

/-- The Fourier coefficient `(1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds`. -/
noncomputable def coeffC (L : ℝ) (z : ℝ → ℂ) (k : ℤ) : ℂ :=
  (1 / L : ℂ) * ∫ s in (0 : ℝ)..L, Complex.exp (-(2 * Real.pi * I * k * s / L)) * z s

/-- The transform of the samples `z(jL/N)`, `j < N`, at the frequency `k`, divided by `N`:
`(1/N) Σ_{j<N} z(jL/N) e^(-2πijk/N)`. -/
noncomputable def sampledCoeff (L : ℝ) (N : ℕ) (z : ℝ → ℂ) (k : ℤ) : ℂ :=
  (1 / N : ℂ) * ∑ j ∈ Finset.range N,
    z (j * L / N) * Complex.exp (-(2 * Real.pi * I * j * k / N))

/-- The inputs of the error theorem: twice differentiable at every real point, with an integrable
second derivative on `[0, L]`, the value and the slope periodic, and `‖z''‖ ≤ M₂` on `[0, L]`. -/
def Admissible (L M₂ : ℝ) (z : ℝ → ℂ) : Prop :=
  ∃ z' z'' : ℝ → ℂ, (∀ s, HasDerivAt z (z' s) s) ∧ (∀ s, HasDerivAt z' (z'' s) s) ∧
    IntervalIntegrable z'' MeasureTheory.volume 0 L ∧ z 0 = z L ∧ z' 0 = z' L ∧
    ∀ s ∈ Set.Icc 0 L, ‖z'' s‖ ≤ M₂

end Library.Numerics.Fourier.Bridge
