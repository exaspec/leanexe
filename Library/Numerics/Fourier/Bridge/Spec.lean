module

public import Library.Numerics.Fourier.Bridge.Program
public import Library.Numerics.Fourier.Bridge.Coeff
public import Library.Numerics.Interval.Proof

@[expose] public section

/-!
The specification of the bridge over the reals.  `sample xs j` is the complex value
`value xs[2j] + i value xs[2j+1]` of the input's `j`-th pair of floats; `SamplesNear xs L η z`
states that every sample lies within `η` of `z(jL/N)`, `N = xs.size / 2`, in the complex modulus;
`ValidBridge` states the input that the program accepts; `ModerateBridge` valid input of moderate
magnitude; `BridgeSound` the soundness of a result; `TightBridge` the distance of the ends from the
exact transform `wordCoeff` of the samples; and `BridgeSpec` the relation of the master theorem,
in the layout of `Integration.Fourier.Coefficients`: entry `j` belongs to the mode `k = j - K`.
-/

namespace Library.Numerics.Fourier.Bridge

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval (Contains)
open Library.Numerics.Integration.Fourier (Coefficients)

/-- The complex value of the input's `j`-th pair of floats. -/
noncomputable def sample (xs : Array Float) (j : ℕ) : ℂ :=
  ⟨value xs[2 * j]!.toBits, value xs[2 * j + 1]!.toBits⟩

open Complex (I)

/-- The exact transform of the input's samples at the frequency `k`, divided by `N`: `X_k/N`. -/
noncomputable def wordCoeff (xs : Array Float) (N : ℕ) (k : ℤ) : ℂ :=
  (1 / N : ℂ) * ∑ j ∈ Finset.range N, sample xs j * Complex.exp (-(2 * Real.pi * I * j * k / N))

/-- The mass `Σ |xs[i]|` of the input. -/
noncomputable def mass (xs : Array Float) : ℝ :=
  ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits|

/-- The transform's error bound `m (5/2^49) M + 2^-1000` over `N`, for `N = xs.size / 2 = 2^m` and
the mass `M`. -/
noncomputable def fftTerm (xs : Array Float) : ℝ :=
  (Nat.log 2 (xs.size / 2) * (5 / 2 ^ 49) * mass xs + 1 / 2 ^ 1000) / ((xs.size / 2 : ℕ) : ℝ)

/-- The radius of the program: `L² M₂/(3N²) + η` and the transform's error bound over `N`. -/
noncomputable def bridgeRadius (xs : Array Float) (L M2 eta : Float) : ℝ :=
  value L.toBits ^ 2 * value M2.toBits / (3 * ((xs.size / 2 : ℕ) : ℝ) ^ 2) + value eta.toBits +
    fftTerm xs

/-- The distance `(r + f)(1 + 2^-16) + M/(2^40 N) + 2^-900` within which `TightBridge` requires
the ends to lie, for the radius `r`, the transform's error bound `f` over `N`, and the mass `M`. -/
noncomputable def tightSlack (xs : Array Float) (L M2 eta : Float) : ℝ :=
  (bridgeRadius xs L M2 eta + fftTerm xs) * (1 + 1 / 2 ^ 16) +
    mass xs / (2 ^ 40 * ((xs.size / 2 : ℕ) : ℝ)) + 1 / 2 ^ 900

/-- Valid input: `2N` finite floats with `N = 2^m`, a finite `L > 0`, finite `M₂ ≥ 0` and `η ≥ 0`,
and `2K ≤ N`. -/
def ValidBridge (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float) : Prop :=
  (∃ m : ℕ, xs.size = 2 * 2 ^ m) ∧ (∀ v ∈ xs, Finite v.toBits) ∧ Finite L.toBits ∧
    0 < value L.toBits ∧ Finite M2.toBits ∧ 0 ≤ value M2.toBits ∧ Finite eta.toBits ∧
    0 ≤ value eta.toBits ∧ 2 * K.toNat ≤ xs.size / 2

/-- Every sample lies within `η` of `z(jL/N)` in the complex modulus, `N = xs.size / 2`. -/
def SamplesNear (xs : Array Float) (L eta : Float) (z : ℝ → ℂ) : Prop :=
  ∀ j < xs.size / 2,
    ‖sample xs j - z (j * value L.toBits / ((xs.size / 2 : ℕ) : ℝ))‖ ≤ value eta.toBits

/-- Valid input of moderate magnitude: the mass `Σ |xs[i]|` is at most `2^500`, and `L`, `M₂`, and
`η` are at most `2^100`. -/
def ModerateBridge (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float) : Prop :=
  ValidBridge xs L K M2 eta ∧ ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| ≤ 2 ^ 500 ∧
    value L.toBits ≤ 2 ^ 100 ∧ value M2.toBits ≤ 2 ^ 100 ∧ value eta.toBits ≤ 2 ^ 100

/-- The soundness of a result.  The status is 0, 1, or 3; 3 exactly for invalid input; the arrays
are empty unless the status is 0.  With status 0 the input is valid, the four arrays hold `2K + 1`
floats, entry `j` forms intervals with finite ends in order, and for every `z` of the class
`Admissible L M₂` whose samples lie within `η` of the input, the intervals of entry `j` contain the
real and imaginary parts of the coefficient `ẑ_(j-K) = (1/L) ∫₀ᴸ z(s) e^(-2πi(j-K)s/L) ds`. -/
def BridgeSound (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float)
    (r : Coefficients) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidBridge xs L K M2 eta) ∧
    (r.status ≠ 0 → r.relo = #[] ∧ r.rehi = #[] ∧ r.imlo = #[] ∧ r.imhi = #[]) ∧
    (r.status = 0 → ValidBridge xs L K M2 eta ∧
      r.relo.size = 2 * K.toNat + 1 ∧ r.rehi.size = 2 * K.toNat + 1 ∧
      r.imlo.size = 2 * K.toNat + 1 ∧ r.imhi.size = 2 * K.toNat + 1 ∧
      (∀ j < 2 * K.toNat + 1, (∃ x, Contains ⟨0, r.relo[j]!, r.rehi[j]!⟩ x) ∧
        ∃ y, Contains ⟨0, r.imlo[j]!, r.imhi[j]!⟩ y) ∧
      ∀ z : ℝ → ℂ, Admissible (value L.toBits) (value M2.toBits) z → SamplesNear xs L eta z →
        ∀ j < 2 * K.toNat + 1,
          Contains ⟨0, r.relo[j]!, r.rehi[j]!⟩
            (coeffC (value L.toBits) z ((j : ℤ) - K.toNat)).re ∧
          Contains ⟨0, r.imlo[j]!, r.imhi[j]!⟩
            (coeffC (value L.toBits) z ((j : ℤ) - K.toNat)).im)

/-- Every end of entry `j` lies within `tightSlack` of the part of `X_(j-K)/N`, the exact transform
of the input's samples divided by `N`. -/
def TightBridge (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float)
    (r : Coefficients) : Prop :=
  ∀ j < 2 * K.toNat + 1,
    |value r.relo[j]!.toBits - (wordCoeff xs (xs.size / 2) ((j : ℤ) - K.toNat)).re| ≤
        tightSlack xs L M2 eta ∧
      |value r.rehi[j]!.toBits - (wordCoeff xs (xs.size / 2) ((j : ℤ) - K.toNat)).re| ≤
        tightSlack xs L M2 eta ∧
      |value r.imlo[j]!.toBits - (wordCoeff xs (xs.size / 2) ((j : ℤ) - K.toNat)).im| ≤
        tightSlack xs L M2 eta ∧
      |value r.imhi[j]!.toBits - (wordCoeff xs (xs.size / 2) ((j : ℤ) - K.toNat)).im| ≤
        tightSlack xs L M2 eta

/-- The relation of `fftCoeffs`: a sound result, and on valid input of moderate magnitude status 0
with every end within `tightSlack` of the exact transform's part. -/
def BridgeSpec (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float)
    (r : Coefficients) : Prop :=
  BridgeSound xs L K M2 eta r ∧
    (ModerateBridge xs L K M2 eta → r.status = 0 ∧ TightBridge xs L K M2 eta r)

end Library.Numerics.Fourier.Bridge
