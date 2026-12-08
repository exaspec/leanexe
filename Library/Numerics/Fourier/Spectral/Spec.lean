module

public import Library.Numerics.Fourier.Spectral.Program
public import Library.Numerics.Interval.Jets.Spec
public import Library.Numerics.Interval.ArithEncloses
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-!
The specification of the spectral sum.  `zhat L hL z k` is the coefficient
`(1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds` of a function `z` on `[0, L]`, Mathlib's `fourierCoeffOn`, and
`spectralSum L K R ζ m x` is `Σ_{|k| ≤ K} R_k ζ_k (2πik/L)^m e^(2πikx/L)`, the `m`-th derivative of
the sum `S(x) = Σ_{|k| ≤ K} R_k ζ_k e^(2πikx/L)` (`RealProof.lean`).  The program's input represents
`R_k` by the floats `rre` and `rim` at index `k + K` and encloses `ζ_k` by the intervals
`[zrl, zrh]` and `[zil, zih]` at that index, with `K = n / 2` for arrays of `n = 2 K + 1` floats.
`SpectralJetSpec` relates the program's result to that input: every interval of both jets has
status 3 exactly for invalid input, status 0 or 1 otherwise, and, for every `ζ` in the coefficient
intervals and every real point `x` of the cell, the intervals `val`, `d1`, and `d2` of the real jet,
when accepted, contain the real parts of `spectralSum` with `m = 0, 1, 2`, respectively, and those of
the imaginary jet the imaginary parts; and the real jet, when accepted, encloses `Re S` on the cell
in the sense of `JetOn`, and the imaginary jet `Im S`.
-/

namespace Library.Numerics.Fourier.Spectral

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets

/-- The coefficient `(1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds` of `z` on `[0, L]`, Mathlib's
`fourierCoeffOn` (`zhat_eq`). -/
noncomputable def zhat (L : ℝ) (hL : 0 < L) (z : ℝ → ℂ) (k : ℤ) : ℂ := fourierCoeffOn hL z k

/-- `Σ_{|k| ≤ K} R_k ζ_k (2πik/L)^m e^(2πikx/L)`: the spectral sum with the factor of the `m`-th
derivative. -/
noncomputable def spectralSum (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ)) K, R k * ζ k * (2 * Real.pi * Complex.I * k / L) ^ m *
    Complex.exp (2 * Real.pi * Complex.I * k * x / L)

/-- The multiplier `R_k` that the floats `rre` and `rim` at index `k + K` represent. -/
noncomputable def mult (rre rim : Array Float) (K : ℕ) (k : ℤ) : ℂ :=
  ⟨value rre[(k + K).toNat]!.toBits, value rim[(k + K).toNat]!.toBits⟩

/-- The coefficients `ζ_k`, `|k| ≤ K`, lie in the intervals at index `k + K`. -/
def CoeffIn (zrl zrh zil zih : Array Float) (K : ℕ) (ζ : ℤ → ℂ) : Prop :=
  ∀ k ∈ Finset.Icc (-(K : ℤ)) K,
    value zrl[(k + K).toNat]!.toBits ≤ (ζ k).re ∧ (ζ k).re ≤ value zrh[(k + K).toNat]!.toBits ∧
    value zil[(k + K).toNat]!.toBits ≤ (ζ k).im ∧ (ζ k).im ≤ value zih[(k + K).toNat]!.toBits

/-- Valid input: a finite period above 0, a cell of finite ends in order, six arrays of one odd
length, finite multipliers, and coefficient intervals with finite ends in order. -/
def ValidSpectral (L a b : Float) (rre rim zrl zrh zil zih : Array Float) : Prop :=
  Finite L.toBits ∧ 0 < value L.toBits ∧ Finite a.toBits ∧ Finite b.toBits ∧
    value a.toBits ≤ value b.toBits ∧ rre.size % 2 = 1 ∧ rim.size = rre.size ∧
    zrl.size = rre.size ∧ zrh.size = rre.size ∧ zil.size = rre.size ∧ zih.size = rre.size ∧
    ∀ j < rre.size, Finite rre[j]!.toBits ∧ Finite rim[j]!.toBits ∧ Finite zrl[j]!.toBits ∧
      Finite zrh[j]!.toBits ∧ value zrl[j]!.toBits ≤ value zrh[j]!.toBits ∧
      Finite zil[j]!.toBits ∧ Finite zih[j]!.toBits ∧ value zil[j]!.toBits ≤ value zih[j]!.toBits

/-- The six intervals of a result. -/
def parts (r : SpectralJet) : List Interval := [r.re.val, r.re.d1, r.re.d2, r.im.val, r.im.d1, r.im.d2]

/-- The relation of `spectralJet`.  Every interval of the result has status 3 exactly for invalid
input and status 0 or 1 otherwise, and an accepted interval implies valid input.  For every `ζ` in
the coefficient intervals, with `S_m = spectralSum L K R ζ m`, `K = n / 2` for arrays of `n` floats,
and `R` the represented multipliers: at every real point `x` of the cell `[a, b]`, the intervals `val`, `d1`, and `d2` of the
real jet, when accepted, contain `Re S_0(x)`, `Re S_1(x)`, and `Re S_2(x)`, respectively, and those
of the imaginary jet `Im S_0(x)`, `Im S_1(x)`, and `Im S_2(x)`; and the real jet, when accepted,
encloses `Re S_0` on the cell (`JetOn`), and the imaginary jet `Im S_0`. -/
def SpectralJetSpec (L a b : Float) (rre rim zrl zrh zil zih : Array Float) (r : SpectralJet) :
    Prop :=
  ((Invalid r.re ∧ Invalid r.im) ↔ ¬ValidSpectral L a b rre rim zrl zrh zil zih) ∧
  (ValidSpectral L a b rre rim zrl zrh zil zih → ∀ I ∈ parts r, I.status = 0 ∨ I.status = 1) ∧
  (∀ I ∈ parts r, I.status = 0 → ValidSpectral L a b rre rim zrl zrh zil zih) ∧
  ∀ ζ : ℤ → ℂ, CoeffIn zrl zrh zil zih (rre.size / 2) ζ →
    (∀ x ∈ Set.Icc (value a.toBits) (value b.toBits),
      Encloses r.re.val
        (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 0 x).re ∧
      Encloses r.re.d1
        (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 1 x).re ∧
      Encloses r.re.d2
        (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 2 x).re ∧
      Encloses r.im.val
        (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 0 x).im ∧
      Encloses r.im.d1
        (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 1 x).im ∧
      Encloses r.im.d2
        (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 2 x).im) ∧
    (Accepted r.re → JetOn r.re (value a.toBits) (value b.toBits) fun x =>
      (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 0 x).re) ∧
    (Accepted r.im → JetOn r.im (value a.toBits) (value b.toBits) fun x =>
      (spectralSum (value L.toBits) (rre.size / 2) (mult rre rim (rre.size / 2)) ζ 0 x).im)

end Library.Numerics.Fourier.Spectral
