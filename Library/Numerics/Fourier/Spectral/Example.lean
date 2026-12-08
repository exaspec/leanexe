module

public import Library.Numerics.Fourier.Spectral.Proof
import all Init.Data.Nat.Fold

@[expose] public section

/-!
One simple example.  For `L = 1`, the modes `0` and `±1`, the multipliers `R_k = 1`, and the
coefficients `ζ_{±1} = 1/2` and `ζ_0 = 0` of `z(x) = cos(2πx)`, the spectral sum is `cos(2πx)`
itself.  `cosExample` is the program's result on the cell `[0, 1/8]`.  By the kernel's evaluation,
`cosExample_accepted` proves every interval accepted, and `cosExample_jetOn` states that the real
jet of `cosExample` encloses `cos(2πx)`, `-2π sin(2πx)`, and `-4π² cos(2πx)` on the cell, from
`spectralJet_spec`.  The example shows that the premises of the soundness theorem can hold together
with acceptance.
-/

namespace Library.Numerics.Fourier.Spectral

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets

set_option exponentiation.threshold 4096

/-- The program's result for `cos(2πx)` on the cell `[0, 1/8]`. -/
def cosExample : SpectralJet :=
  spectralJet 1.0 0.0 0.125 #[1.0, 1.0, 1.0] #[0.0, 0.0, 0.0] #[0.5, 0.0, 0.5] #[0.5, 0.0, 0.5]
    #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0]

/-- Every interval of `cosExample` is accepted, by the kernel's evaluation of the program. -/
theorem cosExample_accepted : Accepted cosExample.re ∧ Accepted cosExample.im := by
  unfold Accepted
  decide +kernel

theorem half_value : Finite (0.5 : Float).toBits ∧ value (0.5 : Float).toBits = 1 / 2 := by
  have hb : (0.5 : Float).toBits = 0x3FE0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE0000000000000 = 2 ^ 1073 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

theorem eighth_value : Finite (0.125 : Float).toBits ∧ value (0.125 : Float).toBits = 1 / 8 := by
  have hb : (0.125 : Float).toBits = 0x3FC0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FC0000000000000 = 2 ^ 1071 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

/-- The coefficients of `cos(2πx)` on `[0, 1]`: `1/2` at `k = ±1` and 0 at every other mode. -/
noncomputable def cosCoeff (k : ℤ) : ℂ := if k = 1 ∨ k = -1 then 1 / 2 else 0

theorem cosCoeff_in :
    CoeffIn #[0.5, 0.0, 0.5] #[0.5, 0.0, 0.5] #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0] 1 cosCoeff := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · have e1 : (#[0.5, 0.0, 0.5] : Array Float)[((-1 : ℤ) + (1 : ℕ)).toNat]! = 0.5 := rfl
    have e2 : (#[0.0, 0.0, 0.0] : Array Float)[((-1 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    simp only [e1, e2, half_value.2, zero_lit_value.2, cosCoeff]
    norm_num
  · have e1 : (#[0.5, 0.0, 0.5] : Array Float)[((0 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    have e2 : (#[0.0, 0.0, 0.0] : Array Float)[((0 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    simp only [e1, e2, zero_lit_value.2, cosCoeff]
    norm_num
  · have e1 : (#[0.5, 0.0, 0.5] : Array Float)[((1 : ℤ) + (1 : ℕ)).toNat]! = 0.5 := rfl
    have e2 : (#[0.0, 0.0, 0.0] : Array Float)[((1 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    simp only [e1, e2, half_value.2, zero_lit_value.2, cosCoeff]
    norm_num

theorem cosMult (k : ℤ) (hk : k ∈ Finset.Icc (-1 : ℤ) 1) :
    mult #[1.0, 1.0, 1.0] #[0.0, 0.0, 0.0] 1 k = 1 := by
  rw [Finset.mem_Icc] at hk
  have h : ∀ j < 3, (#[1.0, 1.0, 1.0] : Array Float)[j]! = 1.0 ∧
      (#[0.0, 0.0, 0.0] : Array Float)[j]! = 0.0 := by
    intro j hj
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals exact ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := h (k + (1 : ℕ)).toNat (by omega)
  rw [mult, h1, h2, one_value.2, zero_lit_value.2]
  rfl

/-- The spectral sum of the example is `cos(2πx)`. -/
theorem cosExample_sum (x : ℝ) :
    spectralSum 1 1 (mult #[1.0, 1.0, 1.0] #[0.0, 0.0, 0.0] 1) cosCoeff 0 x =
      Real.cos (2 * Real.pi * x) := by
  unfold spectralSum
  rw [Finset.sum_congr rfl fun k hk => by rw [cosMult k hk]]
  have hI : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cosCoeff, pow_zero, mul_one, one_mul, Complex.ofReal_cos]
  norm_num
  rw [Complex.cos]
  ring_nf

/-- The real jet of the example encloses `cos(2πx)` and its first two derivatives on `[0, 1/8]`. -/
theorem cosExample_jetOn :
    JetOn cosExample.re 0 (1 / 8) fun x => Real.cos (2 * Real.pi * x) := by
  have h := (spectralJet_spec 1.0 0.0 0.125 #[1.0, 1.0, 1.0] #[0.0, 0.0, 0.0] #[0.5, 0.0, 0.5]
    #[0.5, 0.0, 0.5] #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2.2 cosCoeff cosCoeff_in
  have hj := h.2.1 cosExample_accepted.1
  rw [zero_lit_value.2, eighth_value.2, one_value.2] at hj
  have e : (fun x => (spectralSum 1 (3 / 2) (mult #[1.0, 1.0, 1.0] #[0.0, 0.0, 0.0] (3 / 2))
      cosCoeff 0 x).re) = fun x => Real.cos (2 * Real.pi * x) := by
    funext x
    rw [show (3 : ℕ) / 2 = 1 by rfl, cosExample_sum, Complex.ofReal_re]
  exact e ▸ hj

end Library.Numerics.Fourier.Spectral
