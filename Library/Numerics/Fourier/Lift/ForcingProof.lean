module

public import Library.Numerics.Fourier.Lift.Spec
public import Library.Numerics.Fourier.Spectral.Proof

@[expose] public section

/-!
The forcing's jet against `ForcingJetSpec`.  `forcingJet a b` is the real part of `spectralJet` on
the cell with period 1, the multipliers 1, and the point coefficients of the modes `-2, …, 2`
(`forcingJet_eq`).  Those intervals contain `forcingCoeff` (`coeffIn_forcing`), the multipliers that
the arrays represent are 1 on the modes (`mult_forcing`), and `forcing_modes`, `forcing_modes_d1`,
and `forcing_modes_d2` identify the real parts of the spectral sum and of its first two
derivatives with `forcing`, `a1`, and `a2`, so `spectralJet_spec` gives the relation.
-/

namespace Library.Numerics.Fourier.Lift

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral (spectralJet spectralSum mult CoeffIn ValidSpectral
  SpectralJetSpec spectralJet_spec parts hasDerivAt_re)

set_option exponentiation.threshold 4096

/-! ### Literals -/

theorem quarter_value : Finite (0.25 : Float).toBits ∧ value (0.25 : Float).toBits = 1 / 4 := by
  have hb : (0.25 : Float).toBits = 0x3FD0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FD0000000000000 = 2 ^ 1072 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [value, hb, hs]; push_cast; norm_num

theorem half_value : Finite (0.5 : Float).toBits ∧ value (0.5 : Float).toBits = 1 / 2 := by
  have hb : (0.5 : Float).toBits = 0x3FE0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE0000000000000 = 2 ^ 1073 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [value, hb, hs]; push_cast; norm_num

theorem neg_half_value : Finite (-0.5 : Float).toBits ∧ value (-0.5 : Float).toBits = -(1 / 2) := by
  have hb : (-0.5 : Float).toBits = 0xBFE0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0xBFE0000000000000 = -2 ^ 1073 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [value, hb, hs]; push_cast; norm_num

/-! ### The arrays of the forcing -/

theorem forcingJet_eq (a b : Float) :
    forcingJet a b = (spectralJet 1.0 a b onesF zerosF reF reF imF imF).re := rfl

theorem onesF_get : ∀ j < 5, onesF[j]! = 1.0 := by decide +kernel
theorem zerosF_get : ∀ j < 5, zerosF[j]! = 0.0 := by decide +kernel

theorem reF_value (j : ℕ) (hj : j < 5) :
    Finite reF[j]!.toBits ∧ value reF[j]!.toBits = if j = 0 ∨ j = 4 then 1 / 4 else 0 := by
  interval_cases j
  · exact quarter_value
  · exact zero_lit_value
  · exact zero_lit_value
  · exact zero_lit_value
  · exact quarter_value

theorem imF_value (j : ℕ) (hj : j < 5) :
    Finite imF[j]!.toBits ∧
      value imF[j]!.toBits = if j = 1 then 1 / 2 else if j = 3 then -(1 / 2) else 0 := by
  interval_cases j
  · exact zero_lit_value
  · exact half_value
  · exact zero_lit_value
  · exact neg_half_value
  · exact zero_lit_value

theorem validSpectral_forcing (a b : Float) :
    ValidSpectral 1.0 a b onesF zerosF reF reF imF imF ↔ ValidCell a b := by
  constructor
  · rintro ⟨-, -, fa, fb, hab, -⟩
    exact ⟨fa, fb, hab⟩
  · rintro ⟨fa, fb, hab⟩
    refine ⟨one_value.1, by rw [one_value.2]; norm_num, fa, fb, hab, by decide, by decide, by decide,
      by decide, by decide, by decide, fun j hj => ?_⟩
    have hj' : j < 5 := hj
    rw [onesF_get j hj', zerosF_get j hj']
    exact ⟨one_value.1, zero_lit_value.1, (reF_value j hj').1, (reF_value j hj').1, le_rfl,
      (imF_value j hj').1, (imF_value j hj').1, le_rfl⟩

theorem mult_forcing : ∀ k ∈ Finset.Icc (-(2 : ℤ)) 2, mult onesF zerosF 2 k = 1 := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hj : (k + (2 : ℕ)).toNat < 5 := by omega
  unfold mult
  rw [onesF_get _ hj, zerosF_get _ hj, one_value.2, zero_lit_value.2]
  rfl

theorem coeffIn_forcing : CoeffIn reF reF imF imF 2 forcingCoeff := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h1, h2⟩ := hk
  have hj : (k + (2 : ℕ)).toNat < 5 := by omega
  rw [(reF_value _ hj).2, (imF_value _ hj).2]
  interval_cases k <;> norm_num [forcingCoeff]

/-! ### The derivatives of the forcing as parts of the spectral sum -/

theorem forcing_spectral (R : ℤ → ℂ) (hR : ∀ k ∈ Finset.Icc (-(2 : ℤ)) 2, R k = 1) (x : ℝ) :
    (spectralSum 1 2 R forcingCoeff 0 x).re = forcing x ∧
      (spectralSum 1 2 R forcingCoeff 1 x).re = a1 x ∧
      (spectralSum 1 2 R forcingCoeff 2 x).re = a2 x := by
  have e0 : (fun y => (spectralSum 1 2 R forcingCoeff 0 y).re) = forcing :=
    funext fun y => forcing_modes R hR y
  have e1 : (fun y => (spectralSum 1 2 R forcingCoeff 1 y).re) = a1 := by
    funext y
    have h := hasDerivAt_re 1 2 R forcingCoeff 0 y
    rw [e0] at h
    exact h.unique (forcing_derivs y).1
  refine ⟨forcing_modes R hR x, congrFun e1 x, ?_⟩
  have h := hasDerivAt_re 1 2 R forcingCoeff 1 x
  rw [e1] at h
  exact h.unique (forcing_derivs x).2.1

/-! ### The relation -/

/-- **The forcing's jet.**  `forcingJet` meets `ForcingJetSpec`. -/
theorem forcingJet_spec (a b : Float) : ForcingJetSpec a b (forcingJet a b) := by
  have S := spectralJet_spec 1.0 a b onesF zerosF reF reF imF imF (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S3, S01, Sv, Senc⟩ := S
  have hsz : onesF.size / 2 = 2 := rfl
  rw [hsz] at Senc
  have hv := validSpectral_forcing a b
  rw [forcingJet_eq]
  set r := spectralJet 1.0 a b onesF zerosF reF reF imF imF
  have hparts : ∀ I ∈ [r.re.val, r.re.d1, r.re.d2], I ∈ parts r := by
    intro I hI
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
    simp only [parts, List.mem_cons, List.not_mem_nil, or_false]
    rcases hI with h | h | h <;> simp [h]
  obtain ⟨Sx, SJ, -⟩ := Senc forcingCoeff coeffIn_forcing
  have hsp := forcing_spectral (mult onesF zerosF 2) mult_forcing
  rw [one_value.2] at Sx SJ
  refine ⟨⟨fun hi => ?_, fun hn => ?_⟩, fun hc I hI => S01 (hv.mpr hc) I (hparts I hI),
    fun I hI h0 => hv.mp (Sv I (hparts I hI) h0), fun x hx => ?_, fun hacc => ?_⟩
  · intro hc
    have h01 := S01 (hv.mpr hc) r.re.val (hparts _ (by simp))
    rw [hi.1] at h01
    rcases h01 with h | h <;> exact absurd h (by decide)
  · exact (S3.mpr (fun h => hn (hv.mp h))).1
  · obtain ⟨e0, e1, e2, -⟩ := Sx x hx
    rw [(hsp x).1] at e0
    rw [(hsp x).2.1] at e1
    rw [(hsp x).2.2] at e2
    exact ⟨e0, e1, e2⟩
  · have h := SJ hacc
    rwa [show (fun x => (spectralSum 1 2 (mult onesF zerosF 2) forcingCoeff 0 x).re) = forcing
      from funext fun x => (hsp x).1] at h

/-- **The forcing's jet, exactly.**  `forcingJet` meets `ForcingJetSpec` and is the real part of
the spectral sum's jet with the forcing's arrays. -/
theorem forcingJet_exact (a b : Float) : ForcingJetCall a b (forcingJet a b) :=
  ⟨forcingJet_spec a b, forcingJet_eq a b⟩

end Library.Numerics.Fourier.Lift
