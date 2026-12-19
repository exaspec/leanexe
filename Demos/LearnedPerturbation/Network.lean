module

public import Demos.LearnedPerturbation.Spec
public import Library.Numerics.Poisson.Learned.Real

@[expose] public section

/-!
The layers of `V P f` for an arbitrary input `f`.  `lifted P f i` is lifted channel `i` after the
first tanh, `inner P f d` input channel `d` of the Fourier layer, `fourier P f c` its output channel
`c`, and `pre P f j` channel `j` before the second tanh, each with the words of `P` at the offsets
0, 16, 52, 1128, and 1168 that `offset` gives for `Learned.kinds`, `widths`, and `modes`.
`mult P c d m` is the multiplier of mode index `m` from input channel `d` to output channel `c`,
which `multAt` reads at frequency `m - 16` (`mult_eq_multAt`).  `V_eq` writes `V P f x` as
`Σ_{j < 8} p(1168 + j) tanh (pre P f j x) + p(1176)`.
-/

namespace LearnedPerturbation

open Library.Numerics.Fourier.Fno (netMap layerMap affineMap spectralMap multAt offset par)
open Library.Numerics.Poisson.Learned (kinds widths modes)
open Library.Numerics.Fourier.Spectral (spectralSum)
open Library.Numerics.Integration.Fourier (coeff)

/-- The multiplier from input channel `d` to output channel `c` at mode index `m`. -/
noncomputable def mult (P : Array Float) (c d m : ℕ) : ℂ :=
  (par P (72 + 33 * (4 * c + d) + m) : ℂ) + Complex.I * (par P (600 + 33 * (4 * c + d) + m) : ℂ)

/-- Lifted channel `i` after the first tanh. -/
noncomputable def lifted (P : Array Float) (f : ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  Real.tanh (par P i * f t + par P (8 + i))

/-- Input channel `d` of the Fourier layer. -/
noncomputable def inner (P : Array Float) (f : ℝ → ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 8, par P (16 + 8 * d + i) * lifted P f i t + par P (48 + d)

/-- Output channel `c` of the Fourier layer. -/
noncomputable def fourier (P : Array Float) (f : ℝ → ℝ) (c : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.range 4, (par P (52 + 4 * c + d) * inner P f d x +
    (spectralSum 1 16 (fun k => mult P c d (k + 16).toNat) (coeff (inner P f d) 1) 0 x).re) +
    par P (68 + c)

/-- Channel `j` before the second tanh. -/
noncomputable def pre (P : Array Float) (f : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ c ∈ Finset.range 4, par P (1128 + 4 * j + c) * fourier P f c x + par P (1160 + j)

/-- `mult` is the multiplier that `multAt` reads at the positions of `spectralMap`, at frequency
`m - 16` for `m < 33`. -/
theorem mult_eq_multAt (P : Array Float) (c d m : ℕ) (hm : m < 33) :
    mult P c d m = multAt P (72 + (c * 4 + d) * (2 * 16 + 1))
      (72 + 4 * 4 * (2 * 16 + 1) + (c * 4 + d) * (2 * 16 + 1)) 16 ((m : ℤ) - 16) := by
  have e : ((m : ℤ) - 16 + ((16 : ℕ) : ℤ)).toNat = m := by omega
  unfold mult multAt
  rw [e]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    congr 1
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    congr 1
    ring

theorem netMap_three_eq (P : Array Float) (f : ℝ → ℝ) :
    netMap P kinds widths modes 1 (fun _ => f) 3 = inner P f := by
  funext d x
  have o0 : offset kinds widths modes 0 = 0 := by decide +kernel
  have o1 : offset kinds widths modes 1 = 16 := by decide +kernel
  have o2 : offset kinds widths modes 2 = 16 := by decide +kernel
  simp only [netMap, o0, o1, o2, show kinds[0]!.toNat = 0 by decide,
    show kinds[1]!.toNat = 1 by decide, show kinds[2]!.toNat = 0 by decide,
    show widths[0]!.toNat = 1 by decide, show widths[1]!.toNat = 8 by decide,
    show widths[2]!.toNat = 8 by decide, show widths[3]!.toNat = 4 by decide,
    show modes[0]!.toNat = 0 by decide, show modes[1]!.toNat = 0 by decide,
    show modes[2]!.toNat = 0 by decide]
  unfold layerMap
  simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false]
  unfold affineMap inner lifted
  simp only [Finset.sum_range_one, zero_add, mul_one, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show 16 + d * 8 + i = 16 + 8 * d + i by ring]

theorem netMap_four_eq (P : Array Float) (f : ℝ → ℝ) :
    netMap P kinds widths modes 1 (fun _ => f) 4 = fourier P f := by
  funext c x
  show layerMap P kinds[3]!.toNat widths[3]!.toNat widths[4]!.toNat modes[3]!.toNat
    (offset kinds widths modes 3) 1 _ c x = _
  rw [Library.Numerics.Poisson.Learned.offset_three, netMap_three_eq,
    show kinds[3]!.toNat = 2 by decide, show widths[3]!.toNat = 4 by decide,
    show widths[4]!.toNat = 4 by decide, show modes[3]!.toNat = 16 by decide]
  unfold layerMap affineMap spectralMap fourier
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
  have hR : ∀ d, ∀ k ∈ Finset.Icc (-((16 : ℕ) : ℤ)) (16 : ℕ),
      multAt P (52 + 4 * 4 + 4 + (c * 4 + d) * (2 * 16 + 1))
        (52 + 4 * 4 + 4 + 4 * 4 * (2 * 16 + 1) + (c * 4 + d) * (2 * 16 + 1)) 16 k =
      mult P c d (k + 16).toNat := by
    intro d k hk
    rw [Finset.mem_Icc] at hk
    have e : (((k + 16).toNat : ℕ) : ℤ) - 16 = k := by omega
    rw [mult_eq_multAt P c d _ (by omega), e]
  have hA : ∑ j ∈ Finset.range 4, par P (52 + c * 4 + j) * inner P f j x =
      ∑ d ∈ Finset.range 4, par P (52 + 4 * c + d) * inner P f d x :=
    Finset.sum_congr rfl fun d _ => by rw [show 52 + c * 4 + d = 52 + 4 * c + d by ring]
  have hS : ∑ j ∈ Finset.range 4,
      (spectralSum 1 16 (multAt P (52 + 4 * 4 + 4 + (c * 4 + j) * (2 * 16 + 1))
        (52 + 4 * 4 + 4 + 4 * 4 * (2 * 16 + 1) + (c * 4 + j) * (2 * 16 + 1)) 16)
        (coeff (inner P f j) 1) 0 x).re =
      ∑ d ∈ Finset.range 4,
        (spectralSum 1 16 (fun k => mult P c d (k + 16).toNat) (coeff (inner P f d) 1) 0 x).re :=
    Finset.sum_congr rfl fun d _ => by
      unfold spectralSum
      congr 1
      exact Finset.sum_congr rfl fun k hk => by rw [hR d k hk]
  rw [hA, hS, Finset.sum_add_distrib, show 52 + 4 * 4 + c = 68 + c by ring]
  ring

theorem netMap_five_eq (P : Array Float) (f : ℝ → ℝ) :
    netMap P kinds widths modes 1 (fun _ => f) 5 = pre P f := by
  funext j x
  show layerMap P kinds[4]!.toNat widths[4]!.toNat widths[5]!.toNat modes[4]!.toNat
    (offset kinds widths modes 4) 1 _ j x = _
  rw [Library.Numerics.Poisson.Learned.offset_four, netMap_four_eq,
    show kinds[4]!.toNat = 0 by decide, show widths[4]!.toNat = 4 by decide,
    show widths[5]!.toNat = 8 by decide]
  unfold layerMap affineMap pre
  simp only [ite_true]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by rw [show 1128 + j * 4 + c = 1128 + 4 * j + c by ring]

theorem netMap_six_eq (P : Array Float) (f : ℝ → ℝ) :
    netMap P kinds widths modes 1 (fun _ => f) 6 = fun j x => Real.tanh (pre P f j x) := by
  funext j x
  show layerMap P kinds[5]!.toNat widths[5]!.toNat widths[6]!.toNat modes[5]!.toNat
    (offset kinds widths modes 5) 1 _ j x = _
  rw [netMap_five_eq, show kinds[5]!.toNat = 1 by decide]
  unfold layerMap
  simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]

/-- `V P f x = Σ_{j < 8} p(1168 + j) tanh (pre P f j x) + p(1176)`. -/
theorem V_eq (P : Array Float) (f : ℝ → ℝ) (x : ℝ) :
    V P f x = ∑ j ∈ Finset.range 8, par P (1168 + j) * Real.tanh (pre P f j x) + par P 1176 := by
  show layerMap P kinds[6]!.toNat widths[6]!.toNat widths[7]!.toNat modes[6]!.toNat
    (offset kinds widths modes 6) 1 _ 0 x = _
  rw [Library.Numerics.Poisson.Learned.offset_six, netMap_six_eq,
    show kinds[6]!.toNat = 0 by decide, show widths[6]!.toNat = 8 by decide,
    show widths[7]!.toNat = 1 by decide]
  unfold layerMap affineMap
  simp only [ite_true, zero_mul, add_zero, one_mul]

end LearnedPerturbation
