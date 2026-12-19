module

public import Library.Numerics.Poisson.Learned.Spec
public import Library.Numerics.Fourier.Lift.Real
public import Library.Numerics.Fourier.Bridge.Coeff

@[expose] public section

/-!
The real objects of the learned operator's checker.  `exact_solves` proves that `exactSolution`
solves the Dirichlet problem with the forcing `a`, and `exact_unique` that every solution equals it
on `[0, 1]`, so the statements over every solution are not vacuous and concern this function.
`forcing_eq_lift` identifies the forcing with the lift's `forcing`.  `netMap_three` identifies the
first three layers of the exact model with the lift's channels `field P c`, and `netMap_four`,
`netMap_five`, `netMap_six`, and `netMap_seven` write the later layers as the network family's
`layerMap` at their offsets 52, 1128, 1168, and 1168.  `coeff_eq_coeffC` relates the network's
Fourier coefficient to the bridge's.
-/

namespace Library.Numerics.Poisson.Learned

set_option exponentiation.threshold 4096

open Set
open CodeLib.IEEE64 (value)
open Library.Numerics.Poisson (Solves Regular)
open Library.Numerics.Fourier.Fno (netMap layerMap affineMap spectralMap offset par)

/-! ### The problem and its solution -/

theorem forcing_eq_lift : forcing = Library.Numerics.Fourier.Lift.forcing := by
  funext x
  rw [Library.Numerics.Fourier.Lift.forcing_eq]
  rfl

/-- `exactSolution` solves `-u'' = a` on `(0, 1)` with `u(0) = u(1) = 0`. -/
theorem exact_solves : Solves 1 forcing 0 0 exactSolution := by
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  let u' : ℝ → ℝ := fun x =>
    (16 * Real.pi * Real.cos (2 * Real.pi * x) - 4 * Real.pi * Real.sin (4 * Real.pi * x)) /
      (32 * Real.pi ^ 2)
  have d1 : ∀ x, HasDerivAt exactSolution (u' x) x := fun x => by
    have h1 := ((hasDerivAt_id' x).const_mul (2 * Real.pi)).sin.const_mul 8
    have h2 := ((hasDerivAt_id' x).const_mul (4 * Real.pi)).cos
    have h := ((h1.add h2).sub_const 1).div_const (32 * Real.pi ^ 2)
    convert h using 1 <;> try rfl
    ring
  have d2 : ∀ x, HasDerivAt u' (-forcing x) x := fun x => by
    have h1 := ((hasDerivAt_id' x).const_mul (2 * Real.pi)).cos.const_mul (16 * Real.pi)
    have h2 := ((hasDerivAt_id' x).const_mul (4 * Real.pi)).sin.const_mul (4 * Real.pi)
    have h := (h1.sub h2).div_const (32 * Real.pi ^ 2)
    convert h using 1
    unfold forcing
    field_simp
    ring
  refine ⟨Regular.of_hasDerivAt d1 d2, fun _ _ => ?_, by simp [exactSolution], ?_⟩
  · rw [Library.Numerics.Poisson.deriv_deriv_of_hasDerivAt d1 d2, neg_neg]
  · have hc : Real.cos (4 * Real.pi) = 1 := by
      rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.cos_two_pi]
    simp [exactSolution, hc]

/-- Every solution equals `exactSolution` on `[0, 1]`. -/
theorem exact_unique {u : ℝ → ℝ} (hu : Solves 1 forcing 0 0 u) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x = exactSolution x :=
  fun _ hx => Library.Numerics.Poisson.poisson_unique exact_solves hu hx

/-! ### The layers of the exact model -/

theorem offset_three : offset kinds widths modes 3 = 52 := by decide +kernel
theorem offset_four : offset kinds widths modes 4 = 1128 := by decide +kernel
theorem offset_five : offset kinds widths modes 5 = 1168 := by decide +kernel
theorem offset_six : offset kinds widths modes 6 = 1168 := by decide +kernel
theorem offset_seven : offset kinds widths modes 7 = 1177 := by decide +kernel

/-- The first three layers are the lift's channels. -/
theorem netMap_three (P : Array Float) (c : ℕ) :
    netMap P kinds widths modes 1 (fun _ => forcing) 3 c =
      Library.Numerics.Fourier.Lift.field P c := by
  funext x
  have o1 : offset kinds widths modes 1 = 16 := by decide +kernel
  have o2 : offset kinds widths modes 2 = 16 := by decide +kernel
  have o0 : offset kinds widths modes 0 = 0 := by decide +kernel
  simp only [netMap, o0, o1, o2, show kinds[0]!.toNat = 0 by decide,
    show kinds[1]!.toNat = 1 by decide, show kinds[2]!.toNat = 0 by decide,
    show widths[0]!.toNat = 1 by decide, show widths[1]!.toNat = 8 by decide,
    show widths[2]!.toNat = 8 by decide, show widths[3]!.toNat = 4 by decide,
    show modes[0]!.toNat = 0 by decide, show modes[1]!.toNat = 0 by decide,
    show modes[2]!.toNat = 0 by decide]
  unfold layerMap
  simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false]
  unfold affineMap Library.Numerics.Fourier.Lift.field Library.Numerics.Fourier.Lift.word par
  rw [forcing_eq_lift, Fin.sum_univ_eq_sum_range (fun j => value P[16 + 8 * c + j]!.toBits *
    Real.tanh (value P[j]!.toBits * Library.Numerics.Fourier.Lift.forcing x +
      value P[8 + j]!.toBits)) 8]
  simp only [Finset.sum_range_one, zero_add, mul_one, add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 16 + c * 8 + j = 16 + 8 * c + j by ring]

theorem one_value : value (1.0 : Float).toBits = 1 := by
  have hb : (1.0 : Float).toBits = 0x3FF0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FF0000000000000 = 2 ^ 1074 := by decide +kernel
  rw [hb, value, hs]
  push_cast
  norm_num

theorem zero_value : value (0.0 : Float).toBits = 0 := by
  have hb : (0.0 : Float).toBits = 0 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0 = 0 := by decide +kernel
  rw [hb, value, hs]
  simp

/-- The fourth layer, the Fourier layer, at the offset 52. -/
theorem netMap_four (P : Array Float) :
    netMap P kinds widths modes 1 (fun _ => forcing) 4 =
      layerMap P 2 4 4 16 52 (value (1.0 : Float).toBits)
        (netMap P kinds widths modes 1 (fun _ => forcing) 3) := by
  rw [one_value]
  show layerMap P kinds[3]!.toNat widths[3]!.toNat widths[4]!.toNat modes[3]!.toNat
    (offset kinds widths modes 3) 1 _ = _
  rw [offset_three]
  rfl

/-- The fifth layer, the affine map from 4 to 8 channels at the offset 1128. -/
theorem netMap_five (P : Array Float) :
    netMap P kinds widths modes 1 (fun _ => forcing) 5 =
      layerMap P 0 4 8 0 1128 (value (1.0 : Float).toBits)
        (netMap P kinds widths modes 1 (fun _ => forcing) 4) := by
  rw [one_value]
  show layerMap P kinds[4]!.toNat widths[4]!.toNat widths[5]!.toNat modes[4]!.toNat
    (offset kinds widths modes 4) 1 _ = _
  rw [offset_four]
  rfl

/-- The sixth layer, tanh on 8 channels. -/
theorem netMap_six (P : Array Float) :
    netMap P kinds widths modes 1 (fun _ => forcing) 6 =
      layerMap P 1 8 8 0 1168 (value (1.0 : Float).toBits)
        (netMap P kinds widths modes 1 (fun _ => forcing) 5) := by
  rw [one_value]
  show layerMap P kinds[5]!.toNat widths[5]!.toNat widths[6]!.toNat modes[5]!.toNat
    (offset kinds widths modes 5) 1 _ = _
  rw [offset_five]
  rfl

/-- The seventh layer, the affine map from 8 channels to 1 at the offset 1168. -/
theorem netMap_seven (P : Array Float) :
    netMap P kinds widths modes 1 (fun _ => forcing) 7 =
      layerMap P 0 8 1 0 1168 (value (1.0 : Float).toBits)
        (netMap P kinds widths modes 1 (fun _ => forcing) 6) := by
  rw [one_value]
  show layerMap P kinds[6]!.toNat widths[6]!.toNat widths[7]!.toNat modes[6]!.toNat
    (offset kinds widths modes 6) 1 _ = _
  rw [offset_six]
  rfl

/-! ### Fourier coefficients -/

/-- The network's coefficient of a real function on `[0, 1]` is the bridge's coefficient of its
cast to `ℂ`. -/
theorem coeff_eq_coeffC (f : ℝ → ℝ) (k : ℤ) :
    Library.Numerics.Integration.Fourier.coeff f 1 k =
      Library.Numerics.Fourier.Bridge.coeffC 1 (fun x => (f x : ℂ)) k := by
  unfold Library.Numerics.Integration.Fourier.coeff Library.Numerics.Fourier.Bridge.coeffC
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [mul_comm]
  congr 2
  ring

end Library.Numerics.Poisson.Learned
