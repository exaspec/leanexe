module

public import Demos.LearnedBias.Real
public import Demos.LearnedBias.Agree
public import Demos.LearnedBias.Inputs

@[expose] public section

/-!
Tests of the hypothesis and of the boundary of the real result.  `shift_example` evaluates the
output layer of two arrays that meet `SameBelowLast` directly, without `prediction_last_bias`.
`signed_zero` shows that the hypothesis separates `-0.0` from `+0.0`, which have the same real
value.  `last_weight_boundary` shows that the range below 1176 of `netMap_last_bias` cannot shrink
to 1175: the last weight of the output layer changes the output by `tanh 1`, not by the change of
the bias.  `fifth_bias_boundary` shows that the range below 1168 of `netMap_prefix` cannot shrink
to 1167, and `channel_bound_needed` that its restriction to the channels below the layer's width
is needed: channel 16 of the fifth layer reads word 1176 as its bias.
-/

namespace LearnedBias

open CodeLib.IEEE64 (value)
open Library.Numerics.Fourier.Fno (netMap par)
open Library.Numerics.Poisson.Learned (kinds widths modes prediction)

/-! ### Values of words -/

private theorem zero_value : value (0.0 : Float).toBits = 0 := by
  have hb : (0.0 : Float).toBits = 0 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0 = 0 := by decide +kernel
  rw [hb, value, hs]
  simp

private theorem neg_zero_value : value (-0.0 : Float).toBits = 0 := by
  have hb : (-0.0 : Float).toBits = 0x8000000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x8000000000000000 = 0 := by decide +kernel
  rw [hb, value, hs]
  simp

set_option exponentiation.threshold 2048 in
private theorem one_value : value (1.0 : Float).toBits = 1 := by
  have hb : (1.0 : Float).toBits = 0x3FF0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FF0000000000000 = 2 ^ 1074 := by decide +kernel
  rw [hb, value, hs]
  push_cast
  norm_num

private theorem default_value : value (default : Float).toBits = 0 := by
  have hb : (default : Float).toBits = 0 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0 = 0 := by decide +kernel
  rw [hb, value, hs]
  simp

theorem zeros_get {i : ℕ} (hi : i < 1177) : zeros[i]! = 0.0 := by
  rw [getElem!_pos zeros i (by rw [zeros_size]; exact hi)]
  simp [zeros]

theorem par_zeros (i : ℕ) : par zeros i = 0 := by
  unfold par
  rcases Nat.lt_or_ge i 1177 with hi | hi
  · rw [zeros_get hi, zero_value]
  · rw [getElem!_neg zeros i (by rw [zeros_size]; omega), default_value]

theorem par_set_ne {X : Array Float} {k i : ℕ} (b : Float) (h : k ≠ i) :
    par (X.set! k b) i = par X i := by
  unfold par
  rw [Array.getElem!_set!_ne _ _ _ _ h]

theorem par_set_self {X : Array Float} {k : ℕ} (b : Float) (h : k < X.size) :
    par (X.set! k b) k = value b.toBits := by
  unfold par
  rw [Array.getElem!_set!_self _ _ _ h]

theorem tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  refine div_pos ?_ (Real.cosh_pos 1)
  rw [Real.sinh_eq]
  have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-! ### The tests -/

/-- A pair that differs in the last word meets the hypothesis, and by direct evaluation of the
output layer, independent of `prediction_last_bias`, its predictions are 0 and 1 at every point,
the shift `par (zeros.set! 1176 1.0) 1176 - par zeros 1176 = 1` of that theorem. -/
theorem shift_example :
    SameBelowLast zeros (zeros.set! 1176 1.0) ∧
      (zeros.set! 1176 1.0)[1176]!.toBits ≠ zeros[1176]!.toBits ∧
      par (zeros.set! 1176 1.0) 1176 - par zeros 1176 = 1 ∧
      ∀ x : ℝ, prediction zeros x = 0 ∧ prediction (zeros.set! 1176 1.0) x = 1 := by
  refine ⟨sameBelowLast_set zeros_size 1.0, ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [Array.getElem!_set!_self _ _ _ (by rw [zeros_size]; omega), zeros_get (by omega)]
    decide +kernel
  · rw [par_set_self _ (by rw [zeros_size]; omega), one_value, par_zeros, sub_zero]
  · show netMap zeros kinds widths modes 1 _ 7 0 x = 0
    rw [output_eq, par_zeros]
    simp [par_zeros]
  · show netMap (zeros.set! 1176 1.0) kinds widths modes 1 _ 7 0 x = 1
    rw [output_eq, par_set_self _ (by rw [zeros_size]; omega), one_value,
      Finset.sum_eq_zero fun j hj => by
        rw [par_set_ne _ (by have := Finset.mem_range.mp hj; omega), par_zeros, zero_mul]]
    simp

/-- The hypothesis separates signed zeros: `-0.0` at word 0 keeps the word's real value and fails
`SameBelowLast`. -/
theorem signed_zero :
    par (zeros.set! 0 (-0.0)) 0 = par zeros 0 ∧ ¬SameBelowLast zeros (zeros.set! 0 (-0.0)) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [par_set_self _ (by rw [zeros_size]; omega), neg_zero_value, par_zeros]
  · have e := h.2.2 0 (by omega)
    rw [Array.getElem!_set!_self _ _ _ (by rw [zeros_size]; omega), zeros_get (by omega)] at e
    exact absurd e (by decide +kernel)

/-- The range below 1176 of `netMap_last_bias` cannot shrink to 1175: a pair that differs only in
word 1175, the last weight of the output layer, fails the hypothesis, and its outputs differ from
the conclusion of `netMap_last_bias` by `tanh 1` at every point, for every period and input
family. -/
theorem last_weight_boundary (L : ℝ) (z : ℕ → ℝ → ℝ) (x : ℝ) :
    (∀ i : ℕ, i < 1175 → oneAt1167[i]!.toBits = (oneAt1167.set! 1175 1.0)[i]!.toBits) ∧
      oneAt1167[1175]!.toBits ≠ (oneAt1167.set! 1175 1.0)[1175]!.toBits ∧
      netMap (oneAt1167.set! 1175 1.0) kinds widths modes L z 7 0 x =
        netMap oneAt1167 kinds widths modes L z 7 0 x +
          (par (oneAt1167.set! 1175 1.0) 1176 - par oneAt1167 1176) + Real.tanh 1 ∧
      Real.tanh 1 ≠ 0 := by
  have hs : 1175 < oneAt1167.size := by rw [oneAt1167_size]; omega
  have agree : ∀ i : ℕ, i < 1168 → par oneAt1167 i = par (oneAt1167.set! 1175 1.0) i :=
    fun i hi => (par_set_ne _ (by omega)).symm
  have six : ∀ j : ℕ, j < 8 → netMap (oneAt1167.set! 1175 1.0) kinds widths modes L z 6 j =
      netMap oneAt1167 kinds widths modes L z 6 j := fun j hj =>
    netMap_prefix agree L z (l := 6) le_rfl (by rw [show widths[6]!.toNat = 8 by decide]; exact hj)
  have seven : netMap oneAt1167 kinds widths modes L z 6 7 x = Real.tanh 1 := by
    rw [channel_six, Finset.sum_eq_zero fun j hj => by
        rw [oneAt1167, par_set_ne _ (by have := Finset.mem_range.mp hj; omega), par_zeros,
          zero_mul],
      oneAt1167, par_set_self _ (by rw [zeros_size]; omega), one_value, zero_add]
  refine ⟨fun i hi => by rw [Array.getElem!_set!_ne _ _ _ _ (by omega)], ?_, ?_,
    tanh_one_pos.ne'⟩
  · rw [Array.getElem!_set!_self _ _ _ hs, oneAt1167, Array.getElem!_set!_ne _ _ _ _ (by omega),
      zeros_get (by omega)]
    decide +kernel
  · have q75 : par (oneAt1167.set! 1175 1.0) (1168 + 7) = 1 := by
      rw [show (1168 + 7 : ℕ) = 1175 from rfl, par_set_self _ hs, one_value]
    have p75 : par oneAt1167 (1168 + 7) = 0 := by
      rw [show (1168 + 7 : ℕ) = 1175 from rfl, oneAt1167, par_set_ne _ (by omega), par_zeros]
    have q76 : par (oneAt1167.set! 1175 1.0) 1176 = par oneAt1167 1176 := par_set_ne _ (by omega)
    rw [output_eq, output_eq, Finset.sum_range_succ _ 7, Finset.sum_range_succ _ 7,
      Finset.sum_congr rfl fun j hj => by
        have hj := Finset.mem_range.mp hj
        rw [par_set_ne (X := oneAt1167) _ (by omega), six j (by omega)],
      six 7 (by omega), seven, q75, p75, q76]
    ring

/-- The range below 1168 of `netMap_prefix` cannot shrink to 1167: `zeros` and `oneAt1167` agree
below 1167, channel 7 lies below the width after six layers, and that channel is 0 for one and
`tanh 1 ≠ 0` for the other, for every period, input family, and point. -/
theorem fifth_bias_boundary (L : ℝ) (z : ℕ → ℝ → ℝ) (x : ℝ) :
    (∀ i : ℕ, i < 1167 → zeros[i]!.toBits = oneAt1167[i]!.toBits) ∧ 7 < widths[6]!.toNat ∧
      netMap zeros kinds widths modes L z 6 7 x = 0 ∧
      netMap oneAt1167 kinds widths modes L z 6 7 x = Real.tanh 1 ∧ Real.tanh 1 ≠ 0 := by
  refine ⟨fun i hi => by rw [oneAt1167, Array.getElem!_set!_ne _ _ _ _ (by omega)], by decide,
    ?_, ?_, tanh_one_pos.ne'⟩
  · rw [channel_six]
    simp [par_zeros]
  · rw [channel_six, Finset.sum_eq_zero fun j hj => by
        rw [oneAt1167, par_set_ne _ (by have := Finset.mem_range.mp hj; omega), par_zeros,
          zero_mul],
      oneAt1167, par_set_self _ (by rw [zeros_size]; omega), one_value, zero_add]

/-- The channel bound of `netMap_prefix` is needed: `zeros` and `zeros.set! 1176 1.0` meet the
hypothesis, channel 16 lies above the width after six layers, and that channel, whose bias in the
fifth layer is word 1176, is 0 for one and `tanh 1 ≠ 0` for the other, for every period, input
family, and point. -/
theorem channel_bound_needed (L : ℝ) (z : ℕ → ℝ → ℝ) (x : ℝ) :
    SameBelowLast zeros (zeros.set! 1176 1.0) ∧ widths[6]!.toNat ≤ 16 ∧
      netMap zeros kinds widths modes L z 6 16 x = 0 ∧
      netMap (zeros.set! 1176 1.0) kinds widths modes L z 6 16 x = Real.tanh 1 ∧
      Real.tanh 1 ≠ 0 := by
  refine ⟨sameBelowLast_set zeros_size 1.0, by decide, ?_, ?_, tanh_one_pos.ne'⟩
  · rw [channel_six]
    simp [par_zeros]
  · rw [channel_six, Finset.sum_eq_zero fun j hj => by
        rw [par_set_ne _ (by have := Finset.mem_range.mp hj; omega), par_zeros, zero_mul],
      par_set_self _ (by rw [zeros_size]; omega), one_value, zero_add]

#print axioms shift_example
#print axioms signed_zero
#print axioms last_weight_boundary
#print axioms fifth_bias_boundary
#print axioms channel_bound_needed

end LearnedBias
