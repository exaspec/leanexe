module

public import Demos.LearnedPerturbation.Interface
public import LeanExe.ProofKit.F64Bits

@[expose] public section

/-!
Tests of the perturbation theorem's statements.

`prediction_eq` states that `V` is the model of `Learned.prediction` with the forcing replaced by the
input.  `A_entry`, `A_joint_row`, `A_corner`, and their analogues for `B` state that the entries
`j, i < 8` are the paths' signed coefficients, that row 8 and column 8 are signed sums of the other
rows and columns, and that entry `(8, 8)` sums all 64 coefficients; `b_eq_multAt` writes `b` with
the multipliers that `multAt` reads for `spectralMap` at frequency `m - 16`.  `edge` is continuous on
`[0, 1]`, not continuous at 1, and differs at the two ends, and `edge_perturbation` applies the main
theorem to it.

`sharpP` has the single path `p(0) = p(16) = p(52) = p(88) = p(1128) = p(1168) = 1`: lifted channel
0, input channel 0 and output channel 0 of the Fourier layer with the pointwise weight 1 and the real
multiplier 1 at frequency 0, and row 0.  On the constant input `δ` the operator is
`tanh (2 tanh δ)` (`V_sharp`).  `sharpH` is the least admissible `H` (`sharpH_sq`), and the double
sum is 8 (`sharp_sum`), so the bound at `D = δ` is `2δ`, which `tanh (2 tanh δ)` approaches as
`δ → 0`.  `factor_sharp` states that the estimate fails with any factor below 1/4 in place of 1/4,
and `joint_row_needed` and `joint_col_needed` that it fails without the joint row or without the
joint column.  These concern the estimate over all parameter arrays; for a particular array, the
largest change of the output over admissible inputs can be much smaller than the bound.

`sharedP` has two rows with the same path and the projection weights 1 and -1, so the operator is 0
for every input (`shared_V`), the joint row's entries are 0 while the unsigned sum of the rows' entries
is 2 (`shared_A`, `shared_unsigned`), and every multiplier is 0 (`shared_B`).
-/

namespace LearnedPerturbation

set_option exponentiation.threshold 4096

open Set
open Library.Numerics.Fourier.Fno (par multAt)
open Library.Numerics.Fourier.Spectral (spectralSum)
open Library.Numerics.Integration.Fourier (coeff coeff_const)
open CodeLib.IEEE64 (value)

/-! ### The model of `Learned.prediction` -/

theorem prediction_eq (P : Array Float) :
    Library.Numerics.Poisson.Learned.prediction P = V P Library.Numerics.Poisson.Learned.forcing :=
  rfl

/-! ### Signed entries, joint row and column, and frequencies -/

theorem A_entry (P : Array Float) {j i : ℕ} (hj : j < 8) (hi : i < 8) : A P j i = a P j i := by
  unfold A
  simp only [select_of_ne (show j ≠ 8 by omega), select_of_ne (show i ≠ 8 by omega)]

theorem B_entry (P : Array Float) {j i : ℕ} (hj : j < 8) (hi : i < 8) (m : ℕ) :
    B P j i m = b P j i m := by
  unfold B
  simp only [select_of_ne (show j ≠ 8 by omega), select_of_ne (show i ≠ 8 by omega)]

theorem A_joint_row (P : Array Float) (i : ℕ) : A P 8 i = ∑ t ∈ Finset.range 8, A P t i := by
  unfold A
  rw [select_eight]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [select_of_ne (show t ≠ 8 by simp at ht; omega)]

theorem B_joint_row (P : Array Float) (i m : ℕ) :
    B P 8 i m = ∑ t ∈ Finset.range 8, B P t i m := by
  unfold B
  rw [select_eight]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [select_of_ne (show t ≠ 8 by simp at ht; omega)]

theorem A_corner (P : Array Float) :
    A P 8 8 = ∑ t ∈ Finset.range 8, ∑ s ∈ Finset.range 8, a P t s := by
  unfold A
  simp only [select_eight]

theorem B_corner (P : Array Float) (m : ℕ) :
    B P 8 8 m = ∑ t ∈ Finset.range 8, ∑ s ∈ Finset.range 8, b P t s m := by
  unfold B
  simp only [select_eight]

/-- The coefficient `b P j i m` uses the multipliers that `spectralMap` reads with `multAt` at
frequency `m - 16`. -/
theorem b_eq_multAt (P : Array Float) (j i : ℕ) {m : ℕ} (hm : m < 33) :
    b P j i m = (par P (1168 + j) : ℂ) * (par P i : ℂ) *
      ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4,
        (par P (1128 + 4 * j + c) : ℂ) *
          multAt P (72 + (c * 4 + d) * (2 * 16 + 1))
            (72 + 4 * 4 * (2 * 16 + 1) + (c * 4 + d) * (2 * 16 + 1)) 16 ((m : ℤ) - 16) *
          (par P (16 + 8 * d + i) : ℂ) := by
  unfold b
  congr 1
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
    rw [← mult_eq_multAt P c d m hm]
    rfl

/-! ### An input continuous on the closed interval only -/

/-- `t` for `t ≤ 1` and 0 above 1. -/
noncomputable def edge (t : ℝ) : ℝ := if t ≤ 1 then t else 0

theorem continuousOn_edge : ContinuousOn edge (Icc 0 1) :=
  continuousOn_id.congr fun _ ht => ite_eq_left ht.2

theorem not_continuousAt_edge : ¬ContinuousAt edge 1 := by
  intro h
  have h1 : Filter.Tendsto edge (nhdsWithin 1 (Ioi 1)) (nhds 1) := by
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    simpa [edge] using this
  have h0 : Filter.Tendsto edge (nhdsWithin 1 (Ioi 1)) (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 1 < t) => by
      simp [edge, not_le.mpr ht])
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

theorem edge_ends : edge 0 ≠ edge 1 := by
  norm_num [edge]

/-- The main theorem for `edge` and the zero input, which differ by at most 1 on `[0, 1]`. -/
theorem edge_perturbation (P : Array Float) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |V P edge x - V P (fun _ => 0) x| ≤
      1 / 4 * ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9,
        (|A P j i| + √(∑ m ∈ Finset.range 33, ‖B P j i m‖ ^ 2)) :=
  perturbation_sqrt P continuousOn_edge continuousOn_const (fun t ht => by
    rw [edge, ite_eq_left ht.2, sub_zero, abs_of_nonneg ht.1]
    exact ht.2) hx

/-! ### Arrays of given words -/

/-- The 1177 parameters with the words `w n`. -/
def ofWords (w : ℕ → UInt64) : Array Float :=
  Array.ofFn (n := 1177) fun n => Float.ofBits (w n.val)

theorem value_one : value 0x3FF0000000000000 = 1 := by
  have hs : Wasm.IEEE64.scaledValue 0x3FF0000000000000 = 2 ^ 1074 := by decide +kernel
  rw [value, hs]
  push_cast
  norm_num

theorem value_neg_one : value 0xBFF0000000000000 = -1 := by
  have hs : Wasm.IEEE64.scaledValue 0xBFF0000000000000 = -2 ^ 1074 := by decide +kernel
  rw [value, hs]
  push_cast
  norm_num

theorem value_zero : value 0 = 0 := by
  have hs : Wasm.IEEE64.scaledValue 0 = 0 := by decide +kernel
  rw [value, hs]
  simp

theorem default_bits : (default : Float).toBits = 0 := by decide +kernel

theorem par_ofWords {w : ℕ → UInt64} (hw : ∀ n, Wasm.IEEE64.isNaN (w n) = false) (n : ℕ) :
    par (ofWords w) n = if n < 1177 then value (w n) else 0 := by
  unfold par
  by_cases hn : n < 1177
  · rw [getElem!_pos (ofWords w) n (by simpa [ofWords] using hn), ite_eq_left hn]
    simp only [ofWords, Array.getElem_ofFn, LeanExe.ProofKit.F64Bits.toBits_ofBits, hw]
    rfl
  · rw [getElem!_neg (ofWords w) n (by simpa [ofWords] using hn), default_bits, value_zero,
      ite_eq_right hn]

/-! ### A single path: the factor 1/4 cannot be smaller -/

/-- The words of `sharpP`: 1 at the positions 0, 16, 52, 88, 1128, and 1168, and 0 elsewhere. -/
def sharpW (n : ℕ) : UInt64 :=
  if n = 0 ∨ n = 16 ∨ n = 52 ∨ n = 88 ∨ n = 1128 ∨ n = 1168 then 0x3FF0000000000000 else 0

def sharpP : Array Float := ofWords sharpW

theorem par_sharp (n : ℕ) :
    par sharpP n = if n = 0 ∨ n = 16 ∨ n = 52 ∨ n = 88 ∨ n = 1128 ∨ n = 1168 then 1 else 0 := by
  rw [sharpP, par_ofWords (fun n => by unfold sharpW; split_ifs <;> decide)]
  unfold sharpW
  by_cases hn : n < 1177
  · rw [ite_eq_left hn]
    split_ifs
    · exact value_one
    · exact value_zero
  · rw [ite_eq_right hn, ite_eq_right (by omega)]

theorem row_sharp {j c : ℕ} (hj : j < 9) (hc : c < 4) :
    row sharpP j c = if (j = 0 ∨ j = 8) ∧ c = 0 then 1 else 0 := by
  interval_cases j <;> interval_cases c <;>
    simp [row, select, par_sharp, Finset.sum_range_succ]

theorem col_sharp {i d : ℕ} (hi : i < 9) (hd : d < 4) :
    col sharpP i d = if (i = 0 ∨ i = 8) ∧ d = 0 then 1 else 0 := by
  interval_cases i <;> interval_cases d <;>
    simp [col, select, par_sharp, Finset.sum_range_succ]

/-- The least admissible `H` of `sharpP`. -/
noncomputable def sharpH (j i : ℕ) : ℝ := if (j = 0 ∨ j = 8) ∧ (i = 0 ∨ i = 8) then 1 else 0

theorem term_sharp {j i : ℕ} (hj : j < 9) (hi : i < 9) (o step : ℕ) :
    term sharpP j i o step = sharpH j i * par sharpP o := by
  unfold term sharpH
  by_cases hJ : j = 0 ∨ j = 8 <;> by_cases hI : i = 0 ∨ i = 8 <;>
    simp [Finset.sum_range_succ, row_sharp hj, col_sharp hi, hJ, hI]

theorem A_sharp {j i : ℕ} (hj : j < 9) (hi : i < 9) : A sharpP j i = sharpH j i := by
  rw [A_eq_term, term_sharp hj hi, par_sharp]
  norm_num

theorem sharpH_sq {j i : ℕ} (hj : j < 9) (hi : i < 9) :
    ∑ m ∈ Finset.range 33, ‖B sharpP j i m‖ ^ 2 = sharpH j i ^ 2 := by
  simp only [norm_B_sq, term_sharp hj hi, mul_pow, ← mul_add, ← Finset.mul_sum]
  have h : ∑ m ∈ Finset.range 33, (par sharpP (72 + m) ^ 2 + par sharpP (600 + m) ^ 2) = 1 := by
    simp [Finset.sum_range_succ, par_sharp]
  rw [h, mul_one]

theorem sharpH_admissible : ∀ j < 9, ∀ i < 9,
    0 ≤ sharpH j i ∧ ∑ m ∈ Finset.range 33, ‖B sharpP j i m‖ ^ 2 ≤ sharpH j i ^ 2 :=
  fun j hj i hi => ⟨by unfold sharpH; split_ifs <;> norm_num, (sharpH_sq hj hi).le⟩

theorem sharp_sum :
    ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9, (|A sharpP j i| + sharpH j i) = 8 := by
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => by
    rw [A_sharp (Finset.mem_range.mp hj) (Finset.mem_range.mp hi)]]
  simp [Finset.sum_range_succ, sharpH]
  norm_num

theorem sharp_sum_rows :
    ∑ j ∈ Finset.range 8, ∑ i ∈ Finset.range 9, (|A sharpP j i| + sharpH j i) = 4 := by
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => by
    rw [A_sharp (by simp at hj; omega) (Finset.mem_range.mp hi)]]
  simp [Finset.sum_range_succ, sharpH]
  norm_num

theorem sharp_sum_cols :
    ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 8, (|A sharpP j i| + sharpH j i) = 4 := by
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => by
    rw [A_sharp (Finset.mem_range.mp hj) (by simp at hi; omega)]]
  simp [Finset.sum_range_succ, sharpH]
  norm_num

/-- The spectral sum of a constant's coefficients keeps the mode 0 only. -/
theorem spectralSum_const (K : ℕ) (R : ℤ → ℂ) (c x : ℝ) :
    spectralSum 1 K R (coeff (fun _ => c) 1) 0 x = R 0 * c := by
  unfold spectralSum
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp [coeff_const one_pos]
  · intro k _ hk
    simp [coeff_const one_pos, hk]
  · intro h
    exact absurd (by simp) h

theorem inner_sharp (δ : ℝ) {d : ℕ} (hd : d < 4) :
    inner sharpP (fun _ => δ) d = fun _ => if d = 0 then Real.tanh δ else 0 := by
  funext t
  interval_cases d <;> simp [inner, lifted, Finset.sum_range_succ, par_sharp]

/-- On the constant input `δ`, the single path gives `tanh (2 tanh δ)`. -/
theorem V_sharp (δ x : ℝ) : V sharpP (fun _ => δ) x = Real.tanh (2 * Real.tanh δ) := by
  have hf : fourier sharpP (fun _ => δ) 0 x = 2 * Real.tanh δ := by
    unfold fourier
    simp [Finset.sum_range_succ, inner_sharp, spectralSum_const, mult, par_sharp,
      Complex.tanh_ofReal_re]
    ring
  have hp : pre sharpP (fun _ => δ) 0 x = 2 * Real.tanh δ := by
    unfold pre
    simp [Finset.sum_range_succ, par_sharp, hf]
  rw [V_eq]
  simp [Finset.sum_range_succ, par_sharp, hp]

theorem tanh_two_tanh_ge {δ : ℝ} (hδ : 0 ≤ δ) : 2 * δ - 10 * δ ^ 3 ≤ Real.tanh (2 * Real.tanh δ) := by
  have h1 := sub_cube_le_tanh hδ
  have h2 := tanh_le_self hδ
  have hy : 0 ≤ 2 * Real.tanh δ := by linarith [tanh_nonneg hδ]
  have h4 := sub_cube_le_tanh hy
  have h5 : (2 * Real.tanh δ) ^ 3 ≤ (2 * δ) ^ 3 := pow_le_pow_left₀ hy (by linarith) 3
  nlinarith

/-- The estimate with a factor `r < 1/4` in place of `1/4` fails: on `sharpP`, with the constant
inputs `δ` and 0, `D = δ`, and the least admissible `H`, the outputs differ by more. -/
theorem factor_sharp {r : ℝ} (hr : r < 1 / 4) :
    ¬∀ (P : Array Float) (f g : ℝ → ℝ) (D : ℝ) (H : ℕ → ℕ → ℝ) (x : ℝ),
      ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, |f t - g t| ≤ D) →
      (∀ j < 9, ∀ i < 9, 0 ≤ H j i ∧ ∑ m ∈ Finset.range 33, ‖B P j i m‖ ^ 2 ≤ H j i ^ 2) →
      x ∈ Icc (0 : ℝ) 1 →
      |V P f x - V P g x| ≤ r * D * ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9, (|A P j i| + H j i) := by
  intro h
  set δ : ℝ := min (1 / 10) ((1 - 4 * r) / 10)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ2 : δ ≤ (1 - 4 * r) / 10 := min_le_right _ _
  have hle := h sharpP (fun _ => δ) (fun _ => 0) δ sharpH 0 continuousOn_const continuousOn_const
    (fun t _ => by rw [sub_zero, abs_of_pos hδ0]) sharpH_admissible ⟨le_rfl, zero_le_one⟩
  rw [sharp_sum, V_sharp, V_sharp, Real.tanh_zero, mul_zero, Real.tanh_zero, sub_zero] at hle
  have hlow := tanh_two_tanh_ge hδ0.le
  have hsq : δ ^ 2 ≤ 1 / 10 * ((1 - 4 * r) / 10) := by
    rw [sq]
    exact mul_le_mul hδ1 hδ2 hδ0.le (by norm_num)
  have hcube : 10 * δ ^ 3 ≤ δ * (1 - 4 * r) / 10 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ0.le]
  have habs : Real.tanh (2 * Real.tanh δ) ≤ |Real.tanh (2 * Real.tanh δ)| := le_abs_self _
  nlinarith [mul_lt_mul_of_pos_left hr hδ0]

/-- The estimate without the joint row fails on `sharpP`. -/
theorem joint_row_needed :
    ¬∀ (P : Array Float) (f g : ℝ → ℝ) (D : ℝ) (H : ℕ → ℕ → ℝ) (x : ℝ),
      ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, |f t - g t| ≤ D) →
      (∀ j < 9, ∀ i < 9, 0 ≤ H j i ∧ ∑ m ∈ Finset.range 33, ‖B P j i m‖ ^ 2 ≤ H j i ^ 2) →
      x ∈ Icc (0 : ℝ) 1 →
      |V P f x - V P g x| ≤ D / 4 * ∑ j ∈ Finset.range 8, ∑ i ∈ Finset.range 9, (|A P j i| + H j i) := by
  intro h
  have hle := h sharpP (fun _ => 1 / 10) (fun _ => 0) (1 / 10) sharpH 0 continuousOn_const
    continuousOn_const (fun t _ => by norm_num) sharpH_admissible ⟨le_rfl, zero_le_one⟩
  rw [sharp_sum_rows, V_sharp, V_sharp, Real.tanh_zero, mul_zero, Real.tanh_zero, sub_zero] at hle
  have hlow := tanh_two_tanh_ge (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  have habs : Real.tanh (2 * Real.tanh (1 / 10)) ≤ |Real.tanh (2 * Real.tanh (1 / 10))| :=
    le_abs_self _
  norm_num at hle hlow
  linarith

/-- The estimate without the joint column fails on `sharpP`. -/
theorem joint_col_needed :
    ¬∀ (P : Array Float) (f g : ℝ → ℝ) (D : ℝ) (H : ℕ → ℕ → ℝ) (x : ℝ),
      ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, |f t - g t| ≤ D) →
      (∀ j < 9, ∀ i < 9, 0 ≤ H j i ∧ ∑ m ∈ Finset.range 33, ‖B P j i m‖ ^ 2 ≤ H j i ^ 2) →
      x ∈ Icc (0 : ℝ) 1 →
      |V P f x - V P g x| ≤ D / 4 * ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 8, (|A P j i| + H j i) := by
  intro h
  have hle := h sharpP (fun _ => 1 / 10) (fun _ => 0) (1 / 10) sharpH 0 continuousOn_const
    continuousOn_const (fun t _ => by norm_num) sharpH_admissible ⟨le_rfl, zero_le_one⟩
  rw [sharp_sum_cols, V_sharp, V_sharp, Real.tanh_zero, mul_zero, Real.tanh_zero, sub_zero] at hle
  have hlow := tanh_two_tanh_ge (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  have habs : Real.tanh (2 * Real.tanh (1 / 10)) ≤ |Real.tanh (2 * Real.tanh (1 / 10))| :=
    le_abs_self _
  norm_num at hle hlow
  linarith

/-! ### Two rows with the same path and opposite projection weights -/

/-- The words of `sharedP`: 1 at the positions 0, 16, 52, 1128, 1132, and 1168, -1 at 1169, and 0
elsewhere. -/
def sharedW (n : ℕ) : UInt64 :=
  if n = 0 ∨ n = 16 ∨ n = 52 ∨ n = 1128 ∨ n = 1132 ∨ n = 1168 then 0x3FF0000000000000
  else if n = 1169 then 0xBFF0000000000000 else 0

def sharedP : Array Float := ofWords sharedW

theorem par_shared (n : ℕ) :
    par sharedP n = if n = 0 ∨ n = 16 ∨ n = 52 ∨ n = 1128 ∨ n = 1132 ∨ n = 1168 then 1
      else if n = 1169 then -1 else 0 := by
  rw [sharedP, par_ofWords (fun n => by unfold sharedW; split_ifs <;> decide)]
  unfold sharedW
  by_cases hn : n < 1177
  · rw [ite_eq_left hn]
    split_ifs
    · exact value_one
    · exact value_neg_one
    · exact value_zero
  · rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The two rows cancel for every input. -/
theorem shared_V (f : ℝ → ℝ) (x : ℝ) : V sharedP f x = 0 := by
  have h0 : pre sharedP f 0 x = fourier sharedP f 0 x := by
    unfold pre
    simp [Finset.sum_range_succ, par_shared]
  have h1 : pre sharedP f 1 x = fourier sharedP f 0 x := by
    unfold pre
    simp [Finset.sum_range_succ, par_shared]
  rw [V_eq]
  simp [Finset.sum_range_succ, par_shared, h0, h1]

theorem row_shared {j c : ℕ} (hj : j < 9) (hc : c < 4) :
    row sharedP j c = if j = 0 ∧ c = 0 then 1 else if j = 1 ∧ c = 0 then -1 else 0 := by
  interval_cases j <;> interval_cases c <;>
    simp [row, select, par_shared, Finset.sum_range_succ]

theorem col_shared {i d : ℕ} (hi : i < 9) (hd : d < 4) :
    col sharedP i d = if (i = 0 ∨ i = 8) ∧ d = 0 then 1 else 0 := by
  interval_cases i <;> interval_cases d <;>
    simp [col, select, par_shared, Finset.sum_range_succ]

theorem term_shared {j i : ℕ} (hj : j < 9) (hi : i < 9) (o step : ℕ) :
    term sharedP j i o step = row sharedP j 0 * par sharedP o * col sharedP i 0 := by
  unfold term
  simp [Finset.sum_range_succ, row_shared hj, col_shared hi]

/-- The joint row is the signed sum of rows 0 and 1, which is 0. -/
theorem shared_A : A sharedP 0 0 = 1 ∧ A sharedP 1 0 = -1 ∧ A sharedP 8 0 = 0 ∧
    A sharedP 0 8 = 1 ∧ A sharedP 1 8 = -1 ∧ A sharedP 8 8 = 0 := by
  simp only [A_eq_term, term_shared (by norm_num : (0 : ℕ) < 9) (by norm_num : (0 : ℕ) < 9),
    term_shared (by norm_num : (1 : ℕ) < 9) (by norm_num : (0 : ℕ) < 9),
    term_shared (by norm_num : (8 : ℕ) < 9) (by norm_num : (0 : ℕ) < 9),
    term_shared (by norm_num : (0 : ℕ) < 9) (by norm_num : (8 : ℕ) < 9),
    term_shared (by norm_num : (1 : ℕ) < 9) (by norm_num : (8 : ℕ) < 9),
    term_shared (by norm_num : (8 : ℕ) < 9) (by norm_num : (8 : ℕ) < 9),
    row_shared (by norm_num : (0 : ℕ) < 9) (by norm_num : (0 : ℕ) < 4),
    row_shared (by norm_num : (1 : ℕ) < 9) (by norm_num : (0 : ℕ) < 4),
    row_shared (by norm_num : (8 : ℕ) < 9) (by norm_num : (0 : ℕ) < 4),
    col_shared (by norm_num : (0 : ℕ) < 9) (by norm_num : (0 : ℕ) < 4),
    col_shared (by norm_num : (8 : ℕ) < 9) (by norm_num : (0 : ℕ) < 4), par_shared]
  norm_num

/-- The unsigned sum of the rows' entries in column 0 is 2. -/
theorem shared_unsigned : ∑ t ∈ Finset.range 8, |a sharedP t 0| = 2 := by
  simp [Finset.sum_range_succ, a, par_shared]
  norm_num

/-- `sharedP` has no multiplier. -/
theorem shared_B {j i m : ℕ} (hj : j < 9) (hi : i < 9) (hm : m < 33) : B sharedP j i m = 0 := by
  apply Complex.ext
  · rw [B_re, term_shared hj hi, par_shared, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · rw [B_im, term_shared hj hi, par_shared, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

#print axioms perturbation
#print axioms perturbation_term
#print axioms perturbation_le
#print axioms perturbation_sqrt
#print axioms A_eq_term
#print axioms B_re
#print axioms B_im
#print axioms norm_B_sq
#print axioms sum_norm_coeff_sq_le
#print axioms sum_norm_coeff_sq_le_sq
#print axioms spectral_re_le
#print axioms tanh_sub
#print axioms V_eq
#print axioms mult_eq_multAt
#print axioms two_mul_pre_sub
#print axioms row_eq
#print axioms prediction_eq
#print axioms A_entry
#print axioms B_entry
#print axioms A_joint_row
#print axioms B_joint_row
#print axioms A_joint_col
#print axioms B_joint_col
#print axioms A_corner
#print axioms B_corner
#print axioms b_eq_multAt
#print axioms continuousOn_edge
#print axioms not_continuousAt_edge
#print axioms edge_ends
#print axioms edge_perturbation
#print axioms V_sharp
#print axioms sharpH_sq
#print axioms sharpH_admissible
#print axioms sharp_sum
#print axioms factor_sharp
#print axioms joint_row_needed
#print axioms joint_col_needed
#print axioms shared_V
#print axioms shared_A
#print axioms shared_unsigned
#print axioms shared_B

end LearnedPerturbation
