module

public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Proof
public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Accept

@[expose] public section

/-!
The error bound and the acceptance of the midpoint-radius product.  The conversion of an input
interval `[l, u]` with `α = max(|l|, |u|)` places the midpoint within `α 2^-51 + 2^-1073` of
`(l + u) / 2` (`midOf_close`) and the radius within `α 2^-49 + 2^-1072` above `(u - l) / 2`
(`conv_close`), and for `α ≤ 2^1022` both are finite (`radOf_finite`).  A radius term is at most
`mrTerm (1 + 2^-49)` plus terms below the normal range (`radTerm_le`), and the radius loop adds at
most a relative `k (1 + 2^-21) 2^-51` (`radSum_le`), so with the error-inflated dot product's
`magBound_close` and `budget_close` the radius `R` of an accepted entry exceeds the complete
uncertainty expression `Γᵢⱼ` of the exact inputs by at most
`(3 k + 96) 2^-52 Ŝᵢⱼ + (k + 1) 2^-1068`, where `Ŝᵢⱼ = Σₜ (|A|ᵢₜ + 2^-1022)(|B|ₜⱼ + 2^-1022)` and
`|A| = max(|LA|, |UA|)` entrywise (`entry_bound`).
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MidRad

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Inflated
open Library.Numerics.LinearAlgebra.Inflated.MatMul (colArr colArr_size colArr_get vec_col
  outSub_near rowColSum rowColSum_eq index_split mul_toNat)
open Library.Numerics.LinearAlgebra.Interval.Affine (rowArr rowArr_get rowArr_size row row_size
  vec_row mat)
open LeanExe.ProofKit
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### Words -/

/-- A finite word is at most the largest finite value in magnitude. -/
theorem abs_value_le_max {w : UInt64} (hw : Finite w) : |value w| ≤ 2 ^ 1024 - 2 ^ 971 := by
  have hb : F64Order.absBits w ≤ F64Order.absBits 0x7FEFFFFFFFFFFFFF := by
    rw [← F64Order.finiteBits_iff] at hw
    simp only [F64Order.finiteBits, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      F64Order.absBits_toNat] at hw
    rw [UInt64.le_iff_toNat_le, F64Order.absBits_toNat, F64Order.absBits_toNat]
    have : (0x7FEFFFFFFFFFFFFF : UInt64).toNat % 2 ^ 63 = 0x7FEFFFFFFFFFFFFF := by decide
    rw [this]
    have : (0x7FF0000000000000 : UInt64).toNat = 0x7FF0000000000000 := rfl
    omega
  have := F64Order.abs_value_mono _ _ hb
  rwa [max_word_value, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 1024 - 2 ^ 971)] at this

theorem half_value : Finite (0.5 : Float).toBits ∧ value (0.5 : Float).toBits = 1 / 2 := by
  have hb : (0.5 : Float).toBits = 0x3FE0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE0000000000000 = 2 ^ 1073 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; norm_num

/-- `x * 0.5` is finite and within `|x| 2^-54 + 2^-1075` of `x / 2`. -/
theorem half_close {x : Float} (hx : Finite x.toBits) :
    Finite (x * 0.5).toBits ∧
      |value (x * 0.5).toBits - value x.toBits / 2| ≤ |value x.toBits| / 2 ^ 54 + 1 / 2 ^ 1075 := by
  obtain ⟨fh, vh⟩ := half_value
  have hp : value x.toBits * value (0.5 : Float).toBits = value x.toBits / 2 := by rw [vh]; ring
  have hM := abs_value_le_max hx
  obtain ⟨f, e⟩ := F64TopMul.mul_real_top _ _ hx fh (by
    rw [hp, abs_div, abs_two]
    linarith [show (2 : ℝ) ^ 1024 - 2 ^ 971 < 2 * (2 ^ 1024 - 2 ^ 970) by norm_num])
  rw [unitRoundoff_eq, underflow_eq, hp, abs_div, abs_two] at e
  rw [F64Bits.toBits_mul]
  refine ⟨f, ?_⟩
  calc _ ≤ 1 / 2 ^ 53 * (|value x.toBits| / 2) + 1 / 2 ^ 1075 := e
    _ = |value x.toBits| / 2 ^ 54 + 1 / 2 ^ 1075 := by ring

/-- `|l + u| / 2` is at most `max(|l|, |u|)`. -/
theorem abs_mid_le (l u : ℝ) : |l| / 2 + |u| / 2 ≤ max |l| |u| := by
  have := le_max_left |l| |u|
  have := le_max_right |l| |u|
  linarith

/-- The midpoint of `[l, u]`, when finite, lies within `max(|l|, |u|) 2^-51 + 2^-1073` of
`(l + u) / 2`. -/
theorem midOf_close {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (hm : Finite (midOf l u).toBits) :
    |value (midOf l u).toBits - (value l.toBits + value u.toBits) / 2| ≤
      max |value l.toBits| |value u.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
  unfold midOf at hm ⊢
  rw [F64Bits.toBits_add] at hm ⊢
  obtain ⟨f1, e1⟩ := half_close fl
  obtain ⟨f2, e2⟩ := half_close fu
  have e3 := Library.Numerics.Polynomial.Rounding.add_rel f1 f2 hm
  rw [unitRoundoff_eq] at e3
  have hα := abs_mid_le (value l.toBits) (value u.toBits)
  set h1 := value (l * 0.5).toBits
  set h2 := value (u * 0.5).toBits
  have hs : |h1 + h2| ≤ max |value l.toBits| |value u.toBits| +
      (|value l.toBits| + |value u.toBits|) / 2 ^ 54 + 1 / 2 ^ 1074 := by
    have := abs_add_le h1 h2
    have := abs_sub_abs_le_abs_sub h1 (value l.toBits / 2)
    have := abs_sub_abs_le_abs_sub h2 (value u.toBits / 2)
    rw [abs_div, abs_two] at *
    linarith
  have hlu : |value l.toBits| + |value u.toBits| ≤ 2 * max |value l.toBits| |value u.toBits| := by
    linarith
  have t : |value (Wasm.IEEE64.add (l * 0.5).toBits (u * 0.5).toBits) -
      (value l.toBits + value u.toBits) / 2| ≤
      |value (Wasm.IEEE64.add (l * 0.5).toBits (u * 0.5).toBits) - (h1 + h2)| +
        |h1 - value l.toBits / 2| + |h2 - value u.toBits / 2| := by
    have := abs_sub_le (value (Wasm.IEEE64.add (l * 0.5).toBits (u * 0.5).toBits)) (h1 + h2)
      ((value l.toBits + value u.toBits) / 2)
    have := abs_add_le (h1 - value l.toBits / 2) (h2 - value u.toBits / 2)
    rw [show h1 + h2 - (value l.toBits + value u.toBits) / 2 =
      (h1 - value l.toBits / 2) + (h2 - value u.toBits / 2) by ring] at *
    linarith
  have hM0 := le_max_left |value l.toBits| |value u.toBits|
  have hl0 := abs_nonneg (value l.toBits)
  nlinarith

/-- The midpoint of `[l, u]` is finite for `max(|l|, |u|) ≤ 2^1023`. -/
theorem midOf_finite {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (h : max |value l.toBits| |value u.toBits| ≤ 2 ^ 1023) : Finite (midOf l u).toBits := by
  unfold midOf
  rw [F64Bits.toBits_add]
  obtain ⟨f1, e1⟩ := half_close fl
  obtain ⟨f2, e2⟩ := half_close fu
  have hα := abs_mid_le (value l.toBits) (value u.toBits)
  refine (F64TopPack.add_real_relative_top _ _ f1 f2 ?_).1
  have := abs_add_le (value (l * 0.5).toBits) (value (u * 0.5).toBits)
  have := abs_sub_abs_le_abs_sub (value (l * 0.5).toBits) (value l.toBits / 2)
  have := abs_sub_abs_le_abs_sub (value (u * 0.5).toBits) (value u.toBits / 2)
  have := le_max_left |value l.toBits| |value u.toBits|
  have := le_max_right |value l.toBits| |value u.toBits|
  rw [abs_div, abs_two] at *
  have : (2 : ℝ) ^ 1023 + 2 ^ 1023 / 2 ^ 53 + 1 / 2 ^ 1074 < 2 ^ 1024 - 2 ^ 970 := by norm_num
  linarith

/-- A difference of finite floats at most `2^1024 - 2^972` in magnitude, rounded and moved one step
outward, is accepted, finite, and within `|s| 2^-51 + 2^-1074` of the exact difference `s`. -/
theorem outSub_close_max (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits - value b.toBits| ≤ 2 ^ 1024 - 2 ^ 972) :
    (outSub up a b).status = 0 ∧ Finite (outSub up a b).value.toBits ∧
      |value (outSub up a b).value.toBits - (value a.toBits - value b.toBits)| ≤
        |value a.toBits - value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  set s := value a.toBits - value b.toBits
  have hT : |s| < 2 ^ 1024 - 2 ^ 970 := by
    linarith [show (2 : ℝ) ^ 1024 - 2 ^ 972 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopPack.sub_real_relative_top _ _ fa fb hT
  rw [unitRoundoff_eq] at em
  set q := value (Wasm.IEEE64.sub a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |s| := by
    have := abs_sub_abs_le_abs_sub q s
    linarith
  have hs0 := abs_nonneg s
  have hq' : |q| < 2 ^ 1024 - 2 ^ 971 := by
    have : (1 + 1 / 2 ^ 53 : ℝ) * (2 ^ 1024 - 2 ^ 972) < 2 ^ 1024 - 2 ^ 971 := by norm_num
    nlinarith
  obtain ⟨fn, dn⟩ := neighbor_close_max up fm hq'
  have o := outSub_outward up a b
  have hs : (outSub up a b).status = 0 := o.1.mpr ⟨⟨fa, fb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  refine ⟨hs, by rw [ev]; exact fn, ?_⟩
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.sub a.toBits b.toBits))) q s
  linarith

/-- `|(l + u) / 2| + (u - l) / 2 = max(|l|, |u|)` for `l ≤ u`. -/
theorem mid_rad_mag {l u : ℝ} (h : l ≤ u) : |(l + u) / 2| + (u - l) / 2 = max |l| |u| := by
  rcases le_total 0 (l + u) with hs | hs
  · rw [abs_of_nonneg (by linarith : 0 ≤ (l + u) / 2)]
    have hu : |l| ≤ |u| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ u)]; exact abs_le.mpr ⟨by linarith, h⟩
    rw [max_eq_right hu, abs_of_nonneg (by linarith : 0 ≤ u)]
    ring
  · rw [abs_of_nonpos (by linarith : (l + u) / 2 ≤ 0)]
    have hl : |u| ≤ |l| := by
      rw [abs_of_nonpos (by linarith : l ≤ 0)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [max_eq_left hl, abs_of_nonpos (by linarith : l ≤ 0)]
    ring

/-- **The rounding of the conversion.**  For finite `l ≤ u` with a finite radius, `d = |m - μ|` and
`s = r - ρ` satisfy `d ≤ s ≤ α 2^-49 + 2^-1072`, with `α = max(|l|, |u|)`. -/
theorem conv_close {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (hlu : value l.toBits ≤ value u.toBits) (hr : Finite (radOf l u).toBits) :
    |value (midOf l u).toBits - (value l.toBits + value u.toBits) / 2| ≤
        value (radOf l u).toBits - (value u.toBits - value l.toBits) / 2 ∧
      value (radOf l u).toBits - (value u.toBits - value l.toBits) / 2 ≤
        max |value l.toBits| |value u.toBits| / 2 ^ 49 + 1 / 2 ^ 1072 := by
  obtain ⟨fm, -, hc⟩ := radOf_sound hlu hr
  refine ⟨by linarith, ?_⟩
  have hd := midOf_close fl fu fm
  set d := |value (midOf l u).toBits - (value l.toBits + value u.toBits) / 2|
  set α := max |value l.toBits| |value u.toBits|
  have hρα : (value u.toBits - value l.toBits) / 2 ≤ α := by
    have := mid_rad_mag hlu
    have := abs_nonneg ((value l.toBits + value u.toBits) / 2)
    linarith
  have hρ0 : 0 ≤ (value u.toBits - value l.toBits) / 2 := by linarith
  unfold radOf at hr ⊢
  dsimp only at hr ⊢
  by_cases h : ((outSub true (midOf l u) l).status == 0 &&
      (outSub true u (midOf l u)).status == 0) = true
  · rw [ite_eq_left h] at hr ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, -, sa⟩ := outSub_accepted h.1
    obtain ⟨-, -, sb⟩ := outSub_accepted h.2
    obtain ⟨fa, -⟩ := upper sa
    obtain ⟨fb, -⟩ := upper sb
    obtain ⟨-, em⟩ := fmax_value fa fb
    rw [em]
    have na := outSub_near h.1
    have nb := outSub_near h.2
    have ha : |value (midOf l u).toBits - value l.toBits| ≤
        (value u.toBits - value l.toBits) / 2 + d := by
      have := abs_sub_le (value (midOf l u).toBits) ((value l.toBits + value u.toBits) / 2)
        (value l.toBits)
      rw [show (value l.toBits + value u.toBits) / 2 - value l.toBits =
        (value u.toBits - value l.toBits) / 2 by ring, abs_of_nonneg hρ0] at this
      linarith
    have hb : |value u.toBits - value (midOf l u).toBits| ≤
        (value u.toBits - value l.toBits) / 2 + d := by
      have := abs_sub_le (value u.toBits) ((value l.toBits + value u.toBits) / 2)
        (value (midOf l u).toBits)
      rw [show value u.toBits - (value l.toBits + value u.toBits) / 2 =
        (value u.toBits - value l.toBits) / 2 by ring, abs_of_nonneg hρ0,
        abs_sub_comm ((value l.toBits + value u.toBits) / 2)] at this
      linarith
    have ua := (abs_sub_le_iff.mp na).1
    have ub := (abs_sub_le_iff.mp nb).1
    have hd0 : 0 ≤ d := abs_nonneg _
    have hα0 : 0 ≤ α := (abs_nonneg _).trans (le_max_left _ _)
    have la := le_abs_self (value (midOf l u).toBits - value l.toBits)
    have lb := le_abs_self (value u.toBits - value (midOf l u).toBits)
    rw [sub_le_iff_le_add]
    apply max_le
    · linarith
    · linarith
  · rw [ite_eq_right h] at hr
    exact absurd hr infWord_not_finite

/-- The radius of `[l, u]` is finite for `max(|l|, |u|) ≤ 2^1022`. -/
theorem radOf_finite {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (hlu : value l.toBits ≤ value u.toBits)
    (h : max |value l.toBits| |value u.toBits| ≤ 2 ^ 1022) : Finite (radOf l u).toBits := by
  have fm := midOf_finite fl fu (h.trans (by norm_num))
  have hd := midOf_close fl fu fm
  have hρα : (value u.toBits - value l.toBits) / 2 ≤ max |value l.toBits| |value u.toBits| := by
    have := mid_rad_mag hlu
    have := abs_nonneg ((value l.toBits + value u.toBits) / 2)
    linarith
  have hρ0 : 0 ≤ (value u.toBits - value l.toBits) / 2 := by linarith
  have ha : |value (midOf l u).toBits - value l.toBits| ≤ 2 ^ 1024 - 2 ^ 972 := by
    have := abs_sub_le (value (midOf l u).toBits) ((value l.toBits + value u.toBits) / 2)
      (value l.toBits)
    rw [show (value l.toBits + value u.toBits) / 2 - value l.toBits =
      (value u.toBits - value l.toBits) / 2 by ring, abs_of_nonneg hρ0] at this
    have : (2 : ℝ) ^ 1022 + 2 ^ 1022 + 2 ^ 1022 / 2 ^ 51 + 1 / 2 ^ 1073 ≤ 2 ^ 1024 - 2 ^ 972 := by
      norm_num
    linarith
  have hb : |value u.toBits - value (midOf l u).toBits| ≤ 2 ^ 1024 - 2 ^ 972 := by
    have := abs_sub_le (value u.toBits) ((value l.toBits + value u.toBits) / 2)
      (value (midOf l u).toBits)
    rw [show value u.toBits - (value l.toBits + value u.toBits) / 2 =
      (value u.toBits - value l.toBits) / 2 by ring, abs_of_nonneg hρ0,
      abs_sub_comm ((value l.toBits + value u.toBits) / 2)] at this
    have : (2 : ℝ) ^ 1022 + 2 ^ 1022 + 2 ^ 1022 / 2 ^ 51 + 1 / 2 ^ 1073 ≤ 2 ^ 1024 - 2 ^ 972 := by
      norm_num
    linarith
  obtain ⟨sa, fa, -⟩ := outSub_close_max true fm fl ha
  obtain ⟨sb, fb, -⟩ := outSub_close_max true fu fm hb
  unfold radOf
  dsimp only
  have c : ((outSub true (midOf l u) l).status == 0 && (outSub true u (midOf l u)).status == 0) =
      true := by simp [sa, sb]
  rw [ite_eq_left c]
  exact (fmax_value fa fb).1

/-! ### The terms of the product -/

/-- **The rounding of the conversion in the radius of a term.**  For computed midpoints and radii
within `s ≤ α 2^-49 + 2^-1072` of exact ones whose intervals they contain, the computed
`mrTerm` exceeds the exact one by at most `(α₁ + 2^-1022)(α₂ + 2^-1022) 2^-46`, with
`α = |μ| + ρ`. -/
theorem mrTerm_close {μ₁ ρ₁ m₁ r₁ μ₂ ρ₂ m₂ r₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hd₁ : |m₁ - μ₁| ≤ r₁ - ρ₁) (hs₁ : r₁ - ρ₁ ≤ (|μ₁| + ρ₁) / 2 ^ 49 + 1 / 2 ^ 1072)
    (hd₂ : |m₂ - μ₂| ≤ r₂ - ρ₂) (hs₂ : r₂ - ρ₂ ≤ (|μ₂| + ρ₂) / 2 ^ 49 + 1 / 2 ^ 1072) :
    mrTerm m₁ r₁ m₂ r₂ ≤ mrTerm μ₁ ρ₁ μ₂ ρ₂ +
      (|μ₁| + ρ₁ + 1 / 2 ^ 1022) * (|μ₂| + ρ₂ + 1 / 2 ^ 1022) / 2 ^ 46 := by
  unfold mrTerm
  set s₁ := r₁ - ρ₁
  set s₂ := r₂ - ρ₂
  set α₁ := |μ₁| + ρ₁
  set α₂ := |μ₂| + ρ₂
  have hs₁0 : 0 ≤ s₁ := (abs_nonneg _).trans hd₁
  have hs₂0 : 0 ≤ s₂ := (abs_nonneg _).trans hd₂
  have hm₁ : |m₁| ≤ |μ₁| + s₁ := by
    have := abs_sub_abs_le_abs_sub m₁ μ₁; linarith
  have hm₂ : |m₂| ≤ |μ₂| + s₂ := by
    have := abs_sub_abs_le_abs_sub m₂ μ₂; linarith
  have hr₂ : r₂ = ρ₂ + s₂ := by ring
  have hr₁ : r₁ = ρ₁ + s₁ := by ring
  have hμ₁ := abs_nonneg μ₁
  have hμ₂ := abs_nonneg μ₂
  have e₁ : |m₁| * r₂ ≤ (|μ₁| + s₁) * (ρ₂ + s₂) := by
    rw [hr₂]; exact mul_le_mul_of_nonneg_right hm₁ (by linarith)
  have e₂ : r₁ * (|m₂| + r₂) ≤ (ρ₁ + s₁) * (|μ₂| + s₂ + (ρ₂ + s₂)) := by
    rw [hr₁, hr₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b₁ : α₁ * s₂ ≤ α₁ * (α₂ / 2 ^ 49 + 1 / 2 ^ 1072) :=
    mul_le_mul_of_nonneg_left hs₂ (by positivity)
  have b₂ : s₁ * α₂ ≤ (α₁ / 2 ^ 49 + 1 / 2 ^ 1072) * α₂ :=
    mul_le_mul_of_nonneg_right hs₁ (by positivity)
  have b₃ : s₁ * s₂ ≤ (α₁ / 2 ^ 49 + 1 / 2 ^ 1072) * (α₂ / 2 ^ 49 + 1 / 2 ^ 1072) :=
    mul_le_mul hs₁ hs₂ hs₂0 (by positivity)
  have p₁ : |μ₁| * s₂ ≤ α₁ * s₂ := mul_le_mul_of_nonneg_right (by linarith) hs₂0
  have p₂ : ρ₁ * s₂ ≤ α₁ * s₂ := mul_le_mul_of_nonneg_right (by linarith) hs₂0
  have p₃ : s₁ * |μ₂| ≤ s₁ * α₂ := mul_le_mul_of_nonneg_left (by linarith) hs₁0
  have p₄ : s₁ * ρ₂ ≤ s₁ * α₂ := mul_le_mul_of_nonneg_left (by linarith) hs₁0
  have hα₁ : 0 ≤ α₁ := by positivity
  have hα₂ : 0 ≤ α₂ := by positivity
  have hαα : 0 ≤ α₁ * α₂ := mul_nonneg hα₁ hα₂
  nlinarith

/-- A computed midpoint and radius within the bounds of `conv_close` give
`|m| + r ≤ (α + 2^-1022)(1 + 2^-48)`. -/
theorem magr_le {μ ρ m r : ℝ} (hd : |m - μ| ≤ r - ρ)
    (hs : r - ρ ≤ (|μ| + ρ) / 2 ^ 49 + 1 / 2 ^ 1072) :
    |m| + r ≤ (|μ| + ρ + 1 / 2 ^ 1022) * (1 + 1 / 2 ^ 48) := by
  have := abs_sub_abs_le_abs_sub m μ
  have := abs_nonneg μ
  nlinarith

/-- The product of two magnitudes of `magr_le`. -/
theorem magr_mul_le {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A * (1 + 1 / 2 ^ 48))
    (hB : b ≤ B * (1 + 1 / 2 ^ 48)) : a * b ≤ A * B * (1 + 1 / 2 ^ 46) := by
  have hA0 : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  calc a * b ≤ A * (1 + 1 / 2 ^ 48) * (B * (1 + 1 / 2 ^ 48)) :=
        mul_le_mul hA hB hb (by positivity)
    _ = A * B * (1 + 1 / 2 ^ 48) ^ 2 := by ring
    _ ≤ A * B * (1 + 1 / 2 ^ 46) :=
        mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg hA0 hB0)

/-- An accepted radius term is at most `mrTerm (1 + 2^-49) + ra 2^-1072 + 2^-1071`, for radii
`ra, rb ≥ 0`. -/
theorem radTerm_le {a ra b rb : Float} (h : (radTerm a ra b rb).status = 0)
    (hra : 0 ≤ value ra.toBits) (hrb : 0 ≤ value rb.toBits) :
    value (radTerm a ra b rb).value.toBits ≤
      mrTerm (value a.toBits) (value ra.toBits) (value b.toBits) (value rb.toBits) *
        (1 + 1 / 2 ^ 49) + value ra.toBits / 2 ^ 1072 + 1 / 2 ^ 1071 := by
  unfold radTerm at h ⊢
  dsimp only at h ⊢
  by_cases c1 : ((outMul true a.abs rb).status == 0 && (outAdd true b.abs rb).status == 0) = true
  swap
  · rw [ite_eq_right c1] at h; exact absurd h (by decide)
  rw [ite_eq_left c1] at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at c1
  by_cases c2 : ((outMul true ra (outAdd true b.abs rb).value).status == 0) = true
  swap
  · rw [ite_eq_right c2] at h; exact absurd h (by decide)
  rw [ite_eq_left c2] at h ⊢
  simp only [beq_iff_eq] at c2
  have nx := outMul_near c1.1
  have ny := outAdd_near c1.2
  have nz := outMul_near c2
  have nv := outAdd_near h
  obtain ⟨-, -, sy⟩ := outAdd_accepted c1.2
  obtain ⟨-, by'⟩ := upper sy
  obtain ⟨-, -, sx⟩ := outMul_accepted c1.1
  obtain ⟨-, bx⟩ := upper sx
  obtain ⟨-, -, sz⟩ := outMul_accepted c2
  obtain ⟨-, bz⟩ := upper sz
  rw [abs_value] at nx ny by' bx
  set A := |value a.toBits|
  set B := |value b.toBits|
  set ρa := value ra.toBits
  set ρb := value rb.toBits
  set vx := value (outMul true a.abs rb).value.toBits
  set vy := value (outAdd true b.abs rb).value.toBits
  set vz := value (outMul true ra (outAdd true b.abs rb).value).value.toBits
  set v := value (outAdd true (outMul true a.abs rb).value
    (outMul true ra (outAdd true b.abs rb).value).value).value.toBits
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hAb : 0 ≤ A * ρb := mul_nonneg hA hrb
  have hy0 : 0 ≤ B + ρb := by linarith
  rw [abs_of_nonneg hAb] at nx
  rw [abs_of_nonneg hy0] at ny
  have hvy0 : 0 ≤ vy := hy0.trans by'
  have hzv : 0 ≤ ρa * vy := mul_nonneg hra hvy0
  rw [abs_of_nonneg hzv] at nz
  have hvx0 : 0 ≤ vx := hAb.trans bx
  have hvz0 : 0 ≤ vz := hzv.trans bz
  rw [abs_of_nonneg (add_nonneg hvx0 hvz0)] at nv
  have ux := (abs_sub_le_iff.mp nx).1
  have uy := (abs_sub_le_iff.mp ny).1
  have uz := (abs_sub_le_iff.mp nz).1
  have uv := (abs_sub_le_iff.mp nv).1
  have hvy : vy ≤ (B + ρb) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by linarith
  have hρvy : ρa * vy ≤ ρa * ((B + ρb) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) :=
    mul_le_mul_of_nonneg_left hvy hra
  have hvz : vz ≤ ρa * (B + ρb) * (1 + 1 / 2 ^ 51) ^ 2 + ρa / 2 ^ 1074 * (1 + 1 / 2 ^ 51) +
      1 / 2 ^ 1073 := by nlinarith
  have hvx : vx ≤ A * ρb * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 := by linarith
  have hM : 0 ≤ ρa * (B + ρb) := mul_nonneg hra hy0
  show v ≤ (A * ρb + ρa * (B + ρb)) * (1 + 1 / 2 ^ 49) + ρa / 2 ^ 1072 + 1 / 2 ^ 1071
  nlinarith

/-- A radius term of finite operands with `|a| rb ≤ 2^1021`, `|b| + rb ≤ 2^1023`, and
`ra (|b| + rb) ≤ 2^1021`, for radii `ra, rb ≥ 0`, is accepted and finite. -/
theorem radTerm_accepts {a ra b rb : Float} (fa : Finite a.toBits) (fra : Finite ra.toBits)
    (fb : Finite b.toBits) (frb : Finite rb.toBits) (hra : 0 ≤ value ra.toBits)
    (hrb : 0 ≤ value rb.toBits) (hx : |value a.toBits| * value rb.toBits ≤ 2 ^ 1021)
    (hy : |value b.toBits| + value rb.toBits ≤ 2 ^ 1023)
    (hz : value ra.toBits * (|value b.toBits| + value rb.toBits) ≤ 2 ^ 1021) :
    (radTerm a ra b rb).status = 0 ∧ Finite (radTerm a ra b rb).value.toBits := by
  have hA := abs_nonneg (value a.toBits)
  have hB := abs_nonneg (value b.toBits)
  have hAb : 0 ≤ |value a.toBits| * value rb.toBits := mul_nonneg hA hrb
  obtain ⟨sx, fx, dx⟩ := outMul_close_top true (abs_finite fa) frb (by
    rw [abs_value, abs_of_nonneg hAb]; linarith [show (2 : ℝ) ^ 1021 ≤ 2 ^ 1022 by norm_num])
  obtain ⟨sy, fy, dy⟩ := outAdd_close_max true (abs_finite fb) frb (by
    rw [abs_value, abs_of_nonneg (by linarith)]
    linarith [show (2 : ℝ) ^ 1023 ≤ 2 ^ 1024 - 2 ^ 972 by norm_num])
  rw [abs_value] at dx dy
  rw [abs_of_nonneg hAb] at dx
  rw [abs_of_nonneg (by linarith : 0 ≤ |value b.toBits| + value rb.toBits)] at dy
  have hMa := abs_value_le_max fra
  rw [abs_of_nonneg hra] at hMa
  have uy := (abs_sub_le_iff.mp dy).1
  obtain ⟨-, -, sy'⟩ := outAdd_accepted sy
  obtain ⟨-, by'⟩ := upper sy'
  rw [abs_value] at by'
  set vy := value (outAdd true b.abs rb).value.toBits
  have hvy0 : 0 ≤ vy := by linarith
  have hρvy : value ra.toBits * vy ≤ 2 ^ 1022 := by
    have : value ra.toBits * vy ≤ value ra.toBits *
        ((|value b.toBits| + value rb.toBits) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) :=
      mul_le_mul_of_nonneg_left (by linarith) hra
    have : value ra.toBits / 2 ^ 1074 ≤ (2 ^ 1024 - 2 ^ 971) / 2 ^ 1074 :=
      div_le_div_of_nonneg_right hMa (by positivity)
    have : (2 : ℝ) ^ 1021 * (1 + 1 / 2 ^ 51) + (2 ^ 1024 - 2 ^ 971) / 2 ^ 1074 ≤ 2 ^ 1022 := by
      norm_num
    nlinarith
  obtain ⟨sz, fz, dz⟩ := outMul_close_top true fra fy (by
    rw [abs_of_nonneg (mul_nonneg hra hvy0)]; exact hρvy)
  rw [abs_of_nonneg (mul_nonneg hra hvy0)] at dz
  have ux := (abs_sub_le_iff.mp dx).1
  have uz := (abs_sub_le_iff.mp dz).1
  have lx := (abs_sub_le_iff.mp dx).2
  have lz := (abs_sub_le_iff.mp dz).2
  obtain ⟨-, -, sx'⟩ := outMul_accepted sx
  obtain ⟨-, bx'⟩ := upper sx'
  rw [abs_value] at bx'
  obtain ⟨-, -, sz'⟩ := outMul_accepted sz
  obtain ⟨-, bz'⟩ := upper sz'
  obtain ⟨sv, fv, -⟩ := outAdd_close_max true fx fz (by
    have : 0 ≤ value (outMul true a.abs rb).value.toBits := hAb.trans bx'
    have : 0 ≤ value (outMul true ra (outAdd true b.abs rb).value).value.toBits :=
      (mul_nonneg hra hvy0).trans bz'
    rw [abs_of_nonneg (by linarith)]
    have : (2 : ℝ) ^ 1021 * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 + 2 ^ 1022 * (1 + 1 / 2 ^ 51) +
        1 / 2 ^ 1073 ≤ 2 ^ 1024 - 2 ^ 972 := by norm_num
    nlinarith)
  unfold radTerm
  dsimp only
  have c1 : ((outMul true a.abs rb).status == 0 && (outAdd true b.abs rb).status == 0) = true := by
    simp [sx, sy]
  have c2 : ((outMul true ra (outAdd true b.abs rb).value).status == 0) = true := by simp [sz]
  rw [ite_eq_left c1, ite_eq_left c2]
  exact ⟨sv, fv⟩

/-! ### The radius loop -/

/-- The value of radius term `t`. -/
noncomputable def termVal (w rw z rz : Array Float) (t : ℕ) : ℝ :=
  value (radTerm w[t]! rw[t]! z[t]! rz[t]!).value.toBits

/-- The sum of the values of the first `k` radius terms. -/
noncomputable def termSum (w rw z rz : Array Float) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k, termVal w rw z rz t

/-- An accepted state of `radSum` after `k` terms has accepted terms so far, and its value lies
between their sum `Y` and `Y (1 + k (1 + 2^-21) 2^-51) + k 2^-1073`. -/
def RadLe (w rw z rz : Array Float) (k : ℕ) (s : Checked) : Prop :=
  s.status = 0 → (∀ t < k, (radTerm w[t]! rw[t]! z[t]! rz[t]!).status = 0) ∧
    termSum w rw z rz k ≤ value s.value.toBits ∧
    value s.value.toBits ≤
      termSum w rw z rz k * (1 + k * (1 + 1 / 2 ^ 21) / 2 ^ 51) + k / 2 ^ 1073

/-- **The radius sum, from above.**  An accepted `radSum` of at most `2^29` terms with radii
`rw, rz ≥ 0` is at most `Y (1 + n (1 + 2^-21) 2^-51) + n 2^-1073`, for the sum `Y` of its terms: each
outward step adds at most `2^-51` of its sum. -/
theorem radSum_le {w rw z rz : Array Float} (hw : w.size ≤ 2 ^ 29)
    (hrw : ∀ t < w.size, Finite rw[t]!.toBits → 0 ≤ value rw[t]!.toBits)
    (hrz : ∀ t < w.size, Finite rz[t]!.toBits → 0 ≤ value rz[t]!.toBits)
    (h : (radSum w rw z rz).status = 0) :
    (∀ t < w.size, (radTerm w[t]! rw[t]! z[t]! rz[t]!).status = 0) ∧
      termSum w rw z rz w.size ≤ value (radSum w rw z rz).value.toBits ∧
      value (radSum w rw z rz).value.toBits ≤
        termSum w rw z rz w.size * (1 + w.size * (1 + 1 / 2 ^ 21) / 2 ^ 51) +
          w.size / 2 ^ 1073 := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hw (by norm_num)
  unfold radSum at h ⊢
  have := LeanExe.Dialect.loop_induction (n := w.size.toUInt64) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun t s =>
      let u := radTerm w[t.toNat]! rw[t.toNat]! z[t.toNat]! rz[t.toNat]!
      if s.status == 0 && u.status == 0 then outAdd true s.value u.value else rejectedChecked)
    (RadLe w rw z rz)
    (fun _ => ⟨fun t ht => absurd ht (Nat.not_lt_zero _),
      by simp [termSum, zero_lit_value.2], by simp [termSum, zero_lit_value.2]⟩)
    (fun k s hk ih hs => by
      rw [toNat_toUInt64 hw64] at hk
      simp only [ofNat_toNat (hk.trans hw64)] at hs ⊢
      obtain ⟨ss, ts, hs', he⟩ := addUp_accepted hs
      rw [he]
      obtain ⟨hacc, lo, hi⟩ := ih ss
      obtain ⟨-, f2, -, f4, -, tb⟩ := radTerm_ge ts (hrw k hk)
      have ht0 : 0 ≤ termVal w rw z rz k := by
        have := hrw k hk f2
        have := hrz k hk f4
        unfold termVal
        refine le_trans ?_ tb
        unfold mrTerm
        have := abs_nonneg (value w[k]!.toBits)
        have := abs_nonneg (value z[k]!.toBits)
        positivity
      have hY0 : 0 ≤ termSum w rw z rz k :=
        Finset.sum_nonneg fun t ht => by
          obtain ⟨-, f2', -, f4', -, tb'⟩ := radTerm_ge (hacc t (Finset.mem_range.mp ht))
            (hrw t (by have := Finset.mem_range.mp ht; omega))
          have := hrw t (by have := Finset.mem_range.mp ht; omega) f2'
          have := hrz t (by have := Finset.mem_range.mp ht; omega) f4'
          unfold termVal
          refine le_trans ?_ tb'
          unfold mrTerm
          have := abs_nonneg (value w[t]!.toBits)
          have := abs_nonneg (value z[t]!.toBits)
          positivity
      obtain ⟨-, -, so⟩ := outAdd_accepted hs'
      obtain ⟨-, b⟩ := upper so
      have nv := outAdd_near hs'
      have hs0 : 0 ≤ value s.value.toBits := hY0.trans lo
      have ht0' : 0 ≤ value (radTerm w[k]! rw[k]! z[k]! rz[k]!).value.toBits := ht0
      rw [abs_of_nonneg (add_nonneg hs0 ht0')] at nv
      have uv := (abs_sub_le_iff.mp nv).1
      have hk29 : (k : ℝ) ≤ 2 ^ 29 := by exact_mod_cast (hk.le.trans hw)
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
        · exact hacc t ht
        · subst ht; exact ts
      · rw [termSum, Finset.sum_range_succ]
        rw [termSum] at lo
        unfold termVal at *
        linarith
      · rw [termSum, Finset.sum_range_succ, Nat.cast_succ]
        rw [termSum] at hi hY0
        unfold termVal at *
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        set Y := ∑ x ∈ Finset.range k, value (radTerm w[x]! rw[x]! z[x]! rz[x]!).value.toBits
        set y := value (radTerm w[k]! rw[k]! z[k]! rz[k]!).value.toBits
        have e1 : Y * k ≤ Y * 2 ^ 29 := mul_le_mul_of_nonneg_left hk29 hY0
        have e2 : 0 ≤ y * k := mul_nonneg ht0 hk0
        have e3 : (k : ℝ) / 2 ^ 1124 ≤ 1 / 2 ^ 1074 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have e4 : value s.value.toBits * (1 + 1 / 2 ^ 51) ≤
            (Y * (1 + k * (1 + 1 / 2 ^ 21) / 2 ^ 51) + k / 2 ^ 1073) * (1 + 1 / 2 ^ 51) :=
          mul_le_mul_of_nonneg_right hi (by positivity)
        have e5 : Y * k * (1 + 1 / 2 ^ 21) / 2 ^ 102 ≤ Y / 2 ^ 72 := by
          have : Y * k * (1 + 1 / 2 ^ 21) ≤ Y * 2 ^ 29 * (1 + 1 / 2 ^ 21) :=
            mul_le_mul_of_nonneg_right e1 (by positivity)
          have : Y * 2 ^ 29 * (1 + 1 / 2 ^ 21) / 2 ^ 102 ≤ Y / 2 ^ 72 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith [div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 102)]
        have e6 : 0 ≤ y * k * (1 + 1 / 2 ^ 21) := by positivity
        linarith)
  rw [toNat_toUInt64 hw64] at this
  exact this h

/-- The state of `radSum` after `k` accepted terms whose values sum to `Y_k`: accepted, finite,
and within `k (Y_k 2^-49 + 2^-1071)` of `Y_k`. -/
def RadClose (w rw z rz : Array Float) (k : ℕ) (s : Checked) : Prop :=
  s.status = 0 ∧ Finite s.value.toBits ∧
    |value s.value.toBits - termSum w rw z rz k| ≤ k * (termSum w rw z rz k / 2 ^ 49 + 1 / 2 ^ 1071)

/-- **Acceptance of the radius sum.**  For at most `2^29` accepted finite terms of values `≥ 0`
whose sum is at most `2^1021`, `radSum` is accepted, finite, and within `n (Y 2^-49 + 2^-1071)` of
the sum `Y`. -/
theorem radSum_close {w rw z rz : Array Float} (hn : w.size ≤ 2 ^ 29)
    (ht : ∀ t < w.size, (radTerm w[t]! rw[t]! z[t]! rz[t]!).status = 0 ∧
      Finite (radTerm w[t]! rw[t]! z[t]! rz[t]!).value.toBits ∧ 0 ≤ termVal w rw z rz t)
    (hm : termSum w rw z rz w.size ≤ 2 ^ 1021) :
    RadClose w rw z rz w.size (radSum w rw z rz) := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  have hmono : ∀ k ≤ w.size, termSum w rw z rz k ≤ termSum w rw z rz w.size := fun k hk =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun t htm _ =>
      (ht t (Finset.mem_range.mp htm)).2.2
  have hnn : ∀ k ≤ w.size, 0 ≤ termSum w rw z rz k := fun k hk =>
    Finset.sum_nonneg fun t h => (ht t (by have := Finset.mem_range.mp h; omega)).2.2
  unfold radSum
  have := LeanExe.Dialect.loop_induction (n := w.size.toUInt64) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun t s =>
      let u := radTerm w[t.toNat]! rw[t.toNat]! z[t.toNat]! rz[t.toNat]!
      if s.status == 0 && u.status == 0 then outAdd true s.value u.value else rejectedChecked)
    (RadClose w rw z rz) ⟨rfl, zero_lit_value.1, by simp [termSum, zero_lit_value.2]⟩
    (fun k s hk h => by
      rw [toNat_toUInt64 hw64] at hk
      simp only [ofNat_toNat (hk.trans hw64)]
      obtain ⟨ss, fs, ds⟩ := h
      obtain ⟨ts, ft, t0⟩ := ht k hk
      have hS0 := hnn k hk.le
      have hSn : termSum w rw z rz (k + 1) ≤ 2 ^ 1021 := (hmono (k + 1) hk).trans hm
      rw [termSum, Finset.sum_range_succ] at hSn
      have hk29 : k < 2 ^ 29 := lt_of_lt_of_le hk hn
      have dt : |value (radTerm w[k]! rw[k]! z[k]! rz[k]!).value.toBits - termVal w rw z rz k| ≤
          termVal w rw z rz k / 2 ^ 51 + 1 / 2 ^ 1073 := by
        have e : value (radTerm w[k]! rw[k]! z[k]! rz[k]!).value.toBits = termVal w rw z rz k := rfl
        rw [e, sub_self, abs_zero]
        exact add_nonneg (div_nonneg t0 (by positivity)) (by positivity)
      have hxy := step_sum_bound hk29 hS0 (abs_of_nonneg hS0).le (abs_of_nonneg t0).le ds dt
      obtain ⟨s1, f1, d1⟩ := outAdd_close_top true fs ft (by
        unfold termSum at hxy hS0; unfold termVal at *; nlinarith)
      have hc : (s.status == 0 && (radTerm w[k]! rw[k]! z[k]! rz[k]!).status == 0) = true := by
        simp [ss, ts]
      simp only [hc, ite_true]
      refine ⟨s1, f1, ?_⟩
      rw [termSum, Finset.sum_range_succ, Nat.cast_succ]
      exact step_dist hk29 hS0 (abs_of_nonneg hS0).le (abs_of_nonneg t0).le ds dt d1)
  rw [toNat_toUInt64 hw64] at this
  exact this

/-! ### The radius of an entry -/

/-- **The arithmetic of the radius**, over plain reals: the bounds of the radius terms, the radius
loop, the magnitude bound, the error bound, and the final rounding give
`R ≤ Γ + (3 k + 96) 2^-52 Ŝ + (k + 1) 2^-1068`. -/
theorem radius_arith {kk Γ Γt Sh Y G P Pb E R γ : ℝ} (hk1 : 1 ≤ kk) (hk : kk ≤ 2 ^ 29)
    (hΓ0 : 0 ≤ Γ) (hΓS : Γ ≤ Sh) (hΓt : Γt ≤ Γ + Sh / 2 ^ 46)
    (hY : Y ≤ Γt * (1 + 1 / 2 ^ 49) + Sh / 2 ^ 49 + kk / 2 ^ 1071)
    (hG : G ≤ Y * (1 + kk * (1 + 1 / 2 ^ 21) / 2 ^ 51) + kk / 2 ^ 1073)
    (hP : P ≤ Sh * (1 + 1 / 2 ^ 46))
    (hPb : Pb ≤ P + kk * (P / 2 ^ 49 + 1 / 2 ^ 1071)) (hPb0 : 0 ≤ Pb)
    (hγ : γ ≤ kk * (1 + 1 / 2 ^ 23) / 2 ^ 53)
    (hE : E ≤ (γ * Pb + kk / 2 ^ 1074) * (1 + 1 / 2 ^ 49) + Pb / 2 ^ 1072 + 1 / 2 ^ 1071)
    (hR : R ≤ (G + E) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) :
    R ≤ Γ + (3 * kk + 96) / 2 ^ 52 * Sh + (kk + 1) / 2 ^ 1068 := by
  have hS0 : 0 ≤ Sh := hΓ0.trans hΓS
  have hk0 : 0 ≤ kk := by linarith
  have kS : kk * Sh ≤ 2 ^ 29 * Sh := mul_le_mul_of_nonneg_right hk hS0
  have kk2 : kk * kk ≤ 2 ^ 29 * kk := mul_le_mul_of_nonneg_right hk hk0
  have kkS : kk * kk * Sh ≤ 2 ^ 29 * kk * Sh :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hk0) hS0
  have kS0 : 0 ≤ kk * Sh := mul_nonneg hk0 hS0
  -- the radius terms
  have hY' : Y ≤ Γ + Sh * (11 / 2 ^ 49) + kk / 2 ^ 1071 := by linarith
  have hY0 : Y * (kk * (1 + 1 / 2 ^ 21) / 2 ^ 51) ≤
      (Γ + Sh * (11 / 2 ^ 49) + kk / 2 ^ 1071) * (kk * (1 + 1 / 2 ^ 21) / 2 ^ 51) :=
    mul_le_mul_of_nonneg_right hY' (by positivity)
  have hΓk : Γ * kk ≤ Sh * kk := mul_le_mul_of_nonneg_right hΓS hk0
  -- the radius loop
  have hG' : G ≤ Γ + Sh * (11 / 2 ^ 49) + Sh * kk * (1 + 1 / 2 ^ 21) / 2 ^ 51 + Sh / 2 ^ 66 +
      kk / 2 ^ 1070 := by
    have e : (Γ + Sh * (11 / 2 ^ 49) + kk / 2 ^ 1071) * (kk * (1 + 1 / 2 ^ 21) / 2 ^ 51) =
        Γ * kk * (1 + 1 / 2 ^ 21) / 2 ^ 51 + Sh * kk * 11 * (1 + 1 / 2 ^ 21) / 2 ^ 100 +
          kk * kk * (1 + 1 / 2 ^ 21) / 2 ^ 1122 := by ring
    rw [e] at hY0
    linarith
  -- the magnitude and error bounds
  have hkP : kk * P ≤ kk * (Sh * (1 + 1 / 2 ^ 46)) := mul_le_mul_of_nonneg_left hP hk0
  have hPb' : Pb ≤ Sh * (1 + 1 / 2 ^ 46) + kk * Sh * (1 + 1 / 2 ^ 46) / 2 ^ 49 + kk / 2 ^ 1071 := by
    linarith
  have hγPb : γ * Pb ≤ kk * (1 + 1 / 2 ^ 23) / 2 ^ 53 * Pb := mul_le_mul_of_nonneg_right hγ hPb0
  have hkPb : kk * (1 + 1 / 2 ^ 23) / 2 ^ 53 * Pb ≤ kk * (1 + 1 / 2 ^ 23) / 2 ^ 53 *
      (Sh * (1 + 1 / 2 ^ 46) + kk * Sh * (1 + 1 / 2 ^ 46) / 2 ^ 49 + kk / 2 ^ 1071) :=
    mul_le_mul_of_nonneg_left hPb' (by positivity)
  have hγPb' : γ * Pb ≤ kk * Sh * (1 / 2 ^ 53 + 1 / 2 ^ 71) + kk / 2 ^ 1094 := by
    have e : kk * (1 + 1 / 2 ^ 23) / 2 ^ 53 * (Sh * (1 + 1 / 2 ^ 46) +
        kk * Sh * (1 + 1 / 2 ^ 46) / 2 ^ 49 + kk / 2 ^ 1071) =
        kk * Sh * ((1 + 1 / 2 ^ 23) * (1 + 1 / 2 ^ 46)) / 2 ^ 53 +
        kk * kk * Sh * ((1 + 1 / 2 ^ 23) * (1 + 1 / 2 ^ 46)) / 2 ^ 102 +
        kk * kk * (1 + 1 / 2 ^ 23) / 2 ^ 1124 := by ring
    rw [e] at hkPb
    linarith
  have hPbS : Pb ≤ Sh * 2 + kk / 2 ^ 1071 := by linarith
  have hE' : E ≤ kk * Sh * (1 / 2 ^ 53 + 1 / 2 ^ 70) + Sh / 2 ^ 1071 + kk / 2 ^ 1072 +
      1 / 2 ^ 1070 := by
    have : γ * Pb * (1 / 2 ^ 49) ≤ (kk * Sh * (1 / 2 ^ 53 + 1 / 2 ^ 71) + kk / 2 ^ 1094) *
        (1 / 2 ^ 49) := mul_le_mul_of_nonneg_right hγPb' (by positivity)
    linarith
  -- the final rounding
  have hGE : G + E ≤ Γ + Sh * (11 / 2 ^ 49) + Sh * kk * (1 + 1 / 2 ^ 21) / 2 ^ 51 +
      kk * Sh * (1 / 2 ^ 53 + 1 / 2 ^ 70) + Sh / 2 ^ 65 + kk / 2 ^ 1069 + 1 / 2 ^ 1070 := by
    linarith
  have hGE2 : (G + E) * (1 / 2 ^ 51) ≤ (Γ + Sh * (11 / 2 ^ 49) +
      Sh * kk * (1 + 1 / 2 ^ 21) / 2 ^ 51 + kk * Sh * (1 / 2 ^ 53 + 1 / 2 ^ 70) + Sh / 2 ^ 65 +
      kk / 2 ^ 1069 + 1 / 2 ^ 1070) * (1 / 2 ^ 51) :=
    mul_le_mul_of_nonneg_right hGE (by positivity)
  have e : (3 * kk + 96) / 2 ^ 52 * Sh = kk * Sh * 6 / 2 ^ 53 + Sh * 12 / 2 ^ 49 := by ring
  rw [e]
  linarith

/-! ### The inputs as reals -/

/-- The exact midpoint of input interval `e` of `[lo, hi]`. -/
noncomputable def muE (lo hi : Array Float) (e : ℕ) : ℝ :=
  (value lo[e]!.toBits + value hi[e]!.toBits) / 2

/-- The exact radius of input interval `e` of `[lo, hi]`. -/
noncomputable def rhoE (lo hi : Array Float) (e : ℕ) : ℝ :=
  (value hi[e]!.toBits - value lo[e]!.toBits) / 2

/-- The magnitude `max(|lo[e]|, |hi[e]|)` of input interval `e`, plus `2^-1022`. -/
noncomputable def magE (lo hi : Array Float) (e : ℕ) : ℝ :=
  max |value lo[e]!.toBits| |value hi[e]!.toBits| + 1 / 2 ^ 1022

/-- The conversion of input interval `e`, in the terms of `mrTerm_close`. -/
theorem conv_facts {lo hi : Array Float} {e : ℕ} (fl : Finite lo[e]!.toBits)
    (fu : Finite hi[e]!.toBits) (hlu : value lo[e]!.toBits ≤ value hi[e]!.toBits)
    (hr : Finite (radOf lo[e]! hi[e]!).toBits) :
    0 ≤ rhoE lo hi e ∧
      |value (midOf lo[e]! hi[e]!).toBits - muE lo hi e| ≤
        value (radOf lo[e]! hi[e]!).toBits - rhoE lo hi e ∧
      value (radOf lo[e]! hi[e]!).toBits - rhoE lo hi e ≤
        (|muE lo hi e| + rhoE lo hi e) / 2 ^ 49 + 1 / 2 ^ 1072 ∧
      |muE lo hi e| + rhoE lo hi e + 1 / 2 ^ 1022 = magE lo hi e := by
  obtain ⟨c1, c2⟩ := conv_close fl fu hlu hr
  have hm := mid_rad_mag hlu
  unfold muE rhoE magE
  refine ⟨by linarith, c1, ?_, by rw [hm]⟩
  rw [hm]
  exact c2

/-- The bounds of one term of an entry, from the conversions of its two input intervals. -/
theorem term_facts {ma ra mb rb μa ρa μb ρb A B : ℝ} (hρa : 0 ≤ ρa)
    (hda : |ma - μa| ≤ ra - ρa) (hsa : ra - ρa ≤ (|μa| + ρa) / 2 ^ 49 + 1 / 2 ^ 1072)
    (hA : |μa| + ρa + 1 / 2 ^ 1022 = A) (hρb : 0 ≤ ρb)
    (hdb : |mb - μb| ≤ rb - ρb) (hsb : rb - ρb ≤ (|μb| + ρb) / 2 ^ 49 + 1 / 2 ^ 1072)
    (hB : |μb| + ρb + 1 / 2 ^ 1022 = B) :
    mrTerm ma ra mb rb ≤ mrTerm μa ρa μb ρb + A * B / 2 ^ 46 ∧
      (|ma| + ra) * (|mb| + rb) ≤ A * B * (1 + 1 / 2 ^ 46) ∧
      ra / 2 ^ 1072 ≤ A * B / 2 ^ 49 ∧
      0 ≤ mrTerm μa ρa μb ρb ∧ mrTerm μa ρa μb ρb ≤ A * B ∧ 0 ≤ ra ∧ 0 ≤ rb ∧
      |ma| * |mb| ≤ (|ma| + ra) * (|mb| + rb) := by
  have c := mrTerm_close hρa hρb hda hsa hdb hsb
  rw [hA, hB] at c
  have la := magr_le hda hsa
  have lb := magr_le hdb hsb
  rw [hA] at la
  rw [hB] at lb
  have hra : 0 ≤ ra := by linarith [abs_nonneg (ma - μa)]
  have hrb : 0 ≤ rb := by linarith [abs_nonneg (mb - μb)]
  have hma := abs_nonneg ma
  have hmb := abs_nonneg mb
  have hμa := abs_nonneg μa
  have hμb := abs_nonneg μb
  have hA0 : 1 / 2 ^ 1022 ≤ A := by linarith
  have hB0 : 1 / 2 ^ 1022 ≤ B := by linarith
  refine ⟨c, magr_mul_le (by positivity) (by positivity) la lb, ?_, ?_, ?_, hra, hrb, ?_⟩
  · have hra2 : ra ≤ 2 * A := by nlinarith
    have : A * (1 / 2 ^ 1022) ≤ A * B := mul_le_mul_of_nonneg_left hB0 (by linarith)
    nlinarith
  · unfold mrTerm; positivity
  · unfold mrTerm
    have : (|μa| + ρa) * (|μb| + ρb) ≤ A * B :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    nlinarith
  · exact mul_le_mul (by linarith) (by linarith) hmb (by linarith)

/-- **The error bound of an entry.**  For valid input and an accepted entry `(i, j)` of
`1 ≤ k ≤ 2^29` terms, its radius `R` exceeds the complete uncertainty expression
`Γᵢⱼ = Σₜ mrTerm μAᵢₜ ρAᵢₜ μBₜⱼ ρBₜⱼ` of the exact inputs by at most
`(3 k + 96) 2^-52 Ŝᵢⱼ + (k + 1) 2^-1068`, with `Ŝᵢⱼ = Σₜ (|A|ᵢₜ + 2^-1022)(|B|ₜⱼ + 2^-1022)`. -/
theorem entry_bound {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat) {i j : ℕ} (hix : i < m.toNat)
    (hj : j < p.toNat) (hk0 : 0 < k.toNat) (hk : k.toNat ≤ 2 ^ 29)
    (hs : (mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
      (colRad Blo Bhi k p j)).status = 0) :
    value (mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
        (colRad Blo Bhi k p j)).rad.toBits ≤
      ∑ t ∈ Finset.range k.toNat, mrTerm (muE Alo Ahi (i * k.toNat + t))
          (rhoE Alo Ahi (i * k.toNat + t)) (muE Blo Bhi (t * p.toNat + j))
          (rhoE Blo Bhi (t * p.toNat + j)) +
        (3 * k.toNat + 96) / 2 ^ 52 * ∑ t ∈ Finset.range k.toNat,
          magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) +
        (k.toNat + 1) / 2 ^ 1068 := by
  set w := rowMid Alo Ahi m k i
  set rw := rowRad Alo Ahi m k i
  set z := colMid Blo Bhi k p j
  set rz := colRad Blo Bhi k p j
  obtain ⟨s1, s2, s3, s4⟩ := rowcol_size Alo Ahi Blo Bhi m k p i j
  have hw64 : w.size < 2 ^ 64 := by rw [s1]; exact k.toNat_lt
  have hAe : ∀ t < k.toNat, i * k.toNat + t < m.toNat * k.toNat := fun t ht => by
    calc i * k.toNat + t < i * k.toNat + k.toNat := by omega
      _ = (i + 1) * k.toNat := by ring
      _ ≤ m.toNat * k.toNat := Nat.mul_le_mul_right _ hix
  have hBe : ∀ t < k.toNat, t * p.toNat + j < k.toNat * p.toNat := fun t ht => by
    calc t * p.toNat + j < t * p.toNat + p.toNat := by omega
      _ = (t + 1) * p.toNat := by ring
      _ ≤ k.toNat * p.toNat := Nat.mul_le_mul_right _ ht
  have vA := fun t (ht : t < k.toNat) => hV.2.2.2.2.2.2.2.1 _ (hAe t ht)
  have vB := fun t (ht : t < k.toNat) => hV.2.2.2.2.2.2.2.2 _ (hBe t ht)
  rcases mrCore_cases hw64 hs with ⟨h0, -⟩ | ⟨-, hn, hms, hml, hes, hgs, hrs, -, -, he⟩
  · rw [s1] at h0; omega
  have hrw : ∀ t < w.size, Finite rw[t]!.toBits → 0 ≤ value rw[t]!.toBits := fun t ht hf => by
    rw [s1] at ht
    rw [(rowcol_get hV hix hj ht).2.1] at hf ⊢
    exact (radOf_sound (vA t ht).2.2 hf).2.1
  have hrz : ∀ t < w.size, Finite rz[t]!.toBits → 0 ≤ value rz[t]!.toBits := fun t ht hf => by
    rw [s1] at ht
    rw [(rowcol_get hV hix hj ht).2.2.2] at hf ⊢
    exact (radOf_sound (vB t ht).2.2 hf).2.1
  obtain ⟨-, hf, -⟩ := radSum_ge hw64 hrw hgs
  obtain ⟨hacc, hYG, hGY⟩ := radSum_le (by rw [s1]; omega) hrw hrz hgs
  rw [s1] at hf hYG hGY hacc
  -- the facts of each term
  have F : ∀ t < k.toNat,
      mrTerm (val w t) (val rw t) (val z t) (val rz t) ≤
          mrTerm (muE Alo Ahi (i * k.toNat + t)) (rhoE Alo Ahi (i * k.toNat + t))
            (muE Blo Bhi (t * p.toNat + j)) (rhoE Blo Bhi (t * p.toNat + j)) +
          magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) / 2 ^ 46 ∧
        (|val w t| + val rw t) * (|val z t| + val rz t) ≤
          magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) * (1 + 1 / 2 ^ 46) ∧
        val rw t / 2 ^ 1072 ≤
          magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) / 2 ^ 49 ∧
        0 ≤ mrTerm (muE Alo Ahi (i * k.toNat + t)) (rhoE Alo Ahi (i * k.toNat + t))
          (muE Blo Bhi (t * p.toNat + j)) (rhoE Blo Bhi (t * p.toNat + j)) ∧
        mrTerm (muE Alo Ahi (i * k.toNat + t)) (rhoE Alo Ahi (i * k.toNat + t))
          (muE Blo Bhi (t * p.toNat + j)) (rhoE Blo Bhi (t * p.toNat + j)) ≤
          magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) ∧
        0 ≤ val rw t ∧ 0 ≤ val rz t ∧
        |val w t| * |val z t| ≤ (|val w t| + val rw t) * (|val z t| + val rz t) := fun t ht => by
    obtain ⟨g1, g2, g3, g4⟩ := rowcol_get hV hix hj ht
    obtain ⟨-, fr1, -, fr2⟩ := hf t ht
    rw [g2] at fr1
    rw [g4] at fr2
    obtain ⟨ρa, da, sa, ma⟩ := conv_facts (vA t ht).1 (vA t ht).2.1 (vA t ht).2.2 fr1
    obtain ⟨ρb, db, sb, mb⟩ := conv_facts (vB t ht).1 (vB t ht).2.1 (vB t ht).2.2 fr2
    simp only [val]
    rw [g1, g2, g3, g4]
    exact term_facts ρa da sa ma ρb db sb mb
  -- the sums
  set Γ := ∑ t ∈ Finset.range k.toNat, mrTerm (muE Alo Ahi (i * k.toNat + t))
    (rhoE Alo Ahi (i * k.toNat + t)) (muE Blo Bhi (t * p.toNat + j)) (rhoE Blo Bhi (t * p.toNat + j))
  set Sh := ∑ t ∈ Finset.range k.toNat,
    magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j)
  have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg fun t h => (F t (Finset.mem_range.mp h)).2.2.2.1
  have hΓS : Γ ≤ Sh := Finset.sum_le_sum fun t h => (F t (Finset.mem_range.mp h)).2.2.2.2.1
  have hΓt : radReal w rw z rz k.toNat ≤ Γ + Sh / 2 ^ 46 := by
    unfold radReal
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t h => (F t (Finset.mem_range.mp h)).1
  have hY : termSum w rw z rz k.toNat ≤
      radReal w rw z rz k.toNat * (1 + 1 / 2 ^ 49) + Sh / 2 ^ 49 + k.toNat / 2 ^ 1071 := by
    unfold termSum radReal
    rw [Finset.sum_mul, Finset.sum_div]
    have e : (k.toNat : ℝ) / 2 ^ 1071 = ∑ _t ∈ Finset.range k.toNat, (1 : ℝ) / 2 ^ 1071 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t h => ?_
    have ht := Finset.mem_range.mp h
    obtain ⟨-, -, r3, -, -, r6, r7, -⟩ := F t ht
    have := radTerm_le (hacc t ht) r6 r7
    unfold termVal
    simp only [val] at r3 ⊢
    linarith
  have hP : magSum w z z k.toNat ≤ Sh * (1 + 1 / 2 ^ 46) := by
    unfold magSum
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t h => ?_
    obtain ⟨-, r2, -, -, -, -, -, r8⟩ := F t (Finset.mem_range.mp h)
    rw [max_self]
    linarith
  have hP0 := magSum_nonneg w z z k.toNat
  -- the magnitude bound and the error bound
  have hfz : ∀ t < w.size, Finite z[t]!.toBits ∧ Finite z[t]!.toBits := fun t ht => by
    rw [s1] at ht; exact ⟨(hf t ht).2.2.1, (hf t ht).2.2.1⟩
  obtain ⟨fPb, hPPb⟩ := magBound_ge hw64 hfz hms
  rw [s1] at hPPb
  have hPb21 := hml fPb
  have hP21 : magSum w z z w.size ≤ 2 ^ 1021 := by rw [s1]; linarith
  obtain ⟨-, -, dPb⟩ := magBound_close (by rw [s1]; exact hk)
    (fun t ht => by rw [s1] at ht; exact ⟨(hf t ht).1, (hf t ht).2.2.1, (hf t ht).2.2.1⟩) hP21
  rw [s1] at dPb
  have hn' : (w.size.toUInt64).toNat = k.toNat := by rw [toNat_toUInt64 hw64, s1]
  have hP0b : 0 ≤ value (magBound w z z).value.toBits := hP0.trans hPPb
  obtain ⟨-, fE, hE⟩ := budget_close (n := w.size.toUInt64) (by rw [hn']; exact hk0)
    (by rw [hn']; exact hk) fPb hP0b hPb21
  rw [hn'] at hE
  obtain ⟨-, hE0⟩ := budget_ge (n := w.size.toUInt64) (by rw [hn']; omega) hP0b hes
  rw [hn'] at hE0
  have hγ : (k.toNat : ℝ) / (2 ^ 53 - k.toNat) ≤ k.toNat * (1 + 1 / 2 ^ 23) / 2 ^ 53 := by
    have : (k.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hk
    have h0 : (0 : ℝ) ≤ k.toNat := Nat.cast_nonneg _
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  -- the radius
  have hR := outAdd_near hrs
  have hx : (mrCore w rw z rz).rad = (radius w rw z rz).value := by rw [he]
  rw [hx]
  have hG0 : 0 ≤ value (radSum w rw z rz).value.toBits := by
    have : 0 ≤ termSum w rw z rz k.toNat := Finset.sum_nonneg fun t h => by
      have ht := Finset.mem_range.mp h
      obtain ⟨-, f2, -, f4, -, tb⟩ := radTerm_ge (hacc t ht) (hrw t (by rw [s1]; exact ht))
      obtain ⟨-, -, -, -, -, r6, r7, -⟩ := F t ht
      unfold termVal
      refine le_trans ?_ tb
      unfold mrTerm
      have := abs_nonneg (value w[t]!.toBits)
      have := abs_nonneg (value z[t]!.toBits)
      simp only [val] at r6 r7
      positivity
    linarith
  have hE00 : 0 ≤ value (errBound w z z).value.toBits := by
    have : 0 ≤ (k.toNat : ℝ) / (2 ^ 53 - k.toNat) * value (magBound w z z).value.toBits := by
      have : (k.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hk
      exact mul_nonneg (div_nonneg (by positivity) (by linarith)) hP0b
    have : (0 : ℝ) ≤ k.toNat / 2 ^ 1074 := by positivity
    exact le_trans (by linarith) hE0
  have hGE0 : 0 ≤ value (radSum w rw z rz).value.toBits + value (errBound w z z).value.toBits := by
    linarith
  rw [abs_of_nonneg hGE0] at hR
  have hR' := (abs_sub_le_iff.mp hR).1
  have hk1 : (1 : ℝ) ≤ k.toNat := by exact_mod_cast hk0
  have hkr : (k.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hk
  have hR'' : value (radius w rw z rz).value.toBits ≤ (value (radSum w rw z rz).value.toBits +
      value (errBound w z z).value.toBits) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by
    have e : value (radius w rw z rz).value.toBits = value (outAdd true (radSum w rw z rz).value
        (errBound w z z).value).value.toBits := rfl
    rw [e]
    linarith
  have hPb' : value (magBound w z z).value.toBits ≤ magSum w z z k.toNat +
      k.toNat * (magSum w z z k.toNat / 2 ^ 49 + 1 / 2 ^ 1071) := by
    have := (abs_sub_le_iff.mp dPb).1
    linarith
  exact radius_arith hk1 hkr hΓ0 hΓS hΓt hY hGY hP hPb' hP0b hγ hE hR''

/-! ### The words, the rejection, and the acceptance of an entry -/

/-- **The order of the midpoint sum.**  The midpoint of an accepted entry of `1 ≤ k` terms is
`midFold`, the left-to-right sum of the products of the midpoint words. -/
theorem entry_mid {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat) {i j : ℕ} (hix : i < m.toNat)
    (hj : j < p.toNat) (hk0 : 0 < k.toNat)
    (hs : (mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
      (colRad Blo Bhi k p j)).status = 0) :
    (mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
      (colRad Blo Bhi k p j)).mid = midFold Alo Ahi Blo Bhi k.toNat p.toNat i j := by
  obtain ⟨s1, -, s3, -⟩ := rowcol_size Alo Ahi Blo Bhi m k p i j
  have hw64 : (rowMid Alo Ahi m k i).size < 2 ^ 64 := by rw [s1]; exact k.toNat_lt
  have hrw : ∀ t < (rowMid Alo Ahi m k i).size, Finite (rowRad Alo Ahi m k i)[t]!.toBits →
      0 ≤ value (rowRad Alo Ahi m k i)[t]!.toBits := fun t ht hf => by
    rw [s1] at ht
    rw [(rowcol_get hV hix hj ht).2.1] at hf ⊢
    have hAe : i * k.toNat + t < m.toNat * k.toNat := by
      calc i * k.toNat + t < i * k.toNat + k.toNat := by omega
        _ = (i + 1) * k.toNat := by ring
        _ ≤ m.toNat * k.toNat := Nat.mul_le_mul_right _ hix
    exact (radOf_sound (hV.2.2.2.2.2.2.2.1 _ hAe).2.2 hf).2.1
  obtain ⟨-, -, -, -, em, -⟩ :=
    mrCore_accepted hw64 (by rw [s3, s1]) hrw (by rw [s1]; exact hk0) hs
  rw [em]
  show selDot false (row (midArr Alo Ahi (m * k)) k.toNat i)
    (colArr (midArr Blo Bhi (k * p)) j p.toNat k.toNat)
    (colArr (midArr Blo Bhi (k * p)) j p.toNat k.toNat) = _
  rw [← rowColSum_eq false _ _ _ k.toNat_lt]
  unfold rowColSum midFold
  refine List.foldl_ext _ _ _ fun acc t ht => ?_
  have ht' := List.mem_range.mp ht
  obtain ⟨hm, hk, hp, -⟩ := hV
  have h1 : i * k.toNat + t < (m * k).toNat := by
    rw [mul_toNat hm hk]
    calc i * k.toNat + t < i * k.toNat + k.toNat := by omega
      _ = (i + 1) * k.toNat := by ring
      _ ≤ m.toNat * k.toNat := Nat.mul_le_mul_right _ hix
  have h2 : t * p.toNat + j < (k * p).toNat := by
    rw [mul_toNat hk hp]
    calc t * p.toNat + j < t * p.toNat + p.toNat := by omega
      _ = (t + 1) * p.toNat := by ring
      _ ≤ k.toNat * p.toNat := Nat.mul_le_mul_right _ ht'
  rw [midArr_get _ _ h1, midArr_get _ _ h2]
  simp only [ite_self]
  rfl

/-- **The magnitude test of an entry.**  An accepted entry has
`Σₜ |mid Aᵢₜ| |mid Bₜⱼ| ≤ 2^1021` for the midpoint words `midOf`, the premise of `dot_bound`. -/
theorem entry_mag {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat) {i j : ℕ} (hix : i < m.toNat)
    (hj : j < p.toNat)
    (hs : (mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
      (colRad Blo Bhi k p j)).status = 0) :
    ∑ t ∈ Finset.range k.toNat,
      |value (midOf Alo[i * k.toNat + t]! Ahi[i * k.toNat + t]!).toBits| *
        |value (midOf Blo[t * p.toNat + j]! Bhi[t * p.toNat + j]!).toBits| ≤ 2 ^ 1021 := by
  obtain ⟨s1, -, -, -⟩ := rowcol_size Alo Ahi Blo Bhi m k p i j
  have hw64 : (rowMid Alo Ahi m k i).size < 2 ^ 64 := by rw [s1]; exact k.toNat_lt
  rcases mrCore_cases hw64 hs with ⟨h0, -⟩ | ⟨-, -, hms, hml, -, hgs, -, -, -, -⟩
  · rw [s1] at h0; rw [h0]; simp
  have hAe : ∀ t < k.toNat, i * k.toNat + t < m.toNat * k.toNat := fun t ht => by
    calc i * k.toNat + t < i * k.toNat + k.toNat := by omega
      _ = (i + 1) * k.toNat := by ring
      _ ≤ m.toNat * k.toNat := Nat.mul_le_mul_right _ hix
  have hrw : ∀ t < (rowMid Alo Ahi m k i).size, Finite (rowRad Alo Ahi m k i)[t]!.toBits →
      0 ≤ value (rowRad Alo Ahi m k i)[t]!.toBits := fun t ht hf => by
    rw [s1] at ht
    rw [(rowcol_get hV hix hj ht).2.1] at hf ⊢
    exact (radOf_sound (hV.2.2.2.2.2.2.2.1 _ (hAe t ht)).2.2 hf).2.1
  obtain ⟨-, hf, -⟩ := radSum_ge hw64 hrw hgs
  obtain ⟨fm, hle⟩ := magBound_ge hw64 (fun t ht => ⟨(hf t ht).2.2.1, (hf t ht).2.2.1⟩) hms
  have h21 := hml fm
  rw [s1] at hle
  refine le_trans (le_of_eq ?_) (hle.trans h21)
  unfold magSum
  refine Finset.sum_congr rfl fun t h => ?_
  obtain ⟨g1, -, g3, -⟩ := rowcol_get hV hix hj (Finset.mem_range.mp h)
  simp only [val, max_self]
  rw [g1, g3]

/-- `mrTerm m r m' r'` is at most `(|m| + r)(|m'| + r')` for radii `r, r' ≥ 0`. -/
theorem mrTerm_le_mag (ma ra mb rb : ℝ) :
    mrTerm ma ra mb rb ≤ (|ma| + ra) * (|mb| + rb) := by
  unfold mrTerm
  have := mul_nonneg (abs_nonneg ma) (abs_nonneg mb)
  nlinarith

/-- **Acceptance of an entry.**  For valid input, `k ≤ 2^29`, input intervals of row `i` and
column `j` whose ends are at most `2^1022` in magnitude, and
`Σₜ |A|ᵢₜ |B|ₜⱼ ≤ 2^1021 (1 - 2^-19)` with `|A| = max(|Alo|, |Ahi|)`, the entry is accepted. -/
theorem entry_accepts {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat) {i j : ℕ} (hix : i < m.toNat)
    (hj : j < p.toNat) (hk : k.toNat ≤ 2 ^ 29)
    (hα : ∀ t < k.toNat,
      max |value Alo[i * k.toNat + t]!.toBits| |value Ahi[i * k.toNat + t]!.toBits| ≤ 2 ^ 1022 ∧
        max |value Blo[t * p.toNat + j]!.toBits| |value Bhi[t * p.toNat + j]!.toBits| ≤ 2 ^ 1022)
    (hS : ∑ t ∈ Finset.range k.toNat,
      max |value Alo[i * k.toNat + t]!.toBits| |value Ahi[i * k.toNat + t]!.toBits| *
        max |value Blo[t * p.toNat + j]!.toBits| |value Bhi[t * p.toNat + j]!.toBits| ≤
          2 ^ 1021 * (1 - 1 / 2 ^ 19)) :
    (mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
      (colRad Blo Bhi k p j)).status = 0 := by
  set w := rowMid Alo Ahi m k i
  set rw := rowRad Alo Ahi m k i
  set z := colMid Blo Bhi k p j
  set rz := colRad Blo Bhi k p j
  obtain ⟨s1, s2, s3, s4⟩ := rowcol_size Alo Ahi Blo Bhi m k p i j
  rcases Nat.eq_zero_or_pos k.toNat with h0 | hk0
  · rw [mrCore_zero (by rw [s1, h0])]
  have hw64 : w.size < 2 ^ 64 := by rw [s1]; exact k.toNat_lt
  have hAe : ∀ t < k.toNat, i * k.toNat + t < m.toNat * k.toNat := fun t ht => by
    calc i * k.toNat + t < i * k.toNat + k.toNat := by omega
      _ = (i + 1) * k.toNat := by ring
      _ ≤ m.toNat * k.toNat := Nat.mul_le_mul_right _ hix
  have hBe : ∀ t < k.toNat, t * p.toNat + j < k.toNat * p.toNat := fun t ht => by
    calc t * p.toNat + j < t * p.toNat + p.toNat := by omega
      _ = (t + 1) * p.toNat := by ring
      _ ≤ k.toNat * p.toNat := Nat.mul_le_mul_right _ ht
  have vA := fun t (ht : t < k.toNat) => hV.2.2.2.2.2.2.2.1 _ (hAe t ht)
  have vB := fun t (ht : t < k.toNat) => hV.2.2.2.2.2.2.2.2 _ (hBe t ht)
  -- the conversions
  have C : ∀ t < k.toNat,
      Finite w[t]!.toBits ∧ Finite rw[t]!.toBits ∧ Finite z[t]!.toBits ∧ Finite rz[t]!.toBits ∧
      (|val w t| + val rw t) * (|val z t| + val rz t) ≤
          magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) * (1 + 1 / 2 ^ 46) ∧
        val rw t / 2 ^ 1072 ≤
          magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) / 2 ^ 49 ∧
        0 ≤ val rw t ∧ 0 ≤ val rz t ∧
        |val w t| * |val z t| ≤ (|val w t| + val rw t) * (|val z t| + val rz t) ∧
        |val z t| + val rz t ≤ 2 ^ 1023 ∧
        0 ≤ magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) := fun t ht => by
    obtain ⟨g1, g2, g3, g4⟩ := rowcol_get hV hix hj ht
    have fra := radOf_finite (vA t ht).1 (vA t ht).2.1 (vA t ht).2.2 (hα t ht).1
    have frb := radOf_finite (vB t ht).1 (vB t ht).2.1 (vB t ht).2.2 (hα t ht).2
    have fma := (radOf_sound (vA t ht).2.2 fra).1
    have fmb := (radOf_sound (vB t ht).2.2 frb).1
    obtain ⟨ρa, da, sa, ma⟩ := conv_facts (vA t ht).1 (vA t ht).2.1 (vA t ht).2.2 fra
    obtain ⟨ρb, db, sb, mb⟩ := conv_facts (vB t ht).1 (vB t ht).2.1 (vB t ht).2.2 frb
    obtain ⟨-, r2, r3, -, -, r6, r7, r8⟩ := term_facts ρa da sa ma ρb db sb mb
    have lb := magr_le db sb
    rw [mb] at lb
    have hmb : magE Blo Bhi (t * p.toNat + j) ≤ 2 ^ 1022 + 1 / 2 ^ 1022 := by
      unfold magE; linarith [(hα t ht).2]
    have hma0 : 0 ≤ magE Alo Ahi (i * k.toNat + t) := by unfold magE; positivity
    have hmb0 : 0 ≤ magE Blo Bhi (t * p.toNat + j) := by unfold magE; positivity
    simp only [val]
    rw [g1, g2, g3, g4]
    refine ⟨fma, fra, fmb, frb, r2, r3, r6, r7, r8, ?_, mul_nonneg hma0 hmb0⟩
    have : (2 ^ 1022 + 1 / 2 ^ 1022 : ℝ) * (1 + 1 / 2 ^ 48) ≤ 2 ^ 1023 := by norm_num
    linarith
  set Sh := ∑ t ∈ Finset.range k.toNat,
    magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j)
  have hSh : Sh ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 19) + 2 ^ 31 := by
    have : Sh ≤ ∑ t ∈ Finset.range k.toNat,
        (max |value Alo[i * k.toNat + t]!.toBits| |value Ahi[i * k.toNat + t]!.toBits| *
          max |value Blo[t * p.toNat + j]!.toBits| |value Bhi[t * p.toNat + j]!.toBits| + 4) := by
      refine Finset.sum_le_sum fun t h => ?_
      have ht := Finset.mem_range.mp h
      have h1 := (hα t ht).1
      have h2 := (hα t ht).2
      have h1' := (abs_nonneg _).trans (le_max_left |value Alo[i * k.toNat + t]!.toBits|
        |value Ahi[i * k.toNat + t]!.toBits|)
      have h2' := (abs_nonneg _).trans (le_max_left |value Blo[t * p.toNat + j]!.toBits|
        |value Bhi[t * p.toNat + j]!.toBits|)
      unfold magE
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have : (k.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hk
    linarith
  have hterm : ∀ t < k.toNat, magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) ≤
      Sh := fun t ht =>
    Finset.single_le_sum (f := fun t => magE Alo Ahi (i * k.toNat + t) *
      magE Blo Bhi (t * p.toNat + j)) (fun t h => (C t (Finset.mem_range.mp h)).2.2.2.2.2.2.2.2.2.2)
      (Finset.mem_range.mpr ht)
  have hSlim : Sh * (1 + 1 / 2 ^ 46) ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20) := by
    have : (2 ^ 1021 * (1 - 1 / 2 ^ 19) + 2 ^ 31 : ℝ) * (1 + 1 / 2 ^ 46) ≤
        2 ^ 1021 * (1 - 1 / 2 ^ 20) := by norm_num
    linarith
  have hSh0 : 0 ≤ Sh := Finset.sum_nonneg fun t h =>
    (C t (Finset.mem_range.mp h)).2.2.2.2.2.2.2.2.2.2
  -- the magnitude bound
  have hP : magSum w z z k.toNat ≤ Sh * (1 + 1 / 2 ^ 46) := by
    unfold magSum
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t h => ?_
    obtain ⟨-, -, -, -, r2, -, -, -, r8, -⟩ := C t (Finset.mem_range.mp h)
    rw [max_self]
    linarith
  have hP0 := magSum_nonneg w z z k.toNat
  have hv : Valid w z z := ⟨by rw [s3, s1], by rw [s3, s1], fun t ht => by
    rw [s1] at ht
    exact ⟨(C t ht).1, (C t ht).2.2.1, (C t ht).2.2.1, le_rfl⟩⟩
  have hn29 : w.size ≤ 2 ^ 29 := by rw [s1]; exact hk
  have hP21 : magSum w z z w.size ≤ 2 ^ 1021 := by
    rw [s1]; linarith [show (2 : ℝ) ^ 1021 * (1 - 1 / 2 ^ 20) ≤ 2 ^ 1021 by norm_num]
  obtain ⟨ms, fm, dm⟩ := magBound_close hn29
    (fun t ht => ⟨(hv.2.2 t ht).1, (hv.2.2 t ht).2.1, (hv.2.2 t ht).2.2.1⟩) hP21
  rw [s1] at dm
  have hkr : (k.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k.toNat := by exact_mod_cast hk0
  have hmv : value (magBound w z z).value.toBits ≤ 2 ^ 1021 := by
    have := (abs_sub_le_iff.mp dm).1
    have := mul_le_mul_of_nonneg_right hkr
      (by positivity : (0 : ℝ) ≤ magSum w z z k.toNat / 2 ^ 49 + 1 / 2 ^ 1071)
    linarith
  have hn' : (w.size.toUInt64).toNat = k.toNat := by rw [toNat_toUInt64 hw64, s1]
  have hPb0 : 0 ≤ value (magBound w z z).value.toBits := by
    have := (abs_sub_le_iff.mp dm).2
    obtain ⟨-, hge⟩ := magBound_ge hw64 (fun t ht => ⟨(hv.2.2 t ht).2.1, (hv.2.2 t ht).2.2.1⟩) ms
    rw [s1] at hge
    linarith
  obtain ⟨es, fe, hE⟩ := budget_close (n := w.size.toUInt64) (by rw [hn']; exact hk0)
    (by rw [hn']; exact hk) fm hPb0 hmv
  rw [hn'] at hE
  have hγ : (k.toNat : ℝ) / (2 ^ 53 - k.toNat) ≤ 1 / 2 ^ 23 := gamma_le hkr
  have hγ0 : 0 ≤ (k.toNat : ℝ) / (2 ^ 53 - k.toNat) := gamma_nonneg hkr (by linarith)
  have hEb : value (budget w.size.toUInt64 (magBound w z z).value).value.toBits ≤ 2 ^ 999 := by
    have : (k.toNat : ℝ) / (2 ^ 53 - k.toNat) * value (magBound w z z).value.toBits ≤
        1 / 2 ^ 23 * 2 ^ 1021 := mul_le_mul hγ hmv hPb0 (by positivity)
    have : (k.toNat : ℝ) / 2 ^ 1074 ≤ 2 ^ 29 / 2 ^ 1074 := by
      apply div_le_div_of_nonneg_right hkr (by positivity)
    linarith
  have hE0 : 0 ≤ value (budget w.size.toUInt64 (magBound w z z).value).value.toBits := by
    obtain ⟨-, hge⟩ := budget_ge (n := w.size.toUInt64) (by rw [hn']; omega) hPb0 es
    rw [hn'] at hge
    have : 0 ≤ (k.toNat : ℝ) / (2 ^ 53 - k.toNat) * value (magBound w z z).value.toBits :=
      mul_nonneg hγ0 hPb0
    have : (0 : ℝ) ≤ k.toNat / 2 ^ 1074 := by positivity
    linarith
  -- the radius terms
  have T : ∀ t < k.toNat, (radTerm w[t]! rw[t]! z[t]! rz[t]!).status = 0 ∧
      Finite (radTerm w[t]! rw[t]! z[t]! rz[t]!).value.toBits ∧ 0 ≤ termVal w rw z rz t ∧
      termVal w rw z rz t ≤ magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) *
        (1 + 1 / 2 ^ 46) * (1 + 1 / 2 ^ 49) -
          |val w t| * |val z t| * (1 + 1 / 2 ^ 49) +
        magE Alo Ahi (i * k.toNat + t) * magE Blo Bhi (t * p.toNat + j) / 2 ^ 49 +
        1 / 2 ^ 1071 := fun t ht => by
    obtain ⟨fw, frw, fz, frz, r2, r3, r6, r7, r8, ry, r0⟩ := C t ht
    have hle : (|val w t| + val rw t) * (|val z t| + val rz t) ≤ 2 ^ 1021 := by
      have := hterm t ht
      linarith
    have hx : |val w t| * val rz t ≤ 2 ^ 1021 := by
      have := mul_nonneg (abs_nonneg (val w t)) (abs_nonneg (val z t))
      have := mul_nonneg r6 (abs_nonneg (val z t))
      have := mul_nonneg r6 r7
      linarith
    have hz : val rw t * (|val z t| + val rz t) ≤ 2 ^ 1021 := by
      have := mul_nonneg (abs_nonneg (val w t)) (abs_nonneg (val z t))
      have := mul_nonneg (abs_nonneg (val w t)) r7
      linarith
    obtain ⟨ts, ft⟩ := radTerm_accepts fw frw fz frz r6 r7 hx ry hz
    obtain ⟨-, -, -, -, -, tb⟩ := radTerm_ge ts (fun _ => r6)
    have tl := radTerm_le ts r6 r7
    have hmt0 : 0 ≤ mrTerm (val w t) (val rw t) (val z t) (val rz t) := by
      unfold mrTerm
      have := abs_nonneg (val w t)
      have := abs_nonneg (val z t)
      positivity
    refine ⟨ts, ft, hmt0.trans tb, ?_⟩
    unfold termVal
    have e : mrTerm (val w t) (val rw t) (val z t) (val rz t) =
        (|val w t| + val rw t) * (|val z t| + val rz t) - |val w t| * |val z t| := by
      unfold mrTerm; ring
    simp only [val] at tl e r2 r3 ⊢
    rw [e] at tl
    linarith
  have hY : termSum w rw z rz k.toNat ≤ Sh * (1 + 1 / 2 ^ 46) * (1 + 1 / 2 ^ 49) -
      magSum w z z k.toNat * (1 + 1 / 2 ^ 49) + Sh / 2 ^ 49 + k.toNat / 2 ^ 1071 := by
    unfold termSum magSum
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    have e : (k.toNat : ℝ) / 2 ^ 1071 = ∑ _t ∈ Finset.range k.toNat, (1 : ℝ) / 2 ^ 1071 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [e, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t h => ?_
    have := (T t (Finset.mem_range.mp h)).2.2.2
    rw [max_self]
    linarith
  have hY0 : 0 ≤ termSum w rw z rz k.toNat :=
    Finset.sum_nonneg fun t h => (T t (Finset.mem_range.mp h)).2.2.1
  have hY21 : termSum w rw z rz w.size ≤ 2 ^ 1021 := by
    rw [s1]
    have : Sh * (1 + 1 / 2 ^ 46) * (1 + 1 / 2 ^ 49) + Sh / 2 ^ 49 ≤
        Sh * (1 + 1 / 2 ^ 46) * (1 + 1 / 2 ^ 48) := by nlinarith
    have : (2 ^ 1021 * (1 - 1 / 2 ^ 20) : ℝ) * (1 + 1 / 2 ^ 48) + 2 ^ 29 / 2 ^ 1071 ≤ 2 ^ 1021 := by
      norm_num
    have : (k.toNat : ℝ) / 2 ^ 1071 ≤ 2 ^ 29 / 2 ^ 1071 := div_le_div_of_nonneg_right hkr (by positivity)
    have : Sh * (1 + 1 / 2 ^ 46) * (1 + 1 / 2 ^ 48) ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20) * (1 + 1 / 2 ^ 48) :=
      mul_le_mul_of_nonneg_right hSlim (by positivity)
    linarith
  obtain ⟨gs, fG, dG⟩ := radSum_close hn29 (fun t ht => by rw [s1] at ht; exact ⟨(T t ht).1,
    (T t ht).2.1, (T t ht).2.2.1⟩) hY21
  rw [s1] at dG
  have hG : value (radSum w rw z rz).value.toBits ≤ termSum w rw z rz k.toNat * (1 + 1 / 2 ^ 20) +
      1 / 2 ^ 1042 := by
    have := (abs_sub_le_iff.mp dG).1
    have := mul_le_mul_of_nonneg_right hkr
      (by positivity : (0 : ℝ) ≤ termSum w rw z rz k.toNat / 2 ^ 49 + 1 / 2 ^ 1071)
    linarith
  have hG0 : 0 ≤ value (radSum w rw z rz).value.toBits := by
    have := (abs_sub_le_iff.mp dG).2
    have := mul_le_mul_of_nonneg_right hkr
      (by positivity : (0 : ℝ) ≤ termSum w rw z rz k.toNat / 2 ^ 49 + 1 / 2 ^ 1071)
    -- the state is an outward sum of nonnegative terms
    obtain ⟨-, lo, -⟩ := radSum_le (by rw [s1]; omega)
      (fun t ht _ => by rw [s1] at ht; exact (C t ht).2.2.2.2.2.2.1)
      (fun t ht _ => by rw [s1] at ht; exact (C t ht).2.2.2.2.2.2.2.1) gs
    rw [s1] at lo
    linarith
  -- the radius
  have hPY : magSum w z z k.toNat + termSum w rw z rz k.toNat ≤ 2 ^ 1021 := by
    have : Sh * (1 + 1 / 2 ^ 46) * (1 + 1 / 2 ^ 49) + Sh / 2 ^ 49 ≤
        Sh * (1 + 1 / 2 ^ 46) * (1 + 1 / 2 ^ 48) := by nlinarith
    have : (2 ^ 1021 * (1 - 1 / 2 ^ 20) : ℝ) * (1 + 1 / 2 ^ 48) + 2 ^ 29 / 2 ^ 1071 ≤ 2 ^ 1021 := by
      norm_num
    have : (k.toNat : ℝ) / 2 ^ 1071 ≤ 2 ^ 29 / 2 ^ 1071 := div_le_div_of_nonneg_right hkr (by positivity)
    have : Sh * (1 + 1 / 2 ^ 46) * (1 + 1 / 2 ^ 48) ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20) * (1 + 1 / 2 ^ 48) :=
      mul_le_mul_of_nonneg_right hSlim (by positivity)
    linarith
  have hGE : |value (radSum w rw z rz).value.toBits +
      value (budget w.size.toUInt64 (magBound w z z).value).value.toBits| ≤ 2 ^ 1022 := by
    have hGE0 : 0 ≤ value (radSum w rw z rz).value.toBits +
        value (budget w.size.toUInt64 (magBound w z z).value).value.toBits := by linarith
    rw [abs_of_nonneg hGE0]
    have : (2 : ℝ) ^ 1021 * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 1042 + 2 ^ 999 ≤ 2 ^ 1022 := by norm_num
    rw [s1] at hY21
    linarith
  obtain ⟨rs, fR, dR⟩ := outAdd_close_top true fG fe hGE
  have hGE0 : 0 ≤ value (radSum w rw z rz).value.toBits +
      value (budget w.size.toUInt64 (magBound w z z).value).value.toBits := by linarith
  rw [abs_of_nonneg hGE0] at dR
  have hR := (abs_sub_le_iff.mp dR).1
  have hR0 : 0 ≤ value (outAdd true (radSum w rw z rz).value
      (budget w.size.toUInt64 (magBound w z z).value).value).value.toBits := by
    obtain ⟨-, -, so⟩ := outAdd_accepted rs
    obtain ⟨-, b⟩ := upper so
    linarith
  -- the ends
  obtain ⟨fc, -, dc⟩ := errBound_covers false hv (by rw [s1]; omega) ms hmv es
  rw [selSum_false, s1] at dc
  have hl := abs_lowSum_le w z z k.toNat
  have hc : |value (selDot false w z z).toBits| ≤ magSum w z z k.toNat +
      value (budget w.size.toUInt64 (magBound w z z).value).value.toBits := by
    have := abs_sub_abs_le_abs_sub (value (selDot false w z z).toBits) (lowSum w z z k.toNat)
    unfold errBound at dc
    linarith
  have hends : |value (selDot false w z z).toBits| + value (outAdd true (radSum w rw z rz).value
      (budget w.size.toUInt64 (magBound w z z).value).value).value.toBits ≤ 2 ^ 1022 := by
    have : (2 : ℝ) ^ 1021 * (1 + 1 / 2 ^ 20) * (1 + 1 / 2 ^ 51) + 3 * 2 ^ 999 + 1 ≤ 2 ^ 1022 := by
      norm_num
    linarith
  obtain ⟨ls, -, -⟩ := outSub_close_top false fc fR (by
    have := abs_sub (value (selDot false w z z).toBits) (value (outAdd true (radSum w rw z rz).value
      (budget w.size.toUInt64 (magBound w z z).value).value).value.toBits)
    rw [abs_of_nonneg hR0] at this
    linarith)
  obtain ⟨hs', -, -⟩ := outAdd_close_top true fc fR (by
    have := abs_add_le (value (selDot false w z z).toBits) (value (outAdd true (radSum w rw z rz).value
      (budget w.size.toUInt64 (magBound w z z).value).value).value.toBits)
    rw [abs_of_nonneg hR0] at this
    linarith)
  -- the program
  unfold mrCore
  simp only []
  have h0 : ¬(w.size.toUInt64 == 0) = true := fun h => by
    have e : (rowMid Alo Ahi m k i).size = 0 := size_zero_of hw64 h
    omega
  rw [ite_eq_right h0]
  have h1 : w.size.toUInt64 < 4503599627370496 := by
    rw [UInt64.lt_iff_toNat_lt, toNat_toUInt64 hw64, s1]
    exact lt_of_le_of_lt hk (by decide)
  rw [ite_eq_left h1]
  have h2 : ((magBound w z z).status == 0 && (magBound w z z).value ≤ magLimit) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨ms, (le_iff_value fm magLimit_value.1).mpr (by rw [magLimit_value.2]; exact hmv)⟩
  rw [ite_eq_left h2]
  have h3 : ((budget w.size.toUInt64 (magBound w z z).value).status == 0 &&
      (radSum w rw z rz).status == 0) = true := by
    simp [es, gs]
  rw [ite_eq_left h3]
  have h4 : ((outAdd true (radSum w rw z rz).value
      (budget w.size.toUInt64 (magBound w z z).value).value).status == 0) = true := by
    simp [rs]
  rw [ite_eq_left h4]
  simp [join, ls, hs']

/-! ### The matrix -/

theorem mrRad_eq_sum {Alo Ahi Blo Bhi : Array Float} {m k p : ℕ} (i : Fin m) (j : Fin p) :
    mrRad (mat m k Alo) (mat m k Ahi) (mat k p Blo) (mat k p Bhi) i j =
      ∑ t ∈ Finset.range k, mrTerm (muE Alo Ahi (i.val * k + t)) (rhoE Alo Ahi (i.val * k + t))
        (muE Blo Bhi (t * p + j.val)) (rhoE Blo Bhi (t * p + j.val)) := by
  rw [mrRad_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨a1, a2⟩ := midM_A (Alo := Alo) (Ahi := Ahi) i t
  obtain ⟨b1, b2⟩ := midM_B (Blo := Blo) (Bhi := Bhi) t j
  rw [a1, a2, b1, b2]
  rfl

theorem pad_eq_sum {Alo Ahi Blo Bhi : Array Float} {m k p : ℕ} (i : Fin m) (j : Fin p) :
    (padM (mat m k Alo) (mat m k Ahi) * padM (mat k p Blo) (mat k p Bhi)) i j =
      ∑ t ∈ Finset.range k, magE Alo Ahi (i.val * k + t) * magE Blo Bhi (t * p + j.val) := by
  rw [Matrix.mul_apply, Finset.sum_range]
  rfl

theorem mag_eq_sum {Alo Ahi Blo Bhi : Array Float} {m k p : ℕ} (i : Fin m) (j : Fin p) :
    (magM (mat m k Alo) (mat m k Ahi) * magM (mat k p Blo) (mat k p Bhi)) i j =
      ∑ t ∈ Finset.range k,
        max |value Alo[i.val * k + t]!.toBits| |value Ahi[i.val * k + t]!.toBits| *
          max |value Blo[t * p + j.val]!.toBits| |value Bhi[t * p + j.val]!.toBits| := by
  rw [Matrix.mul_apply, Finset.sum_range]
  rfl

/-- The accepted result of valid input: every entry of the result arrays is `mrCore` of the
entry's row and column. -/
theorem result_get {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (h1 : Alo.size < 2 ^ 64) (h2 : Ahi.size < 2 ^ 64) (h3 : Blo.size < 2 ^ 64)
    (h4 : Bhi.size < 2 ^ 64) (h : (midRadMul Alo Ahi Blo Bhi m k p).status = 0) :
    ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat ∧
      ∀ (i : Fin m.toNat) (j : Fin p.toNat),
        let x := mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
          (colRad Blo Bhi k p j)
        x.status = 0 ∧
        (midRadMul Alo Ahi Blo Bhi m k p).lo[i.val * p.toNat + j.val]! = x.lo ∧
        (midRadMul Alo Ahi Blo Bhi m k p).hi[i.val * p.toNat + j.val]! = x.hi ∧
        (midRadMul Alo Ahi Blo Bhi m k p).mid[i.val * p.toNat + j.val]! = x.mid ∧
        (midRadMul Alo Ahi Blo Bhi m k p).rad[i.val * p.toNat + j.val]! = x.rad := by
  have hv : validMR Alo Ahi Blo Bhi m k p = true := by
    by_contra hv
    have := (midRadMul_status Alo Ahi Blo Bhi m k p).2.1.mpr (by simpa using hv)
    rw [h] at this
    exact absurd this (by decide)
  have hV := (validMR_iff h1 h2 h3 h4).mp hv
  have hmp := mul_toNat hV.1 hV.2.2.1
  have hr : midRadMul Alo Ahi Blo Bhi m k p = collectMR (mrEntries Alo Ahi Blo Bhi m k p) (m * p) := by
    rw [midRadMul_eq, ite_eq_left hv]
  rw [hr] at h ⊢
  obtain ⟨hacc, -, hshape, -⟩ := collectMR_spec (mrEntries Alo Ahi Blo Bhi m k p) (m * p)
  have hall := hacc.mp h
  obtain ⟨-, -, -, -, hget⟩ := hshape h
  rw [hmp] at hall hget
  refine ⟨hV, fun i j => ?_⟩
  have hidx : i.val * p.toNat + j.val < m.toNat * p.toNat := by
    calc i.val * p.toNat + j.val < i.val * p.toNat + p.toNat := by omega
      _ = (i.val + 1) * p.toNat := by ring
      _ ≤ m.toNat * p.toNat := Nat.mul_le_mul_right _ i.isLt
  obtain ⟨g1, g2, g3, g4⟩ := hget _ hidx
  have e := mrEntries_get hV i.isLt j.isLt
  rw [g1, g2, g3, g4, e]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  rw [← e]
  exact hall _ hidx

/-- **The entries of an accepted result.**  For `k ≤ 2^29`, each entry's ends lie beyond its
midpoint `c` moved by its radius `R`, `⟨c, R⟩` contains the exact midpoint-radius product
`⟨(μA μB)ᵢⱼ, Γᵢⱼ⟩`, `R` exceeds `Γᵢⱼ` by at most `(3 k + 96) 2^-52 Ŝᵢⱼ + (k + 1) 2^-1068`, and for
`k ≥ 1` the midpoint is `midFold` and the ends are the library's outward roundings of `c - R` and
`c + R`. -/
theorem midRadMul_entries {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (h1 : Alo.size < 2 ^ 64) (h2 : Ahi.size < 2 ^ 64) (h3 : Blo.size < 2 ^ 64)
    (h4 : Bhi.size < 2 ^ 64) (hk : k.toNat ≤ 2 ^ 29)
    (h : (midRadMul Alo Ahi Blo Bhi m k p).status = 0) (i : Fin m.toNat) (j : Fin p.toNat) :
    let r := midRadMul Alo Ahi Blo Bhi m k p
    let LA := mat m.toNat k.toNat Alo
    let UA := mat m.toNat k.toNat Ahi
    let LB := mat k.toNat p.toNat Blo
    let UB := mat k.toNat p.toNat Bhi
    mat m.toNat p.toNat r.lo i j ≤ mat m.toNat p.toNat r.mid i j - mat m.toNat p.toNat r.rad i j ∧
      mat m.toNat p.toNat r.mid i j + mat m.toNat p.toNat r.rad i j ≤ mat m.toNat p.toNat r.hi i j ∧
      |mat m.toNat p.toNat r.mid i j - (midM LA UA * midM LB UB) i j| + mrRad LA UA LB UB i j ≤
        mat m.toNat p.toNat r.rad i j ∧
      mat m.toNat p.toNat r.rad i j ≤ mrRad LA UA LB UB i j +
        (3 * k.toNat + 96) / 2 ^ 52 * (padM LA UA * padM LB UB) i j + (k.toNat + 1) / 2 ^ 1068 ∧
      (0 < k.toNat →
        r.mid[i.val * p.toNat + j.val]! = midFold Alo Ahi Blo Bhi k.toNat p.toNat i j ∧
        r.lo[i.val * p.toNat + j.val]! = (outSub false r.mid[i.val * p.toNat + j.val]!
          r.rad[i.val * p.toNat + j.val]!).value ∧
        r.hi[i.val * p.toNat + j.val]! = (outAdd true r.mid[i.val * p.toNat + j.val]!
          r.rad[i.val * p.toNat + j.val]!).value) := by
  intro r LA UA LB UB
  obtain ⟨hV, hget⟩ := result_get h1 h2 h3 h4 h
  obtain ⟨hs, el, eh, em, er⟩ := hget i j
  simp only [mat]
  rw [el, eh, em, er]
  rcases Nat.eq_zero_or_pos k.toNat with h0 | hk0
  · have hz := mrCore_zero (w := rowMid Alo Ahi m k i) (rw := rowRad Alo Ahi m k i)
      (z := colMid Blo Bhi k p j) (rz := colRad Blo Bhi k p j)
      (by rw [(rowcol_size Alo Ahi Blo Bhi m k p i j).1, h0])
    rw [hz]
    have eg : mrRad LA UA LB UB i j = 0 := by
      rw [mrRad_eq_sum, h0, Finset.sum_range_zero]
    have ep : (midM LA UA * midM LB UB) i j = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun t _ => absurd t.isLt (by omega)
    have es : (padM LA UA * padM LB UB) i j = 0 := by
      rw [pad_eq_sum, h0, Finset.sum_range_zero]
    simp only [zero_lit_value.2, eg, ep, es]
    refine ⟨by norm_num, by norm_num, by norm_num, by positivity, fun h => absurd h (by omega)⟩
  obtain ⟨-, -, -, -, el', eh', hR, bl, bh⟩ := entry_mr hV i.isLt j.isLt hk0 hs
  have hb := entry_bound hV i.isLt j.isLt hk0 hk hs
  rw [← mrRad_eq_sum, ← pad_eq_sum] at hb
  refine ⟨bl, bh, hR, hb, fun _ => ⟨entry_mid hV i.isLt j.isLt hk0 hs, el', eh'⟩⟩

/-- **Acceptance of the midpoint-radius product.**  Valid input with `k ≤ 2^29`, every input end
at most `2^1022` in magnitude, and every entry of `|A| |B|` at most `2^1021 (1 - 2^-19)`, with
`|A| = max(|LA|, |UA|)` entrywise, is accepted. -/
theorem midRadMul_accepts {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (h1 : Alo.size < 2 ^ 64) (h2 : Ahi.size < 2 ^ 64) (h3 : Blo.size < 2 ^ 64)
    (h4 : Bhi.size < 2 ^ 64) (hk : k.toNat ≤ 2 ^ 29)
    (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat)
    (hA : ∀ e < m.toNat * k.toNat,
      max |value Alo[e]!.toBits| |value Ahi[e]!.toBits| ≤ 2 ^ 1022)
    (hB : ∀ e < k.toNat * p.toNat,
      max |value Blo[e]!.toBits| |value Bhi[e]!.toBits| ≤ 2 ^ 1022)
    (hS : ∀ (i : Fin m.toNat) (j : Fin p.toNat),
      (magM (mat m.toNat k.toNat Alo) (mat m.toNat k.toNat Ahi) *
        magM (mat k.toNat p.toNat Blo) (mat k.toNat p.toNat Bhi)) i j ≤
          2 ^ 1021 * (1 - 1 / 2 ^ 19)) :
    (midRadMul Alo Ahi Blo Bhi m k p).status = 0 := by
  have hv := (validMR_iff h1 h2 h3 h4).mpr hV
  have hmp := mul_toNat hV.1 hV.2.2.1
  rw [midRadMul_eq, ite_eq_left hv]
  refine (collectMR_spec _ (m * p)).1.mpr fun e he => ?_
  rw [hmp] at he
  obtain ⟨hix, hj, hee⟩ := index_split he
  rw [hee, mrEntries_get hV hix hj]
  refine entry_accepts hV hix hj hk (fun t ht => ⟨hA _ ?_, hB _ ?_⟩) ?_
  · calc e / p.toNat * k.toNat + t < e / p.toNat * k.toNat + k.toNat := by omega
      _ = (e / p.toNat + 1) * k.toNat := by ring
      _ ≤ m.toNat * k.toNat := Nat.mul_le_mul_right _ hix
  · calc t * p.toNat + e % p.toNat < t * p.toNat + p.toNat := by omega
      _ = (t + 1) * p.toNat := by ring
      _ ≤ k.toNat * p.toNat := Nat.mul_le_mul_right _ ht
  · have := hS ⟨_, hix⟩ ⟨_, hj⟩
    rw [mag_eq_sum] at this
    exact this

/-- **Rejection above the premise of `dot_bound`.**  Valid input with an entry whose midpoint
words `l * 0.5 + u * 0.5` have `Σₜ |mid Aᵢₜ| |mid Bₜⱼ| > 2^1021` has status 1. -/
theorem midRadMul_rejects {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (h1 : Alo.size < 2 ^ 64) (h2 : Ahi.size < 2 ^ 64) (h3 : Blo.size < 2 ^ 64)
    (h4 : Bhi.size < 2 ^ 64) (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat)
    (hm : ∃ (i : Fin m.toNat) (j : Fin p.toNat), 2 ^ 1021 < ∑ t ∈ Finset.range k.toNat,
      |value (Alo[i.val * k.toNat + t]! * 0.5 + Ahi[i.val * k.toNat + t]! * 0.5).toBits| *
        |value (Blo[t * p.toNat + j.val]! * 0.5 + Bhi[t * p.toNat + j.val]! * 0.5).toBits|) :
    (midRadMul Alo Ahi Blo Bhi m k p).status = 1 := by
  rcases (midRadMul_status Alo Ahi Blo Bhi m k p).1 with h0 | h1' | h3'
  · obtain ⟨-, hget⟩ := result_get h1 h2 h3 h4 h0
    obtain ⟨i, j, hgt⟩ := hm
    have := entry_mag hV i.isLt j.isLt (hget i j).1
    exact absurd this (not_le.mpr hgt)
  · exact h1'
  · have := (midRadMul_status Alo Ahi Blo Bhi m k p).2.1.mp h3'
    rw [(validMR_iff h1 h2 h3 h4).mpr hV] at this
    exact absurd this (by decide)

/-- **No inner terms.**  Valid input with `k = 0` gives status 0 and the value 0 in every word of
the four arrays. -/
theorem midRadMul_zero {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (h1 : Alo.size < 2 ^ 64) (h2 : Ahi.size < 2 ^ 64) (h3 : Blo.size < 2 ^ 64)
    (h4 : Bhi.size < 2 ^ 64) (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat)
    (hk : k.toNat = 0) :
    (midRadMul Alo Ahi Blo Bhi m k p).status = 0 ∧ ∀ e < m.toNat * p.toNat,
      value (midRadMul Alo Ahi Blo Bhi m k p).lo[e]!.toBits = 0 ∧
      value (midRadMul Alo Ahi Blo Bhi m k p).hi[e]!.toBits = 0 ∧
      value (midRadMul Alo Ahi Blo Bhi m k p).mid[e]!.toBits = 0 ∧
      value (midRadMul Alo Ahi Blo Bhi m k p).rad[e]!.toBits = 0 := by
  have h0 : (midRadMul Alo Ahi Blo Bhi m k p).status = 0 :=
    midRadMul_accepts h1 h2 h3 h4 (by omega) hV
      (fun e he => by rw [hk, Nat.mul_zero] at he; omega)
      (fun e he => by rw [hk, Nat.zero_mul] at he; omega)
      (fun i j => by rw [mag_eq_sum, hk, Finset.sum_range_zero]; positivity)
  refine ⟨h0, fun e he => ?_⟩
  obtain ⟨-, hget⟩ := result_get h1 h2 h3 h4 h0
  obtain ⟨hix, hj, hee⟩ := index_split he
  obtain ⟨-, el, eh, em, er⟩ := hget ⟨_, hix⟩ ⟨_, hj⟩
  have hz := mrCore_zero (w := rowMid Alo Ahi m k (e / p.toNat))
    (rw := rowRad Alo Ahi m k (e / p.toNat)) (z := colMid Blo Bhi k p (e % p.toNat))
    (rz := colRad Blo Bhi k p (e % p.toNat))
    (by rw [(rowcol_size Alo Ahi Blo Bhi m k p (e / p.toNat) 0).1, hk])
  simp only at el eh em er
  rw [hee, el, eh, em, er, hz]
  simp [zero_lit_value.2]

end Library.Numerics.LinearAlgebra.Inflated.MidRad
