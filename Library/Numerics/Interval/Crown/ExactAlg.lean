module

public import Library.Numerics.Interval.Crown.Spec

@[expose] public section

/-!
The real arithmetic of the distance between `crownBound`'s functional and the exact backward
substitution.  After `r` steps each coefficient of the held functional lies within `κ μᵢ + τ` of
the exact one and the constant within `κ ν + τ'`, where `(ν, μ)` is the magnitude pass.  The lemmas
here propagate these bounds through one tanh step, one affine step, and the concretization, from the
distances of one step on the held floats.  Every rounding term is bounded with `|p| ≤ 2 μ + τ`,
valid for `κ ≤ 1`.
-/

namespace Library.Numerics.Interval.Crown

open Finset

set_option exponentiation.threshold 4096

/-- The coefficient times its selected slope changes by at most the larger slope magnitude times the
coefficient's change, also when the selection changes: then the two coefficients have opposite
signs, and the change is the sum of their magnitudes. -/
theorem sel_mul_diff (x X aL aU : ℝ) :
    |x * (if 0 ≤ x then aU else aL) - X * (if 0 ≤ X then aU else aL)| ≤
      max |aL| |aU| * |x - X| := by
  have hL := le_max_left |aL| |aU|
  have hU := le_max_right |aL| |aU|
  have hL0 := abs_nonneg aL
  have hU0 := abs_nonneg aU
  by_cases hx : 0 ≤ x <;> by_cases hX : 0 ≤ X <;> simp only [hx, hX, ite_true, ite_false]
  · rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hU (abs_nonneg _)
  · have e : |x - X| = x + -X := by rw [abs_of_nonneg (by linarith)]; ring
    rw [e]
    calc |x * aU - X * aL| ≤ |x * aU| + |X * aL| := abs_sub _ _
      _ = x * |aU| + -X * |aL| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_neg (lt_of_not_ge hX)]
      _ ≤ max |aL| |aU| * (x + -X) := by nlinarith [lt_of_not_ge hX]
  · have e : |x - X| = X + -x := by rw [abs_of_nonpos (by linarith)]; ring
    rw [e]
    calc |x * aL - X * aU| ≤ |x * aL| + |X * aU| := abs_sub _ _
      _ = -x * |aL| + X * |aU| := by
          rw [abs_mul, abs_mul, abs_of_neg (lt_of_not_ge hx), abs_of_nonneg hX]
      _ ≤ max |aL| |aU| * (X + -x) := by nlinarith [lt_of_not_ge hx]
  · rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)

/-- The selected slope's magnitude is at most the larger slope magnitude. -/
theorem sel_abs (x aL aU : ℝ) : |if 0 ≤ x then aU else aL| ≤ max |aL| |aU| := by
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- The larger product with the ends of an interval changes by at most the coefficient's change
times the larger end magnitude. -/
theorem max_mul_diff (x X l u : ℝ) :
    |max (x * l) (x * u) - max (X * l) (X * u)| ≤ |x - X| * max |l| |u| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  · rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)

theorem sum_sub_abs (n : ℕ) (f g : ℕ → ℝ) :
    |∑ i ∈ range n, f i - ∑ i ∈ range n, g i| ≤ ∑ i ∈ range n, |f i - g i| := by
  rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _

/-- **The tanh step's coefficient.** -/
theorem tanh_coef_alg {κ τ x X μ p' sa SA A : ℝ} (hκ : κ ≤ 1) (hτ : 0 ≤ τ) (hμ : 0 ≤ μ)
    (hA : A ≤ 32) (hxX : |x - X| ≤ κ * μ + τ) (hX : |X| ≤ μ) (hsa : |sa| ≤ A)
    (hsel : |x * sa - X * SA| ≤ A * |x - X|)
    (hp' : |p' - x * sa| ≤ |x| * |sa| / 2 ^ 51 + 1 / 2 ^ 1073) :
    |p' - X * SA| ≤ (κ + 1 / 2 ^ 50) * (μ * A) + (33 * τ + 1 / 2 ^ 1073) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hsa
  have hx : |x| ≤ 2 * μ + τ := by
    have := abs_sub_abs_le_abs_sub x X
    nlinarith
  have k1 : |x| * |sa| ≤ (2 * μ + τ) * A :=
    mul_le_mul hx hsa (abs_nonneg _) (by linarith)
  have k2 : A * |x - X| ≤ A * (κ * μ + τ) := mul_le_mul_of_nonneg_left hxX hA0
  have k3 : A * τ ≤ 32 * τ := mul_le_mul_of_nonneg_right hA hτ
  have := abs_sub_le p' (x * sa) (X * SA)
  nlinarith

/-- **The tanh step's constant.** -/
theorem tanh_const_alg {n N κ τp τd d d' D ν SB SM Bs AMs Ms S1 S2 S3 S4 : ℝ}
    (hn0 : 0 ≤ n) (hnN : n ≤ N) (hn : n ≤ 256) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) (hτp : 0 ≤ τp)
    (hSB : 0 ≤ SB) (hSM : 0 ≤ SM) (hBs0 : 0 ≤ Bs) (hBs : Bs ≤ 2 ^ 512)
    (hAMs : AMs ≤ 2 ^ 31) (hMs : Ms ≤ 2 ^ 26)
    (hd : |d - D| ≤ κ * ν + τd) (hD : |D| ≤ ν)
    (h1 : S1 ≤ 2 * SB + τp * Bs) (h2 : |S2| ≤ S1) (h23 : |S2 - S3| ≤ κ * SB + τp * Bs)
    (h4 : S4 ≤ (2 * SM + τp * AMs) / 2 ^ 51 + Ms / 2 ^ 1070)
    (hd' : |d' - (d + S2)| ≤ n * (S1 / 2 ^ 49 + 1 / 2 ^ 1071) + 5 * S4 +
      (|d| + |S2| + n * (S1 / 2 ^ 49 + 1 / 2 ^ 1071)) / 2 ^ 49 + 1 / 2 ^ 1060) :
    |d' - (D + S3)| ≤ (κ + (2 * N + 8) / 2 ^ 49) * (ν + SB + SM) +
      (τd * (1 + 1 / 2 ^ 49) + 2 ^ 514 * τp + 1 / 2 ^ 1040) := by
  have hν : 0 ≤ ν := (abs_nonneg _).trans hD
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans h2
  have e1 : n * S1 ≤ N * (2 * SB) + 256 * (τp * Bs) := by
    have a := mul_le_mul_of_nonneg_left h1 hn0
    have b := mul_le_mul_of_nonneg_right hnN (show 0 ≤ 2 * SB by linarith)
    have c := mul_le_mul_of_nonneg_right hn (mul_nonneg hτp hBs0)
    nlinarith
  have e2 : τp * Bs ≤ 2 ^ 512 * τp := by nlinarith
  have e3 : τp * AMs ≤ 2 ^ 31 * τp := by nlinarith
  have e4 : n * (1 / 2 ^ 1071 : ℝ) ≤ 256 / 2 ^ 1071 := by nlinarith
  have e5 : κ * ν ≤ ν := by nlinarith
  have e6 : |d| ≤ ν + κ * ν + τd := by
    have := abs_sub_abs_le_abs_sub d D
    linarith
  have hκSM : 0 ≤ κ * SM := mul_nonneg hκ0 hSM
  have hNSM : 0 ≤ N * SM := mul_nonneg (hn0.trans hnN) hSM
  have hNν : 0 ≤ N * ν := mul_nonneg (hn0.trans hnN) hν
  have hNSB : 0 ≤ N * SB := mul_nonneg (hn0.trans hnN) hSB
  have dd := abs_le.mp hd'
  have d1 := abs_le.mp hd
  have d23 := abs_le.mp h23
  rw [abs_le]
  constructor <;> nlinarith

/-- **The affine step's coefficient.** -/
theorem affine_coef_alg {n N κ τ p' X XP μ G w : ℝ} (hn0 : 0 ≤ n) (hnN : n ≤ N) (hn : n ≤ 256)
    (hτ : 0 ≤ τ) (hμ : 0 ≤ μ) (hw0 : 0 ≤ w) (hw : w ≤ 2 ^ 12)
    (hG : G ≤ 2 * μ + τ * w) (hX : |X - XP| ≤ κ * μ + τ * w)
    (hp' : |p' - X| ≤ n * (G / 2 ^ 49 + 1 / 2 ^ 1071)) :
    |p' - XP| ≤ (κ + 2 * N / 2 ^ 49) * μ + (2 ^ 13 * τ + 1 / 2 ^ 1063) := by
  have e1 : n * G ≤ N * (2 * μ) + 256 * (τ * w) := by
    have a := mul_le_mul_of_nonneg_left hG hn0
    have b := mul_le_mul_of_nonneg_right hnN (show 0 ≤ 2 * μ by linarith)
    have c := mul_le_mul_of_nonneg_right hn (mul_nonneg hτ hw0)
    nlinarith
  have e2 : τ * w ≤ 2 ^ 12 * τ := by nlinarith
  have e4 : n * (1 / 2 ^ 1071 : ℝ) ≤ 256 / 2 ^ 1071 := by nlinarith
  have := abs_sub_le p' X XP
  have p1 := abs_le.mp hp'
  have x1 := abs_le.mp hX
  rw [abs_le]
  constructor <;> nlinarith

/-- **The affine step's constant.** -/
theorem affine_const_alg {n N κ τp τd d d' D ν Sb SI bs WI Is S1 S2 S3 S4 : ℝ}
    (hn0 : 0 ≤ n) (hnN : n ≤ N) (hn : n ≤ 256) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) (hτp : 0 ≤ τp)
    (hSb : 0 ≤ Sb) (hSI : 0 ≤ SI) (hbs0 : 0 ≤ bs) (hbs : bs ≤ 2 ^ 12)
    (hWI : WI ≤ 2 ^ 24) (hIs : Is ≤ 2 ^ 12)
    (hd : |d - D| ≤ κ * ν + τd) (hD : |D| ≤ ν)
    (h1 : S1 ≤ 2 * Sb + τp * bs) (h2 : |S2| ≤ S1) (h23 : |S2 - S3| ≤ κ * Sb + τp * bs)
    (h4 : S4 ≤ (N * (2 * SI) + 256 * (τp * WI)) / 2 ^ 49 + 257 * Is / 2 ^ 1071)
    (hd' : |d' - (d + S2)| ≤ n * (S1 / 2 ^ 49 + 1 / 2 ^ 1071) + 5 * S4 +
      (|d| + |S2| + n * (S1 / 2 ^ 49 + 1 / 2 ^ 1071)) / 2 ^ 49 + 1 / 2 ^ 1060) :
    |d' - (D + S3)| ≤ (κ + (12 * N + 4) / 2 ^ 49) * (ν + Sb + SI) +
      (τd * (1 + 1 / 2 ^ 49) + 2 ^ 514 * τp + 1 / 2 ^ 1040) := by
  have hν : 0 ≤ ν := (abs_nonneg _).trans hD
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans h2
  have e1 : n * S1 ≤ N * (2 * Sb) + 256 * (τp * bs) := by
    have a := mul_le_mul_of_nonneg_left h1 hn0
    have b := mul_le_mul_of_nonneg_right hnN (show 0 ≤ 2 * Sb by linarith)
    have c := mul_le_mul_of_nonneg_right hn (mul_nonneg hτp hbs0)
    nlinarith
  have e2 : τp * bs ≤ 2 ^ 12 * τp := by nlinarith
  have e3 : τp * WI ≤ 2 ^ 24 * τp := by nlinarith
  have e4 : n * (1 / 2 ^ 1071 : ℝ) ≤ 256 / 2 ^ 1071 := by nlinarith
  have e5 : κ * ν ≤ ν := by nlinarith
  have e6 : |d| ≤ ν + κ * ν + τd := by
    have := abs_sub_abs_le_abs_sub d D
    linarith
  have hκSI : 0 ≤ κ * SI := mul_nonneg hκ0 hSI
  have hNSI : 0 ≤ N * SI := mul_nonneg (hn0.trans hnN) hSI
  have hNν : 0 ≤ N * ν := mul_nonneg (hn0.trans hnN) hν
  have hNSb : 0 ≤ N * Sb := mul_nonneg (hn0.trans hnN) hSb
  have dd := abs_le.mp hd'
  have d1 := abs_le.mp hd
  have d23 := abs_le.mp h23
  rw [abs_le]
  constructor <;> nlinarith

/-- **The concretization.** -/
theorem concrete_alg {n N κ τp τd d D ν Sm Ms S1 S2 S3 C U : ℝ} (hn0 : 0 ≤ n) (hnN : n ≤ N)
    (hn : n ≤ 256) (hκ : κ ≤ 1) (hτp : 0 ≤ τp) (hτd : 0 ≤ τd) (hSm : 0 ≤ Sm)
    (hMs0 : 0 ≤ Ms) (hMs : Ms ≤ 2 ^ 12) (hd : |d - D| ≤ κ * ν + τd) (hD : |D| ≤ ν)
    (h1 : S1 ≤ 2 * Sm + τp * Ms) (h2 : |S2| ≤ S1) (h23 : |S2 - S3| ≤ κ * Sm + τp * Ms)
    (hC : |C - S2| ≤ n * (S1 / 2 ^ 49 + 1 / 2 ^ 1071))
    (hU : |U - (d + C)| ≤ |d + C| / 2 ^ 51 + 1 / 2 ^ 1074) :
    |U - (D + S3)| ≤ (κ + (2 * N + 4) / 2 ^ 49) * (ν + Sm) +
      (τd * (1 + 1 / 2 ^ 49) + 2 ^ 20 * τp + 1 / 2 ^ 1050) := by
  have hν : 0 ≤ ν := (abs_nonneg _).trans hD
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans h2
  have e1 : n * S1 ≤ N * (2 * Sm) + 256 * (τp * Ms) := by
    have a := mul_le_mul_of_nonneg_left h1 hn0
    have b := mul_le_mul_of_nonneg_right hnN (show 0 ≤ 2 * Sm by linarith)
    have c := mul_le_mul_of_nonneg_right hn (mul_nonneg hτp hMs0)
    nlinarith
  have e2 : τp * Ms ≤ 2 ^ 12 * τp := by nlinarith
  have e4 : n * (1 / 2 ^ 1071 : ℝ) ≤ 256 / 2 ^ 1071 := by nlinarith
  have e5 : κ * ν ≤ ν := by nlinarith
  have e6 : |d| ≤ ν + κ * ν + τd := by
    have := abs_sub_abs_le_abs_sub d D
    linarith
  have e7 : |d + C| ≤ |d| + |S2| + n * (S1 / 2 ^ 49 + 1 / 2 ^ 1071) := by
    have := abs_add_le d C
    have := abs_sub_abs_le_abs_sub C S2
    linarith
  have hNν : 0 ≤ N * ν := mul_nonneg (hn0.trans hnN) hν
  have hNSm : 0 ≤ N * Sm := mul_nonneg (hn0.trans hnN) hSm
  have u1 := abs_le.mp hU
  have c1 := abs_le.mp hC
  have d1 := abs_le.mp hd
  have d23 := abs_le.mp h23
  rw [abs_le]
  constructor <;> nlinarith

end Library.Numerics.Interval.Crown
