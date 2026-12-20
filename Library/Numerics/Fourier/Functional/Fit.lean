module

public import Library.Numerics.Fourier.Functional.Proof
public import Library.Numerics.Integration.Fourier.Width

@[expose] public section

/-!
Widths of outward-rounded intervals around exact values.  `Fit X x e` states that `X` is accepted
with finite ends, contains the real `x`, and is at most `e` wide; its ends then lie within
`|x| + e` of zero.  `fit_add`, `fit_sub`, and `fit_mul` give the width of a result from those of its
operands and the rounding of the library's operations: one rounding to nearest and one step outward
at each end, at most `|s|/2^51 + 2^-1074` for a sum `s` (`outAdd_near`, `outSub_near`), and the
width of a product from `mul_width`.  The rounding of a sum is relative to the exact sum `x + y`,
so an exact cancellation leaves only the floor `2^-1073`.

`fitc_add` and `fitc_mul` restate them for widths of the form `ε E + η T` with `ε = 2^-50` and
`η = 2^-1072`, magnitudes `|x| ≤ A`, and nonnegative `E` and `T`, and absorb the products of two
widths into terms divided by `2^40`, so that each step of a program needs only a linear bound of its
new `E` and `T`.  Each lemma also gives acceptance below `2^897`.
-/

namespace Library.Numerics.Fourier.Functional

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Integration.Fourier (wd mg mul_width)

set_option exponentiation.threshold 4096

/-- `X` is accepted with finite ends, contains `x`, and is at most `e` wide. -/
def Fit (X : Interval) (x e : ℝ) : Prop :=
  X.status = 0 ∧ Finite X.lo.toBits ∧ Finite X.hi.toBits ∧ val X.lo ≤ x ∧ x ≤ val X.hi ∧
    val X.hi - val X.lo ≤ e

theorem Fit.contains {X : Interval} {x e : ℝ} (h : Fit X x e) : Contains X x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem Fit.mono {X : Interval} {x e e' : ℝ} (h : Fit X x e) (he : e ≤ e') : Fit X x e' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.trans he⟩

theorem Fit.lo_abs {X : Interval} {x e : ℝ} (h : Fit X x e) : |val X.lo| ≤ |x| + e := by
  obtain ⟨-, -, -, l, u, w⟩ := h
  rw [abs_le]
  constructor <;> cases abs_cases x <;> linarith

theorem Fit.hi_abs {X : Interval} {x e : ℝ} (h : Fit X x e) : |val X.hi| ≤ |x| + e := by
  obtain ⟨-, -, -, l, u, w⟩ := h
  rw [abs_le]
  constructor <;> cases abs_cases x <;> linarith

theorem Fit.bounded {X : Interval} {x e : ℝ} (h : Fit X x e) :
    Library.Numerics.Polynomial.Bounded X (|x| + e) :=
  ⟨h.1, h.2.1, h.2.2.1, h.lo_abs, h.hi_abs⟩

theorem Fit.nonneg {X : Interval} {x e : ℝ} (h : Fit X x e) : 0 ≤ e := by
  obtain ⟨-, -, -, l, u, w⟩ := h
  linarith

theorem fit_point {f : Float} (hf : Finite f.toBits) : Fit (point f) (val f) 0 := by
  have hp : point f = ⟨0, f, f⟩ := by
    unfold point
    simp only [(finite_iff f).mpr hf, ite_true]
  rw [hp]
  exact ⟨rfl, hf, hf, le_rfl, le_rfl, by simp⟩

theorem add_ends {X Y : Interval} (h : (add X Y).status = 0) :
    (outAdd false X.lo Y.lo).status = 0 ∧ (outAdd true X.hi Y.hi).status = 0 ∧
      add X Y = ⟨0, (outAdd false X.lo Y.lo).value, (outAdd true X.hi Y.hi).value⟩ := by
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  exact ⟨hl, hh, he⟩

theorem sub_ends {X Y : Interval} (h : (sub X Y).status = 0) :
    (outSub false X.lo Y.hi).status = 0 ∧ (outSub true X.hi Y.lo).status = 0 ∧
      sub X Y = ⟨0, (outSub false X.lo Y.hi).value, (outSub true X.hi Y.lo).value⟩ := by
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  exact ⟨hl, hh, he⟩

/-- The sum of two fitted intervals. -/
theorem fit_add {X Y : Interval} {x y e f : ℝ} (hX : Fit X x e) (hY : Fit Y y f)
    (hb : |x| + |y| + e + f ≤ 2 ^ 898) :
    Fit (add X Y) (x + y) (e + f + (|x + y| + e + f) / 2 ^ 50 + 1 / 2 ^ 1073) := by
  have hu : Library.Numerics.Polynomial.Rounding.u = 1 / 2 ^ 53 :=
    Library.Numerics.Polynomial.Rounding.u_eq
  have hs : (add X Y).status = 0 :=
    (Library.Numerics.Polynomial.add_bounded hX.bounded hY.bounded (by rw [hu]; nlinarith)).1
  have hc := (add_sound hs).2.2 x y hX.contains hY.contains
  obtain ⟨hl, hh, he⟩ := add_ends hs
  have nl := Library.Numerics.LinearAlgebra.Interval.outAdd_near hl
  have nh := Library.Numerics.LinearAlgebra.Interval.outAdd_near hh
  obtain ⟨-, -, -, xl, xu, xw⟩ := hX
  obtain ⟨-, -, -, yl, yu, yw⟩ := hY
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, ?_⟩
  rw [he]
  simp only
  have a1 : |val X.lo + val Y.lo| ≤ |x + y| + e + f := by
    rw [abs_le]; constructor <;> cases abs_cases (x + y) <;> linarith
  have a2 : |val X.hi + val Y.hi| ≤ |x + y| + e + f := by
    rw [abs_le]; constructor <;> cases abs_cases (x + y) <;> linarith
  have l1 := (abs_le.mp nl).1
  have h1 := (abs_le.mp nh).2
  have d1 : |val X.lo + val Y.lo| / 2 ^ 51 ≤ (|x + y| + e + f) / 2 ^ 51 :=
    div_le_div_of_nonneg_right a1 (by positivity)
  have d2 : |val X.hi + val Y.hi| / 2 ^ 51 ≤ (|x + y| + e + f) / 2 ^ 51 :=
    div_le_div_of_nonneg_right a2 (by positivity)
  simp only [val] at *
  linarith

/-- The difference of two fitted intervals. -/
theorem fit_sub {X Y : Interval} {x y e f : ℝ} (hX : Fit X x e) (hY : Fit Y y f)
    (hb : |x| + |y| + e + f ≤ 2 ^ 898) :
    Fit (sub X Y) (x - y) (e + f + (|x - y| + e + f) / 2 ^ 50 + 1 / 2 ^ 1073) := by
  have hu : Library.Numerics.Polynomial.Rounding.u = 1 / 2 ^ 53 :=
    Library.Numerics.Polynomial.Rounding.u_eq
  have hs : (sub X Y).status = 0 :=
    (Library.Numerics.Polynomial.sub_bounded hX.bounded hY.bounded (by rw [hu]; nlinarith)).1
  have hc := (sub_sound hs).2.2 x y hX.contains hY.contains
  obtain ⟨hl, hh, he⟩ := sub_ends hs
  have nl := Library.Numerics.LinearAlgebra.Interval.Contraction.outSub_near hl
  have nh := Library.Numerics.LinearAlgebra.Interval.Contraction.outSub_near hh
  obtain ⟨-, -, -, xl, xu, xw⟩ := hX
  obtain ⟨-, -, -, yl, yu, yw⟩ := hY
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, ?_⟩
  rw [he]
  simp only
  have a1 : |val X.lo - val Y.hi| ≤ |x - y| + e + f := by
    rw [abs_le]; constructor <;> cases abs_cases (x - y) <;> linarith
  have a2 : |val X.hi - val Y.lo| ≤ |x - y| + e + f := by
    rw [abs_le]; constructor <;> cases abs_cases (x - y) <;> linarith
  have l1 := (abs_le.mp nl).1
  have h1 := (abs_le.mp nh).2
  have d1 : |val X.lo - val Y.hi| / 2 ^ 51 ≤ (|x - y| + e + f) / 2 ^ 51 :=
    div_le_div_of_nonneg_right a1 (by positivity)
  have d2 : |val X.hi - val Y.lo| / 2 ^ 51 ≤ (|x - y| + e + f) / 2 ^ 51 :=
    div_le_div_of_nonneg_right a2 (by positivity)
  simp only [val] at *
  linarith

/-- The product of two fitted intervals. -/
theorem fit_mul {X Y : Interval} {x y e f : ℝ} (hX : Fit X x e) (hY : Fit Y y f)
    (hb : (|x| + e) * (|y| + f) ≤ 2 ^ 897) :
    Fit (mul X Y) (x * y)
      ((|x| + e) * f + e * (|y| + f) + (|x| + e) * (|y| + f) / 2 ^ 50 + 1 / 2 ^ 1072) := by
  have hu : Library.Numerics.Polynomial.Rounding.u = 1 / 2 ^ 53 :=
    Library.Numerics.Polynomial.Rounding.u_eq
  have hη : Library.Numerics.Polynomial.Rounding.η = 1 / 2 ^ 1075 :=
    Library.Numerics.Polynomial.Rounding.η_eq
  have e0 := hX.nonneg
  have f0 := hY.nonneg
  have hs : (mul X Y).status = 0 :=
    (Library.Numerics.Polynomial.mul_bounded hX.bounded hY.bounded (by
      rw [hu, hη]; nlinarith [abs_nonneg x, abs_nonneg y])).1
  have hc := (mul_sound hs).2.2 x y hX.contains hY.contains
  obtain ⟨w1, -⟩ := mul_width hs
  have mX : mg X ≤ |x| + e := max_le hX.lo_abs hX.hi_abs
  have mY : mg Y ≤ |y| + f := max_le hY.lo_abs hY.hi_abs
  have wX0 : 0 ≤ wd X := by
    obtain ⟨-, -, -, l, u, -⟩ := hX; simp only [wd]; linarith
  have wY0 : 0 ≤ wd Y := by
    obtain ⟨-, -, -, l, u, -⟩ := hY; simp only [wd]; linarith
  have wX : wd X ≤ e := hX.2.2.2.2.2
  have wY : wd Y ≤ f := hY.2.2.2.2.2
  rw [abs_of_nonneg wX0, abs_of_nonneg wY0] at w1
  have g0 : 0 ≤ mg X := (abs_nonneg _).trans (le_max_left _ _)
  have g1 : 0 ≤ mg Y := (abs_nonneg _).trans (le_max_left _ _)
  have p1 : mg X * wd Y ≤ (|x| + e) * f := mul_le_mul mX wY wY0 (by positivity)
  have p2 : wd X * mg Y ≤ e * (|y| + f) := mul_le_mul wX mY g1 e0
  have p3 : mg X * mg Y ≤ (|x| + e) * (|y| + f) := mul_le_mul mX mY g1 (by positivity)
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, ?_⟩
  have : wd (mul X Y) = val (mul X Y).hi - val (mul X Y).lo := rfl
  rw [← this]
  linarith

/-- The absolute value of a fitted interval. -/
theorem fit_abs {X : Interval} {x e : ℝ} (hX : Fit X x e) :
    Fit (Library.Numerics.Interval.abs X) |x| e := by
  have hs : (Library.Numerics.Interval.abs X).status = 0 := abs_accepted hX.1
  have hc := (abs_sound hs).2 x hX.contains
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, ?_⟩
  obtain ⟨s0, fl, fh, l, u, w⟩ := hX
  obtain ⟨z0, zv⟩ := zero_value
  unfold Library.Numerics.Interval.abs
  simp only [beq_iff_eq.mpr s0, ite_true]
  by_cases h1 : 0 ≤ X.lo
  · simp only [h1, ite_true]; exact w
  · simp only [h1, ite_false]
    have hlo : value X.lo.toBits < 0 := by
      have := not_le.mp (fun h => h1 ((le_iff_value z0 fl).mpr h))
      rwa [zv] at this
    by_cases h2 : X.hi ≤ 0
    · simp only [h2, ite_true]
      simp only [val]
      rw [(neg_value fh).2, (neg_value fl).2]
      linarith
    · simp only [h2, ite_false]
      have hhi : 0 < value X.hi.toBits := by
        have := not_le.mp (fun h => h2 ((le_iff_value fh z0).mpr h))
        rwa [zv] at this
      obtain ⟨nf, nv⟩ := neg_value fl
      simp only [val]
      rw [(fmax_value nf fh).2, nv, zv]
      have : max (-value X.lo.toBits) (value X.hi.toBits) ≤
          value X.hi.toBits - value X.lo.toBits := max_le (by linarith) (by linarith)
      linarith

/-! ### Widths of the form `ε E + η T` -/

/-- A sum, with the products of widths absorbed. -/
theorem fitc_add {X Y : Interval} {x y A B E F T U : ℝ}
    (hX : Fit X x (E / 2 ^ 50 + T / 2 ^ 1072)) (hY : Fit Y y (F / 2 ^ 50 + U / 2 ^ 1072))
    (hA : |x| ≤ A) (hB : |y| ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hb : A + B + E + F + T + U ≤ 2 ^ 897) :
    Fit (add X Y) (x + y) ((E + F + |x + y| + (E + F) / 2 ^ 40) / 2 ^ 50 +
      (T + U + 1 + (T + U) / 2 ^ 40) / 2 ^ 1072) := by
  refine (fit_add hX hY ?_).mono ?_
  · have : E / 2 ^ 50 + T / 2 ^ 1072 ≤ E + T := by
      have := div_le_self hE (by norm_num : (1 : ℝ) ≤ 2 ^ 50)
      have := div_le_self hT (by norm_num : (1 : ℝ) ≤ 2 ^ 1072)
      linarith
    have : F / 2 ^ 50 + U / 2 ^ 1072 ≤ F + U := by
      have := div_le_self hF (by norm_num : (1 : ℝ) ≤ 2 ^ 50)
      have := div_le_self hU (by norm_num : (1 : ℝ) ≤ 2 ^ 1072)
      linarith
    linarith
  · have h0 := abs_nonneg (x + y)
    have : 0 ≤ E + F := by linarith
    have : 0 ≤ T + U := by linarith
    ring_nf
    nlinarith

/-- A product, with the products of widths absorbed. -/
theorem fitc_mul {X Y : Interval} {x y A B E F T U : ℝ}
    (hX : Fit X x (E / 2 ^ 50 + T / 2 ^ 1072)) (hY : Fit Y y (F / 2 ^ 50 + U / 2 ^ 1072))
    (hA : |x| ≤ A) (hB : |y| ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hb : (A + E + T) * (B + F + U) ≤ 2 ^ 897) :
    Fit (mul X Y) (x * y) ((A * F + B * E + A * B + (E * F + A * F + B * E) / 2 ^ 40) / 2 ^ 50 +
      (A * U + B * T + 1 + (E * U + T * F + T * U + A * U + B * T) / 2 ^ 40) / 2 ^ 1072) := by
  set e := E / 2 ^ 50 + T / 2 ^ 1072 with he
  set f := F / 2 ^ 50 + U / 2 ^ 1072 with hf
  have e0 : 0 ≤ e := by positivity
  have f0 : 0 ≤ f := by positivity
  have eE : e ≤ E + T := by
    have := div_le_self hE (by norm_num : (1 : ℝ) ≤ 2 ^ 50)
    have := div_le_self hT (by norm_num : (1 : ℝ) ≤ 2 ^ 1072)
    linarith
  have fF : f ≤ F + U := by
    have := div_le_self hF (by norm_num : (1 : ℝ) ≤ 2 ^ 50)
    have := div_le_self hU (by norm_num : (1 : ℝ) ≤ 2 ^ 1072)
    linarith
  have ax := abs_nonneg x
  have ay := abs_nonneg y
  have A0 : 0 ≤ A := ax.trans hA
  have B0 : 0 ≤ B := ay.trans hB
  refine (fit_mul hX hY ?_).mono ?_
  · calc (|x| + e) * (|y| + f) ≤ (A + E + T) * (B + F + U) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ 2 ^ 897 := hb
  · have q1 : (|x| + e) * f ≤ A * f + e * f :=
      by nlinarith
    have q2 : e * (|y| + f) ≤ B * e + e * f := by nlinarith
    have q3 : (|x| + e) * (|y| + f) ≤ A * B + A * f + B * e + e * f := by nlinarith
    have r1 : A * f = A * F / 2 ^ 50 + A * U / 2 ^ 1072 := by rw [hf]; ring
    have r2 : B * e = B * E / 2 ^ 50 + B * T / 2 ^ 1072 := by rw [he]; ring
    have r3 : e * f = E * F / 2 ^ 100 + (E * U + T * F) / 2 ^ 1122 + T * U / 2 ^ 2144 := by
      rw [he, hf]; ring
    have AF : 0 ≤ A * F := mul_nonneg A0 hF
    have AU : 0 ≤ A * U := mul_nonneg A0 hU
    have BE : 0 ≤ B * E := mul_nonneg B0 hE
    have BT : 0 ≤ B * T := mul_nonneg B0 hT
    have EF : 0 ≤ E * F := mul_nonneg hE hF
    have EU : 0 ≤ E * U := mul_nonneg hE hU
    have TF : 0 ≤ T * F := mul_nonneg hT hF
    have TU : 0 ≤ T * U := mul_nonneg hT hU
    have AB : 0 ≤ A * B := mul_nonneg A0 B0
    have d3 : (|x| + e) * (|y| + f) / 2 ^ 50 ≤ (A * B + A * f + B * e + e * f) / 2 ^ 50 :=
      div_le_div_of_nonneg_right q3 (by positivity)
    rw [r1, r2, r3] at d3
    rw [r1, r3] at q1
    rw [r2, r3] at q2
    ring_nf at d3 q1 q2 ⊢
    linarith

/-- A difference, with the products of widths absorbed. -/
theorem fitc_sub {X Y : Interval} {x y A B E F T U : ℝ}
    (hX : Fit X x (E / 2 ^ 50 + T / 2 ^ 1072)) (hY : Fit Y y (F / 2 ^ 50 + U / 2 ^ 1072))
    (hA : |x| ≤ A) (hB : |y| ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hb : A + B + E + F + T + U ≤ 2 ^ 897) :
    Fit (sub X Y) (x - y) ((E + F + |x - y| + (E + F) / 2 ^ 40) / 2 ^ 50 +
      (T + U + 1 + (T + U) / 2 ^ 40) / 2 ^ 1072) := by
  refine (fit_sub hX hY ?_).mono ?_
  · have : E / 2 ^ 50 + T / 2 ^ 1072 ≤ E + T := by
      have := div_le_self hE (by norm_num : (1 : ℝ) ≤ 2 ^ 50)
      have := div_le_self hT (by norm_num : (1 : ℝ) ≤ 2 ^ 1072)
      linarith
    have : F / 2 ^ 50 + U / 2 ^ 1072 ≤ F + U := by
      have := div_le_self hF (by norm_num : (1 : ℝ) ≤ 2 ^ 50)
      have := div_le_self hU (by norm_num : (1 : ℝ) ≤ 2 ^ 1072)
      linarith
    linarith
  · have h0 := abs_nonneg (x - y)
    have : 0 ≤ E + F := by linarith
    have : 0 ≤ T + U := by linarith
    ring_nf
    nlinarith

theorem Fit.congr {X : Interval} {a b e : ℝ} (h : Fit X a e) (hab : a = b) : Fit X b e :=
  hab ▸ h

/-- A product of three bounded nonnegative factors. -/
theorem mul3_le {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ A)
    (h2 : b ≤ B) (h3 : c ≤ C) : a * b * c ≤ A * B * C :=
  mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc
    (mul_nonneg (ha.trans h1) (hb.trans h2))

/-- A product of two bounded nonnegative factors. -/
theorem mul2_le {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ A) (h2 : b ≤ B) :
    a * b ≤ A * B :=
  mul_le_mul h1 h2 hb (ha.trans h1)

/-- The interval `[-e, e]` from the upper end of a fitted interval of `y ≥ 0`. -/
theorem fit_symm {X : Interval} {y e : ℝ} (hX : Fit X y e) (hy : 0 ≤ y) :
    Fit (make (-X.hi) X.hi) 0 (2 * (y + e)) := by
  obtain ⟨s0, fl, fh, l, u, w⟩ := hX
  obtain ⟨nf, nv⟩ := neg_value fh
  have hle : -X.hi ≤ X.hi := (le_iff_value nf fh).mpr (by rw [nv]; linarith)
  have hm : make (-X.hi) X.hi = ⟨0, -X.hi, X.hi⟩ := by
    unfold make
    have hf : (finite (-X.hi) && finite X.hi) = true := by
      simp only [Bool.and_eq_true, finite_iff]; exact ⟨nf, fh⟩
    simp only [hf, hle, ite_true]
  rw [hm]
  refine ⟨rfl, nf, fh, ?_, ?_, ?_⟩ <;> simp only [val, nv] <;> linarith

end Library.Numerics.Fourier.Functional
