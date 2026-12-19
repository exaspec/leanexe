module

public import Library.Numerics.Fourier.Functional.Proof

@[expose] public section

/-!
Soundness of the ordinary interval evaluation `directBound`.  The program encloses the range of the
layer, `F(s) = b + w z(s) + r ∫ z + a ∫ cos 2π(s - u) z(u) du + c ∫ sin 2π(s - u) z(u) du`, in `dF`:
the point value and the mean of `z` lie in `[zlo, zhi]`, and each sinusoidal moment of `z` in
`[-ρ, ρ]` (`moment_le`).  It then applies the functional to every function with values in that range,
with the point value `F(x)`, the mean, and the two moments of `F` enclosed independently.
`directBound_sound` states that an accepted result contains the functional of the layer of every
admissible function at every point, so a wide result of `directBound` is a wide valid enclosure.
-/

namespace Library.Numerics.Fourier.Functional

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval MeasureTheory Set Real

set_option exponentiation.threshold 4096

/-- The layer as the point term, the mean, and the two moments of `z`. -/
theorem layer_expand {z : ℝ → ℝ} (hz : IntervalIntegrable z volume 0 1) (b w r a c t : ℝ) :
    layer b w r a c z t = b + w * z t + r * (∫ s in (0 : ℝ)..1, z s) +
      a * (∫ s in (0 : ℝ)..1, cos (2 * π * (t - s)) * z s) +
        c * ∫ s in (0 : ℝ)..1, sin (2 * π * (t - s)) * z s := by
  unfold layer kernel
  have hc : IntervalIntegrable (fun s => cos (2 * π * (t - s)) * z s) volume 0 1 :=
    hz.continuousOn_mul (by fun_prop : Continuous fun s : ℝ => cos (2 * π * (t - s))).continuousOn
  have hs : IntervalIntegrable (fun s => sin (2 * π * (t - s)) * z s) volume 0 1 :=
    hz.continuousOn_mul (by fun_prop : Continuous fun s : ℝ => sin (2 * π * (t - s))).continuousOn
  have e : ∀ s, (r + a * cos (2 * π * (t - s)) + c * sin (2 * π * (t - s))) * z s =
      r * z s + a * (cos (2 * π * (t - s)) * z s) + c * (sin (2 * π * (t - s)) * z s) := by
    intro s; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((hz.const_mul _).add (hc.const_mul _)) (hs.const_mul _),
    intervalIntegral.integral_add (hz.const_mul _) (hc.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

theorem integral_cos_rev (t : ℝ) : ∫ s in (0 : ℝ)..1, cos (2 * π * (t - s)) = 0 := by
  have e : ∀ s, cos (2 * π * (t - s)) =
      cos (2 * π * t) * cos (2 * π * s) + sin (2 * π * t) * sin (2 * π * s) := by
    intro s; rw [mul_sub, cos_sub]
  simp_rw [e]
  rw [intervalIntegral.integral_add ((cont_cos.intervalIntegrable _ _).const_mul _)
      ((cont_sin.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_period,
    integral_sin_period]
  ring

theorem integral_sin_rev (t : ℝ) : ∫ s in (0 : ℝ)..1, sin (2 * π * (t - s)) = 0 := by
  have e : ∀ s, sin (2 * π * (t - s)) =
      sin (2 * π * t) * cos (2 * π * s) - cos (2 * π * t) * sin (2 * π * s) := by
    intro s; rw [mul_sub, sin_sub]
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((cont_cos.intervalIntegrable _ _).const_mul _)
      ((cont_sin.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_period,
    integral_sin_period]
  ring

/-- The layer of an integrable function is integrable on `[0, 1]`. -/
theorem layer_intervalIntegrable {z : ℝ → ℝ} (hz : IntervalIntegrable z volume 0 1)
    (b w r a c : ℝ) : IntervalIntegrable (layer b w r a c z) volume 0 1 := by
  have e : layer b w r a c z = fun t => (b + r * (∫ s in (0 : ℝ)..1, z s)) + w * z t +
      (a * (∫ s in (0 : ℝ)..1, cos (2 * π * s) * z s) -
        c * ∫ s in (0 : ℝ)..1, sin (2 * π * s) * z s) * cos (2 * π * t) +
      (a * (∫ s in (0 : ℝ)..1, sin (2 * π * s) * z s) +
        c * ∫ s in (0 : ℝ)..1, cos (2 * π * s) * z s) * sin (2 * π * t) := by
    funext t; rw [layer_eq hz]; ring
  rw [e]
  exact ((intervalIntegrable_const.add (hz.const_mul w)).add
    ((cont_cos.intervalIntegrable _ _).const_mul _)).add
    ((cont_sin.intervalIntegrable _ _).const_mul _)

theorem enc_make {lo hi : Float} {v : ℝ} (h1 : val lo ≤ v) (h2 : v ≤ val hi) :
    Encloses (make lo hi) v := fun hs => (make_sound hs).2.2.2 v h1 h2

/-- The symmetric interval `[-e, e]` holds every real of magnitude at most `e`. -/
theorem enc_symm {e : Float} {v : ℝ} (he : Finite e.toBits) (hv : |v| ≤ val e) :
    Encloses (make (-e) e) v := by
  obtain ⟨-, nv⟩ := neg_value he
  have := abs_le.mp hv
  exact enc_make (by simp only [val, nv] at *; linarith) this.2

/-- The range of `z`. -/
def dz (x : Input) : Interval := make x.zlo x.zhi

/-- The moments of `z` in `[-ρ, ρ]`. -/
def dosc (x : Input) : Interval := make (-(halfWidth x).hi) (halfWidth x).hi

/-- The range of the layer. -/
def dF (x : Input) : Interval :=
  add (add (add (point x.b) (mul (point x.w) (dz x))) (mul (point x.r) (dz x)))
    (add (mul (point x.a) (dosc x)) (mul (point x.c) (dosc x)))

/-- Half the width of the range of the layer. -/
def dR (x : Input) : Interval := mul (sub (point (dF x).hi) (point (dF x).lo)) (point 0.5)

/-- The functional applied to the range of the layer. -/
def dG (x : Input) : Interval :=
  add (add (add (point x.d) (mul (point x.p) (dF x))) (mul (point x.q0) (dF x)))
    (add (mul (point x.q1) (make (-(dR x).hi) (dR x).hi))
      (mul (point x.q2) (make (-(dR x).hi) (dR x).hi)))

theorem directCore_eq (x : Input) : directCore x =
    if (halfWidth x).status == 0 then
      if (dF x).status == 0 then
        if (dR x).status == 0 then dG x else rejected
      else rejected
    else rejected := rfl

set_option maxHeartbeats 1000000 in
/-- An accepted direct evaluation contains the functional of the layer of every admissible
function at every point. -/
theorem directCore_sound {x : Input} (h : (directCore x).status = 0) :
    EnclosesAll x (directCore x) := by
  rw [directCore_eq] at h ⊢
  by_cases h1 : (halfWidth x).status == 0
  · simp only [h1, ite_true] at h ⊢
    by_cases h2 : (dF x).status == 0
    · simp only [h2, ite_true] at h ⊢
      by_cases h3 : (dR x).status == 0
      · simp only [h3, ite_true] at h ⊢
        intro z ⟨hz, hzb⟩ t ht
        have cH := enc_halfWidth x (beq_iff_eq.mp h1)
        set F := x.layerOf z with hF
        have hFi : IntervalIntegrable F volume 0 1 := layer_intervalIntegrable hz _ _ _ _ _
        -- the range of the layer
        have rangeF : ∀ s ∈ Icc (0 : ℝ) 1, Contains (dF x) (F s) := by
          intro s hs
          obtain ⟨i1, i2⟩ := integral_between hz hzb
          have mc := moment_le (φ := fun u => cos (2 * π * (s - u))) (by fun_prop)
            (fun u => abs_cos_le_one _) (integral_cos_rev s) hz hzb
          have ms := moment_le (φ := fun u => sin (2 * π * (s - u))) (by fun_prop)
            (fun u => abs_sin_le_one _) (integral_sin_rev s) hz hzb
          beta_reduce at mc ms
          have hρ : (val x.zhi - val x.zlo) / 2 ≤ val (halfWidth x).hi := cH.2.2.2.2
          have e : ∀ v : ℝ, |v| ≤ val (halfWidth x).hi → Encloses (dosc x) v :=
            fun v hv => enc_symm cH.2.2.1 hv
          have enc := encloses_add (encloses_add (encloses_add (enc_point x.b)
              (encloses_mul (enc_point x.w) (enc_make (lo := x.zlo) (hi := x.zhi) (hzb s hs).1
                (hzb s hs).2)))
            (encloses_mul (enc_point x.r) (enc_make (lo := x.zlo) (hi := x.zhi) i1 i2)))
            (encloses_add (encloses_mul (enc_point x.a) (e _ (mc.trans hρ)))
              (encloses_mul (enc_point x.c) (e _ (ms.trans hρ))))
          have := enc (beq_iff_eq.mp h2)
          rw [hF, Input.layerOf, layer_expand hz]
          convert this using 1
          · rfl
          · ring
        obtain ⟨-, fl, fh, -, -⟩ := rangeF 0 ⟨le_refl _, zero_le_one⟩
        have hbF : ∀ s ∈ Icc (0 : ℝ) 1, val (dF x).lo ≤ F s ∧ F s ≤ val (dF x).hi :=
          fun s hs => ⟨(rangeF s hs).2.2.2.1, (rangeF s hs).2.2.2.2⟩
        obtain ⟨j1, j2⟩ := integral_between hFi hbF
        have mc := moment_le (φ := fun u => cos (2 * π * (u - t))) (by fun_prop)
          (fun u => abs_cos_le_one _) (integral_cos_shift t) hFi hbF
        have ms := moment_le (φ := fun u => sin (2 * π * (u - t))) (by fun_prop)
          (fun u => abs_sin_le_one _) (integral_sin_shift t) hFi hbF
        beta_reduce at mc ms
        have cR := encloses_of_eq (encloses_mul (encloses_sub (enc_point (dF x).hi)
          (enc_point (dF x).lo)) enc_half) (by ring : (val (dF x).hi - val (dF x).lo) * (1 / 2) =
            (val (dF x).hi - val (dF x).lo) / 2) (beq_iff_eq.mp h3)
        have e : ∀ v : ℝ, |v| ≤ val (dR x).hi → Encloses (make (-(dR x).hi) (dR x).hi) v :=
          fun v hv => enc_symm cR.2.2.1 hv
        have enc := encloses_add (encloses_add (encloses_add (enc_point x.d)
            (encloses_mul (enc_point x.p) (fun _ => rangeF t ht)))
          (encloses_mul (enc_point x.q0) (fun _ => ⟨beq_iff_eq.mp h2, fl, fh, j1, j2⟩)))
          (encloses_add (encloses_mul (enc_point x.q1) (e _ (mc.trans cR.2.2.2.2)))
            (encloses_mul (enc_point x.q2) (e _ (ms.trans cR.2.2.2.2))))
        have c := enc h
        have hG : x.G z t = val x.d + val x.p * F t + val x.q0 * (∫ s in (0 : ℝ)..1, F s) +
            (val x.q1 * (∫ s in (0 : ℝ)..1, cos (2 * π * (s - t)) * F s) +
              val x.q2 * ∫ s in (0 : ℝ)..1, sin (2 * π * (s - t)) * F s) := by
          rw [Input.G, functional_expand hFi]
          simp only [Input.coeffs, hF]
          ring
        rw [hG]
        exact ⟨c.2.2.2.1, c.2.2.2.2⟩
      · simp only [h3, Bool.false_eq_true, ite_false] at h
        exact absurd h (by decide)
    · simp only [h2, Bool.false_eq_true, ite_false] at h
      exact absurd h (by decide)
  · simp only [h1, Bool.false_eq_true, ite_false] at h
    exact absurd h (by decide)

/-- **Soundness of the direct method.**  An accepted `directBound` comes from a valid input and
contains the functional of the layer of every admissible function at every point of `[0, 1]`. -/
theorem directBound_sound {x : Input} (h : (directBound x).status = 0) :
    x.Valid ∧ EnclosesAll x (directBound x) := by
  unfold directBound at h ⊢
  by_cases hv : valid x = true
  · by_cases hc : (directCore x).status = 0
    · simp only [hv, hc, ite_true, beq_self_eq_true] at h ⊢
      exact ⟨(valid_iff x).mp hv, directCore_sound hc⟩
    · simp [hv, hc] at h
  · simp [hv] at h

end Library.Numerics.Fourier.Functional
