module

public import Library.Numerics.Burgers.Energy

@[expose] public section

/-!
An energy estimate for the Kuramoto–Sivashinsky equation `u_t + u u_x + u_xx + u_xxxx = f` with
period `L` in `x` on the times `[0, T]`.  For a candidate `v` with the same regularity and period,
the error `e = v - u` has `d/dt ∫₀ᴸ e² = ∫₀ᴸ (2 e r - v_x e² - 2 e e_xx - 2 e_xx²)`, where
`r = v_t + v v_x + v_xx + v_xxxx - f`, since the boundary terms of `v e²`, `e³`, `e e_xxx`, and
`e_x e_xx` cancel over a period (`energy_identity`).  Pointwise `-2 e e_xx - 2 e_xx² ≤ e²/2`, so
on a slab of times where `-v_x ≤ 2γ` and `∫₀ᴸ r² ≤ R²` the norm `‖e‖ = (∫₀ᴸ e²)^(1/2)` satisfies
`d‖e‖/dt ≤ λ ‖e‖ + R` with `λ = γ + 1/4`, and the integrating factor gives
`‖e(t)‖ ≤ exp(λ (t - a)) ‖e(a)‖ + R (exp(λ (t - a)) - 1)/λ` (`ks_slab`).  The slabs of a uniform
mesh chain (`ks_stability`).  The estimate needs bounds on the candidate's slope and residual and
none on the solution, and its constant grows at least as `exp(t/4)`.
-/

namespace Library.Numerics.KuramotoSivashinsky

open Set Filter Topology MeasureTheory intervalIntegral
open Library.Numerics.Burgers (Periodic periodic_deriv integral_deriv_zero continuous_slice
  continuousOn_energy hasDerivAt_energy sqrt_add_sq_le)

/-- Regularity of `w` with its derivatives `wt` and `wx`, `wxx`, `wxxx`, `wxxxx` on `ℝ × [0, T]`:
`w` is continuous on `ℝ × [0, T]`; the derivatives are continuous on `ℝ × (0, T)`; and at every
point of `ℝ × (0, T)` `wt` is the derivative of `w` in `t`, `wx` that of `w` in `x`, and each of
`wxx`, `wxxx`, `wxxxx` that of the previous one in `x`.  This is the class
`C^{4,1}(ℝ × (0, T)) ∩ C(ℝ × [0, T])`. -/
structure Smooth4 (T : ℝ) (w wt wx wxx wxxx wxxxx : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (univ ×ˢ Icc 0 T)
  contt : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) (univ ×ˢ Ioo 0 T)
  contx : ContinuousOn (fun p : ℝ × ℝ => wx p.1 p.2) (univ ×ˢ Ioo 0 T)
  contxx : ContinuousOn (fun p : ℝ × ℝ => wxx p.1 p.2) (univ ×ˢ Ioo 0 T)
  contxxx : ContinuousOn (fun p : ℝ × ℝ => wxxx p.1 p.2) (univ ×ˢ Ioo 0 T)
  contxxxx : ContinuousOn (fun p : ℝ × ℝ => wxxxx p.1 p.2) (univ ×ˢ Ioo 0 T)
  dt : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => w x s) (wt x t) t
  dx : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun y => w y t) (wx x t) x
  dxx : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun y => wx y t) (wxx x t) x
  dxxx : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun y => wxx y t) (wxxx x t) x
  dxxxx : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun y => wxxx y t) (wxxxx x t) x

/-- `u` is a classical solution of `u_t + u u_x + u_xx + u_xxxx = f` on `ℝ × (0, T)` with period
`L` in `x` and `u(x, 0) = u0(x)`. -/
def IsKSSolution (L T : ℝ) (f : ℝ → ℝ → ℝ) (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ ut ux uxx uxxx uxxxx : ℝ → ℝ → ℝ, Smooth4 T u ut ux uxx uxxx uxxxx ∧ Periodic L T u ∧
    (∀ x, ∀ t ∈ Ioo 0 T, ut x t + u x t * ux x t + uxx x t + uxxxx x t = f x t) ∧
    ∀ x, u x 0 = u0 x

/-! ### One variable -/

/-- **The energy identity at one time.**  With
`e_t = r - v e_x - v_x e + e e_x - e_xx - e_xxxx`, which is the equation of the error,
`∫₀ᴸ 2 e e_t = ∫₀ᴸ (2 e r - v_x e² - 2 e e_xx - 2 e_xx²)` when `e`, `e_x`, `e_xx`, `e_xxx`, and
`v` take the same values at `0` and `L`. -/
theorem energy_identity {L : ℝ} {e ex exx exxx exxxx v vx r : ℝ → ℝ}
    (he : ∀ y, HasDerivAt e (ex y) y) (hex : ∀ y, HasDerivAt ex (exx y) y)
    (hexx : ∀ y, HasDerivAt exx (exxx y) y) (hexxx : ∀ y, HasDerivAt exxx (exxxx y) y)
    (hv : ∀ y, HasDerivAt v (vx y) y) (hvx : Continuous vx)
    (hexxxx : ContinuousOn exxxx (uIcc 0 L)) (hr : ContinuousOn r (uIcc 0 L))
    (hpe : e L = e 0) (hpex : ex L = ex 0) (hpexx : exx L = exx 0) (hpexxx : exxx L = exxx 0)
    (hpv : v L = v 0) :
    ∫ y in (0 : ℝ)..L, 2 * e y *
        (r y - v y * ex y - vx y * e y + e y * ex y - exx y - exxxx y) =
      ∫ y in (0 : ℝ)..L, (2 * e y * r y - vx y * e y ^ 2 - 2 * e y * exx y - 2 * exx y ^ 2) := by
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun y => (he y).continuousAt
  have cex : Continuous ex := continuous_iff_continuousAt.mpr fun y => (hex y).continuousAt
  have cexx : Continuous exx := continuous_iff_continuousAt.mpr fun y => (hexx y).continuousAt
  have cexxx : Continuous exxx := continuous_iff_continuousAt.mpr fun y => (hexxx y).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun y => (hv y).continuousAt
  -- the four exact derivatives
  have d1 : ∀ y, HasDerivAt (fun z => v z * e z ^ 2)
      (vx y * e y ^ 2 + v y * (2 * e y * ex y)) y := fun y =>
    ((hv y).fun_mul ((he y).fun_mul (he y))).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by ring)
  have d2 : ∀ y, HasDerivAt (fun z => e z ^ 3) (3 * e y ^ 2 * ex y) y := fun y =>
    (((he y).fun_mul (he y)).fun_mul (he y)).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by ring)
  have d3 : ∀ y, HasDerivAt (fun z => e z * exxx z) (ex y * exxx y + e y * exxxx y) y :=
    fun y => (he y).mul (hexxx y)
  have d4 : ∀ y, HasDerivAt (fun z => ex z * exx z) (exx y * exx y + ex y * exxx y) y :=
    fun y => (hex y).mul (hexx y)
  have i1 := integral_deriv_zero (L := L) d1 (by fun_prop) (by simp only [hpv, hpe])
  have i2 := integral_deriv_zero (L := L) d2 (by fun_prop) (by simp only [hpe])
  have i3 := integral_deriv_zero (L := L) d3
    ((cex.mul cexxx).continuousOn.add (ce.continuousOn.mul hexxxx)) (by simp only [hpe, hpexxx])
  have i4 := integral_deriv_zero (L := L) d4 (by fun_prop) (by simp only [hpex, hpexx])
  have ii : ∀ {g : ℝ → ℝ}, ContinuousOn g (uIcc 0 L) → IntervalIntegrable g volume 0 L :=
    fun h => h.intervalIntegrable
  -- the integrand as the claimed integrand plus multiples of the four derivatives
  have key : ∀ y, 2 * e y * (r y - v y * ex y - vx y * e y + e y * ex y - exx y - exxxx y) =
      (2 * e y * r y - vx y * e y ^ 2 - 2 * e y * exx y - 2 * exx y ^ 2) -
        (vx y * e y ^ 2 + v y * (2 * e y * ex y)) + (2 / 3) * (3 * e y ^ 2 * ex y) -
        2 * (ex y * exxx y + e y * exxxx y) + 2 * (exx y * exx y + ex y * exxx y) :=
    fun y => by ring
  simp_rw [key]
  have A : IntervalIntegrable
      (fun y => 2 * e y * r y - vx y * e y ^ 2 - 2 * e y * exx y - 2 * exx y ^ 2) volume 0 L :=
    ii ((((continuous_const.mul ce).continuousOn.mul hr).sub
      (hvx.mul (ce.pow 2)).continuousOn).sub ((continuous_const.mul ce).mul cexx).continuousOn
      |>.sub (continuous_const.mul (cexx.pow 2)).continuousOn)
  have B : IntervalIntegrable (fun y => vx y * e y ^ 2 + v y * (2 * e y * ex y)) volume 0 L :=
    ii (by fun_prop)
  have C : IntervalIntegrable (fun y => (2 / 3 : ℝ) * (3 * e y ^ 2 * ex y)) volume 0 L :=
    ii (by fun_prop)
  have D : IntervalIntegrable (fun y => 2 * (ex y * exxx y + e y * exxxx y)) volume 0 L :=
    ii (continuousOn_const.mul ((cex.mul cexxx).continuousOn.add (ce.continuousOn.mul hexxxx)))
  have E : IntervalIntegrable (fun y => 2 * (exx y * exx y + ex y * exxx y)) volume 0 L :=
    ii (by fun_prop)
  rw [integral_add (((A.sub B).add C).sub D) E, integral_sub ((A.sub B).add C) D,
    integral_add (A.sub B) C, integral_sub A B, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, i1, i2, i3, i4]
  ring

/-! ### Growth on a slab -/

/-- **Growth on a slab with the integrating factor.**  If `E ≥ 0` is continuous on `[a, b]` and,
inside, its derivative is at most `2λ E + 2 (R + η) √(E + η²)` for every `η > 0`, where `λ > 0`,
then `√E(t) ≤ exp(λ (t - a)) √E(a) + R (exp(λ (t - a)) - 1)/λ` on `[a, b]`. -/
theorem slab_growth_exact {E E' : ℝ → ℝ} {a b lam R : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    (hE : ContinuousOn E (Icc a b)) (hE0 : ∀ s ∈ Icc a b, 0 ≤ E s)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt E (E' s) s)
    (hb : ∀ s ∈ Ioo a b, ∀ η > 0,
      E' s ≤ 2 * lam * E s + 2 * (R + η) * Real.sqrt (E s + η ^ 2)) :
    ∀ t ∈ Icc a b, Real.sqrt (E t) ≤
      Real.exp (lam * (t - a)) * Real.sqrt (E a) + R * (Real.exp (lam * (t - a)) - 1) / lam := by
  intro t ht
  have hx1 : 1 ≤ Real.exp (lam * (t - a)) := Real.one_le_exp (mul_nonneg hlam.le (by linarith [ht.1]))
  have key : ∀ η > 0, Real.sqrt (E t) ≤ Real.exp (lam * (t - a)) * (Real.sqrt (E a) + η) +
      (R + η) * (Real.exp (lam * (t - a)) - 1) / lam := by
    intro η hη
    set F : ℝ → ℝ := fun s => Real.sqrt (E s + η ^ 2) with hF
    set G : ℝ → ℝ := fun s => Real.exp (-(lam * (s - a))) * (F s + (R + η) / lam) with hG
    have Fpos : ∀ s ∈ Icc a b, 0 < E s + η ^ 2 := fun s hs => by
      have := hE0 s hs; positivity
    have hcont : ContinuousOn G (Icc a b) := by
      refine ContinuousOn.mul (by fun_prop) ((hE.add continuousOn_const).sqrt.add continuousOn_const)
    have hderiv : ∀ s ∈ Ioo a b, HasDerivAt G
        (Real.exp (-(lam * (s - a))) * (-lam) * (F s + (R + η) / lam) +
          Real.exp (-(lam * (s - a))) * (E' s / (2 * Real.sqrt (E s + η ^ 2)))) s := by
      intro s hs
      have hEs := Fpos s (Ioo_subset_Icc_self hs)
      have h1 : HasDerivAt (fun s => Real.exp (-(lam * (s - a))))
          (Real.exp (-(lam * (s - a))) * (-lam)) s := by
        have hin : HasDerivAt (fun s => -(lam * (s - a))) (-(lam * 1)) s :=
          (((hasDerivAt_id' s).sub_const a).const_mul lam).neg
        exact hin.exp.congr_deriv (by ring)
      have h2 : HasDerivAt F (E' s / (2 * Real.sqrt (E s + η ^ 2))) s :=
        ((hd s hs).add_const (η ^ 2)).sqrt hEs.ne'
      exact h1.mul (h2.add_const ((R + η) / lam))
    have hanti : AntitoneOn G (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hderiv s hs).deriv]
        have hEs := Fpos s (Ioo_subset_Icc_self hs)
        have hE0s := hE0 s (Ioo_subset_Icc_self hs)
        set q := Real.sqrt (E s + η ^ 2)
        have hq : 0 < q := Real.sqrt_pos.mpr hEs
        have hqq : q ^ 2 = E s + η ^ 2 := Real.sq_sqrt hEs.le
        have hEq : E s ≤ q ^ 2 := by rw [hqq]; nlinarith
        have hbs := hb s hs η hη
        -- E'/(2q) ≤ λ q + (R + η)
        have hfrac : E' s / (2 * q) ≤ lam * q + (R + η) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hEq hlam.le]
        set w := Real.exp (-(lam * (s - a)))
        have hw0 : 0 < w := Real.exp_pos _
        have e1 : w * (-lam) * (q + (R + η) / lam) = -(w * (lam * q + (R + η))) := by
          field_simp
        rw [e1]
        have := mul_le_mul_of_nonneg_left hfrac hw0.le
        linarith
    have hGa := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    simp only [hG, hF, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] at hGa
    have hexp : Real.exp (lam * (t - a)) * Real.exp (-(lam * (t - a))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hF_t : Real.sqrt (E t + η ^ 2) + (R + η) / lam ≤
        Real.exp (lam * (t - a)) * (Real.sqrt (E a + η ^ 2) + (R + η) / lam) := by
      have hpos := Real.exp_pos (lam * (t - a))
      have := mul_le_mul_of_nonneg_left hGa hpos.le
      rw [← mul_assoc, hexp, one_mul] at this
      exact this
    have hEt := hE0 t ht
    have hEa := hE0 a ⟨le_rfl, ht.1.trans ht.2⟩
    have hsa := sqrt_add_sq_le hEa hη.le
    have hexp0 := Real.exp_pos (lam * (t - a))
    calc Real.sqrt (E t) ≤ Real.sqrt (E t + η ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ ≤ Real.exp (lam * (t - a)) * Real.sqrt (E a + η ^ 2) +
          (R + η) * (Real.exp (lam * (t - a)) - 1) / lam := by
        have e2 : Real.exp (lam * (t - a)) * (Real.sqrt (E a + η ^ 2) + (R + η) / lam) -
            (R + η) / lam = Real.exp (lam * (t - a)) * Real.sqrt (E a + η ^ 2) +
              (R + η) * (Real.exp (lam * (t - a)) - 1) / lam := by
          field_simp; ring
        linarith
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hsa hexp0.le
        linarith
  -- let η tend to 0
  by_contra hlt
  push Not at hlt
  set gap := Real.sqrt (E t) -
    (Real.exp (lam * (t - a)) * Real.sqrt (E a) + R * (Real.exp (lam * (t - a)) - 1) / lam)
  have hgap : 0 < gap := by simp only [gap]; linarith
  set c := Real.exp (lam * (t - a)) + (Real.exp (lam * (t - a)) - 1) / lam
  have hc : 0 < c := by
    have : 0 ≤ (Real.exp (lam * (t - a)) - 1) / lam := div_nonneg (by linarith) hlam.le
    simp only [c]; linarith
  have := key (gap / (2 * c)) (by positivity)
  have e1 : Real.exp (lam * (t - a)) * (Real.sqrt (E a) + gap / (2 * c)) +
      (R + gap / (2 * c)) * (Real.exp (lam * (t - a)) - 1) / lam =
      (Real.exp (lam * (t - a)) * Real.sqrt (E a) + R * (Real.exp (lam * (t - a)) - 1) / lam) +
        c * (gap / (2 * c)) := by
    simp only [c]; ring
  have e2 : c * (gap / (2 * c)) = gap / 2 := by field_simp
  rw [e1, e2] at this
  simp only [gap] at this
  linarith

/-- The integrand's bound at one point: with `-v_x ≤ 2γ` and `A, B > 0`,
`2 e r - v_x e² - 2 e e_xx - 2 e_xx² ≤ (A/B) e² + (B/A) r² + 2 (γ + 1/4) e²`. -/
theorem integrand_le {e d r vx γ A B : ℝ} (hA : 0 < A) (hB : 0 < B) (h1 : -vx ≤ 2 * γ) :
    2 * e * r - vx * e ^ 2 - 2 * e * d - 2 * d ^ 2 ≤
      (A / B) * e ^ 2 + (B / A) * r ^ 2 + 2 * (γ + 1 / 4) * e ^ 2 := by
  have h2 : 2 * e * r ≤ (A / B) * e ^ 2 + (B / A) * r ^ 2 := by
    have hsq : 0 ≤ (A * e - B * r) ^ 2 / (A * B) := by positivity
    have : (A / B) * e ^ 2 + (B / A) * r ^ 2 - 2 * e * r = (A * e - B * r) ^ 2 / (A * B) := by
      field_simp
      ring
    linarith
  have h3 : -vx * e ^ 2 ≤ 2 * γ * e ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg e)
  have h4 : -2 * e * d - 2 * d ^ 2 ≤ (1 / 2) * e ^ 2 := by
    nlinarith [sq_nonneg (2 * d + e)]
  linarith

/-! ### Stability -/

/-- **Growth of the error on a slab of times.**  For a classical solution `u` and a candidate `v`
with the same regularity and period, if `-v_x ≤ 2γ` on `[0, L] × (a, b)` with `γ ≥ 0` and the
residual `r = v_t + v v_x + v_xx + v_xxxx - f` has `∫₀ᴸ r² ≤ R²` at every time of `(a, b)`, then
with `λ = γ + 1/4`, `‖v - u‖(t) ≤ exp(λ (t - a)) ‖v - u‖(a) + R (exp(λ (t - a)) - 1)/λ` on
`[a, b]`, where `‖w‖(t)` is `(∫₀ᴸ w(x, t)² dx)^(1/2)`. -/
theorem ks_slab {L T : ℝ} {f : ℝ → ℝ → ℝ} {u0 : ℝ → ℝ}
    {u v vt vx vxx vxxx vxxxx : ℝ → ℝ → ℝ} (hu : IsKSSolution L T f u0 u)
    (hv : Smooth4 T v vt vx vxx vxxx vxxxx) (hvp : Periodic L T v) {a b γ R : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ T) (hγ : 0 ≤ γ) (hR : 0 ≤ R)
    (hslope : ∀ x ∈ Icc 0 L, ∀ t ∈ Ioo a b, -vx x t ≤ 2 * γ)
    (hres : ∀ t ∈ Ioo a b,
      ∫ x in (0 : ℝ)..L, (vt x t + v x t * vx x t + vxx x t + vxxxx x t - f x t) ^ 2 ≤ R ^ 2)
    (hL : 0 ≤ L) :
    ∀ t ∈ Icc a b, Real.sqrt (∫ x in (0 : ℝ)..L, (v x t - u x t) ^ 2) ≤
      Real.exp ((γ + 1 / 4) * (t - a)) * Real.sqrt (∫ x in (0 : ℝ)..L, (v x a - u x a) ^ 2) +
        R * (Real.exp ((γ + 1 / 4) * (t - a)) - 1) / (γ + 1 / 4) := by
  obtain ⟨ut, ux, uxx, uxxx, uxxxx, hus, hup, hpde, -⟩ := hu
  have hfc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ioo 0 T) :=
    (((hus.contt.add ((hus.cont.mono (prod_mono subset_rfl Ioo_subset_Icc_self)).mul
      hus.contx)).add hus.contxx).add hus.contxxxx).congr
      fun p hp => (hpde p.1 p.2 hp.2).symm
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hT : 0 ≤ T := ha.trans (hab.trans hb)
  have hsubI : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hsubO : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha hb
  have hec : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2 - u p.1 p.2) (univ ×ˢ Icc 0 T) :=
    hv.cont.sub hus.cont
  have hEc := (continuousOn_energy (L := L) (e := fun x s => v x s - u x s) hT hec).mono hsubI
  have hecO : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2 - u p.1 p.2) (univ ×ˢ Ioo 0 T) :=
    hec.mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hetc : ContinuousOn (fun p : ℝ × ℝ => vt p.1 p.2 - ut p.1 p.2) (univ ×ˢ Ioo 0 T) :=
    hv.contt.sub hus.contt
  have hdE : ∀ s ∈ Ioo a b, HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, (v x s - u x s) ^ 2)
      (∫ x in (0 : ℝ)..L, 2 * (v x s - u x s) * (vt x s - ut x s)) s := fun s hs =>
    hasDerivAt_energy (e := fun x s => v x s - u x s) (et := fun x s => vt x s - ut x s) hecO hetc
      (fun x s hs' => (hv.dt x s hs').sub (hus.dt x s hs')) (hsubO hs)
  refine slab_growth_exact (by linarith) hR hEc
    (fun s _ => intervalIntegral.integral_nonneg hL fun x _ => sq_nonneg _) hdE ?_ t ht
  intro s hs η hη
  have hs0 := hsubO hs
  have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs0
  -- the functions of `x` at the time `s`
  have cv := continuous_slice hv.cont hsI
  have cu := continuous_slice hus.cont hsI
  have cvx := continuous_slice hv.contx hs0
  have cvxx := continuous_slice hv.contxx hs0
  have cuxx := continuous_slice hus.contxx hs0
  have cvxxxx := continuous_slice hv.contxxxx hs0
  have cuxxxx := continuous_slice hus.contxxxx hs0
  have cvt := continuous_slice hv.contt hs0
  have cf := continuous_slice hfc hs0
  set E := ∫ x in (0 : ℝ)..L, (v x s - u x s) ^ 2 with hEdef
  set r : ℝ → ℝ := fun y => vt y s + v y s * vx y s + vxx y s + vxxxx y s - f y s with hr
  -- the integrand of the derivative through the equation of `u`
  have hpt : ∀ y, 2 * (v y s - u y s) * (vt y s - ut y s) =
      2 * (v y s - u y s) * (r y - v y s * (vx y s - ux y s) - vx y s * (v y s - u y s) +
        (v y s - u y s) * (vx y s - ux y s) - (vxx y s - uxx y s) - (vxxxx y s - uxxxx y s)) :=
    fun y => by
      have := hpde y s hs0
      simp only [hr]
      rw [show ut y s = f y s - u y s * ux y s - uxx y s - uxxxx y s by linarith]
      ring
  simp_rw [hpt]
  have hper : ∀ (w : ℝ → ℝ → ℝ), Periodic L T w → w L s = w 0 s := fun w hw => by
    simpa using hw 0 s hsI
  have hperx : ∀ (w wx : ℝ → ℝ → ℝ), (∀ y, w (y + L) s = w y s) →
      (∀ y, HasDerivAt (fun z => w z s) (wx y s) y) → ∀ y, wx (y + L) s = wx y s :=
    fun w wx hw hd => periodic_deriv (g := fun z => w z s) hw hd
  have pv : ∀ y, v (y + L) s = v y s := fun y => hvp y s hsI
  have pu : ∀ y, u (y + L) s = u y s := fun y => hup y s hsI
  have pvx := hperx v vx pv fun y => hv.dx y s hs0
  have pux := hperx u ux pu fun y => hus.dx y s hs0
  have pvxx := hperx vx vxx pvx fun y => hv.dxx y s hs0
  have puxx := hperx ux uxx pux fun y => hus.dxx y s hs0
  have pvxxx := hperx vxx vxxx pvxx fun y => hv.dxxx y s hs0
  have puxxx := hperx uxx uxxx puxx fun y => hus.dxxx y s hs0
  have v0 : v L s = v 0 s := by simpa using pv 0
  have u0' : u L s = u 0 s := by simpa using pu 0
  have vx0 : vx L s = vx 0 s := by simpa using pvx 0
  have ux0 : ux L s = ux 0 s := by simpa using pux 0
  have vxx0 : vxx L s = vxx 0 s := by simpa using pvxx 0
  have uxx0 : uxx L s = uxx 0 s := by simpa using puxx 0
  have vxxx0 : vxxx L s = vxxx 0 s := by simpa using pvxxx 0
  have uxxx0 : uxxx L s = uxxx 0 s := by simpa using puxxx 0
  rw [energy_identity (L := L) (e := fun y => v y s - u y s)
    (ex := fun y => vx y s - ux y s) (exx := fun y => vxx y s - uxx y s)
    (exxx := fun y => vxxx y s - uxxx y s) (exxxx := fun y => vxxxx y s - uxxxx y s)
    (v := fun y => v y s) (vx := fun y => vx y s) (r := r)
    (fun y => (hv.dx y s hs0).sub (hus.dx y s hs0)) (fun y => (hv.dxx y s hs0).sub (hus.dxx y s hs0))
    (fun y => (hv.dxxx y s hs0).sub (hus.dxxx y s hs0))
    (fun y => (hv.dxxxx y s hs0).sub (hus.dxxxx y s hs0))
    (fun y => hv.dx y s hs0) cvx (cvxxxx.sub cuxxxx).continuousOn (by simp only [hr]; fun_prop)
    (by simp only [v0, u0']) (by simp only [vx0, ux0]) (by simp only [vxx0, uxx0])
    (by simp only [vxxx0, uxxx0]) v0]
  -- the bound of the integrand
  have cr : Continuous r := by simp only [hr]; fun_prop
  have ce : Continuous fun y => v y s - u y s := cv.sub cu
  have cexx : Continuous fun y => vxx y s - uxx y s := cvxx.sub cuxx
  have ii : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume 0 L :=
    fun h => h.intervalIntegrable 0 L
  set F := Real.sqrt (E + η ^ 2) with hF
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hL fun x _ => sq_nonneg _
  have hFpos : 0 < F := Real.sqrt_pos.mpr (by positivity)
  have hFF : E ≤ F ^ 2 := by rw [hF, Real.sq_sqrt (by positivity)]; nlinarith
  set R' := R + η with hR'
  have hR'pos : 0 < R' := by linarith
  have step1 : ∫ y in (0 : ℝ)..L, (2 * (v y s - u y s) * r y - vx y s * (v y s - u y s) ^ 2 -
      2 * (v y s - u y s) * (vxx y s - uxx y s) - 2 * (vxx y s - uxx y s) ^ 2) ≤
      ∫ y in (0 : ℝ)..L, ((R' / F) * (v y s - u y s) ^ 2 + (F / R') * r y ^ 2 +
        2 * (γ + 1 / 4) * (v y s - u y s) ^ 2) := by
    refine intervalIntegral.integral_mono_on hL (ii (by fun_prop)) (ii (by fun_prop)) fun y hy => ?_
    exact integrand_le hR'pos hFpos (hslope y hy s hs)
  have step2 : ∫ y in (0 : ℝ)..L, ((R' / F) * (v y s - u y s) ^ 2 + (F / R') * r y ^ 2 +
      2 * (γ + 1 / 4) * (v y s - u y s) ^ 2) =
      (R' / F) * E + (F / R') * (∫ y in (0 : ℝ)..L, r y ^ 2) + 2 * (γ + 1 / 4) * E := by
    rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hrr : ∫ y in (0 : ℝ)..L, r y ^ 2 ≤ R ^ 2 := hres s hs
  have step3 : (R' / F) * E + (F / R') * (∫ y in (0 : ℝ)..L, r y ^ 2) ≤ 2 * R' * F := by
    have e1 : (R' / F) * E ≤ R' * F := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hFpos]; nlinarith
    have e2 : (F / R') * (∫ y in (0 : ℝ)..L, r y ^ 2) ≤ R' * F := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR'pos]
      have : R ^ 2 ≤ R' ^ 2 := by nlinarith
      nlinarith
    linarith
  rw [hR'] at step3
  linarith [step1, step2]

/-- **Chaining slabs.**  Let `g` be a grid with steps `Δ ≥ 0`.  If a nonnegative `F` satisfies on
each slab `[g j, g (j + 1)]`, `j < N`, the bound
`F(t) ≤ exp(λ_j (t - g j)) F(g j) + R_j (exp(λ_j (t - g j)) - 1)/λ_j` with `λ_j > 0` and
`R_j ≥ 0`, and if `F(g 0) ≤ Q_0` and `exp(λ_j Δ) Q_j + R_j (exp(λ_j Δ) - 1)/λ_j ≤ Q_{j+1}`, then
`F ≤ Q_N` on `[g 0, g N]`. -/
theorem slab_chain {N : ℕ} (hN : 0 < N) {g : ℕ → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ j, g (j + 1) - g j = Δ) {F : ℝ → ℝ} (hF : ∀ t, 0 ≤ F t) {lam R Q : ℕ → ℝ}
    (hlam : ∀ j < N, 0 < lam j) (hR : ∀ j < N, 0 ≤ R j)
    (hslab : ∀ j < N, ∀ t ∈ Icc (g j) (g (j + 1)),
      F t ≤ Real.exp (lam j * (t - g j)) * F (g j) +
        R j * (Real.exp (lam j * (t - g j)) - 1) / lam j)
    (hQ0 : F (g 0) ≤ Q 0)
    (hQ : ∀ j < N, Real.exp (lam j * Δ) * Q j + R j * (Real.exp (lam j * Δ) - 1) / lam j ≤
      Q (j + 1)) :
    ∀ t ∈ Icc (g 0) (g N), F t ≤ Q N := by
  -- the bound at a time of a slab by the bound at its end
  have hmono : ∀ j < N, ∀ τ, τ ≤ Δ → ∀ q, 0 ≤ q →
      Real.exp (lam j * τ) * q + R j * (Real.exp (lam j * τ) - 1) / lam j ≤
        Real.exp (lam j * Δ) * q + R j * (Real.exp (lam j * Δ) - 1) / lam j := by
    intro j hj τ hτ q hq
    have he : Real.exp (lam j * τ) ≤ Real.exp (lam j * Δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ (hlam j hj).le)
    have h1 := mul_le_mul_of_nonneg_right he hq
    have h2 : R j * (Real.exp (lam j * τ) - 1) / lam j ≤
        R j * (Real.exp (lam j * Δ) - 1) / lam j :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (hR j hj)) (hlam j hj).le
    linarith
  have hstart : ∀ j ≤ N, F (g j) ≤ Q j := by
    intro j
    induction j with
    | zero => intro _; exact hQ0
    | succ j ih =>
      intro hj
      have hjN : j < N := by omega
      have h1 := hslab j hjN (g (j + 1)) ⟨by linarith [hstep j], le_rfl⟩
      rw [hstep j] at h1
      refine h1.trans (le_trans ?_ (hQ j hjN))
      have := mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos (lam j * Δ)).le
      linarith
  have hQmono : ∀ j < N, Q j ≤ Q (j + 1) := fun j hj => by
    have hq0 : 0 ≤ Q j := (hF _).trans (hstart j hj.le)
    refine le_trans ?_ (hQ j hj)
    have he1 : 1 ≤ Real.exp (lam j * Δ) := Real.one_le_exp (mul_nonneg (hlam j hj).le hΔ)
    have : 0 ≤ R j * (Real.exp (lam j * Δ) - 1) / lam j :=
      div_nonneg (mul_nonneg (hR j hj) (by linarith)) (hlam j hj).le
    nlinarith
  have hQN : ∀ j ≤ N, Q j ≤ Q N := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih => exact (hQmono k hk).trans ih
  intro t ht
  -- the slab that holds `t`
  have hbracket : ∀ M : ℕ, 0 < M → M ≤ N → t ≤ g M → ∃ j < M, g j ≤ t ∧ t ≤ g (j + 1) := by
    intro M
    induction M with
    | zero => intro h; omega
    | succ M ih =>
      intro _ hM htM
      by_cases h : g M ≤ t
      · exact ⟨M, by omega, h, htM⟩
      · rcases Nat.eq_zero_or_pos M with rfl | hpos
        · exact absurd ht.1 h
        · obtain ⟨j, hj, h1, h2⟩ := ih hpos (by omega) (by linarith)
          exact ⟨j, by omega, h1, h2⟩
  obtain ⟨j, hj, h1, h2⟩ := hbracket N hN le_rfl ht.2
  have hb := hslab j hj t ⟨h1, h2⟩
  have hτ : t - g j ≤ Δ := by linarith [hstep j]
  refine hb.trans (le_trans ?_ ((hQ j hj).trans (hQN (j + 1) hj)))
  have := hmono j hj (t - g j) hτ (F (g j)) (hF _)
  have h3 := mul_le_mul_of_nonneg_left (hstart j hj.le) (Real.exp_pos (lam j * Δ)).le
  linarith

/-- **Stability of the Kuramoto–Sivashinsky equation in the energy norm.**  Divide `[0, T]` into
`N` slabs `[T j / N, T (j + 1) / N]`.  For a classical solution `u` and a candidate `v` with the
same regularity and period, if for each `j < N`, at the interior times of slab `j`, the slope
satisfies `-v_x ≤ 2 γ_j` with `γ_j ≥ 0` and the residual `r = v_t + v v_x + v_xx + v_xxxx - f`
satisfies `∫₀ᴸ r² ≤ R_j²` with `R_j ≥ 0`, and with `λ_j = γ_j + 1/4`,
`‖v(·, 0) - u0‖ ≤ Q_0` and `exp(λ_j T/N) Q_j + R_j (exp(λ_j T/N) - 1)/λ_j ≤ Q_{j+1}`, then
`‖v(·, t) - u(·, t)‖ ≤ Q_N` at every time `t` of `[0, T]`. -/
theorem ks_stability {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) {f : ℝ → ℝ → ℝ} {u0 : ℝ → ℝ}
    {u v vt vx vxx vxxx vxxxx : ℝ → ℝ → ℝ} (hu : IsKSSolution L T f u0 u)
    (hv : Smooth4 T v vt vx vxx vxxx vxxxx) (hvp : Periodic L T v)
    {N : ℕ} (hN : 0 < N) {γ R Q : ℕ → ℝ} (hγ : ∀ j < N, 0 ≤ γ j) (hR : ∀ j < N, 0 ≤ R j)
    (hslope : ∀ j < N, ∀ x ∈ Icc 0 L, ∀ t ∈ Ioo (T * j / N) (T * (j + 1) / N),
      -vx x t ≤ 2 * γ j)
    (hres : ∀ j < N, ∀ t ∈ Ioo (T * j / N) (T * (j + 1) / N),
      ∫ x in (0 : ℝ)..L, (vt x t + v x t * vx x t + vxx x t + vxxxx x t - f x t) ^ 2 ≤ R j ^ 2)
    (hQ0 : Real.sqrt (∫ x in (0 : ℝ)..L, (v x 0 - u0 x) ^ 2) ≤ Q 0)
    (hQ : ∀ j < N, Real.exp ((γ j + 1 / 4) * (T / N)) * Q j +
      R j * (Real.exp ((γ j + 1 / 4) * (T / N)) - 1) / (γ j + 1 / 4) ≤ Q (j + 1)) :
    ∀ t ∈ Icc 0 T, Real.sqrt (∫ x in (0 : ℝ)..L, (v x t - u x t) ^ 2) ≤ Q N := by
  have hu' := hu
  obtain ⟨-, -, -, -, -, -, -, -, hu0⟩ := hu'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : ∀ j : ℕ, T * ((j + 1 : ℕ) : ℝ) / N = T * ((j : ℝ) + 1) / N := fun j => by push_cast; ring
  have chain := slab_chain hN (g := fun j => T * j / N) (Δ := T / N) (by positivity)
    (fun j => by push_cast; ring)
    (F := fun t => Real.sqrt (∫ x in (0 : ℝ)..L, (v x t - u x t) ^ 2))
    (fun _ => Real.sqrt_nonneg _) (lam := fun j => γ j + 1 / 4)
    (fun j hj => by have := hγ j hj; show (0 : ℝ) < γ j + 1 / 4; linarith) hR
    (fun j hj t ht => by
      rw [hb] at ht
      have hgT : T * ((j : ℝ) + 1) / N ≤ T := by
        rw [div_le_iff₀ hNr]
        have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
        nlinarith
      exact ks_slab hu hv hvp (by positivity) hgT (hγ j hj) (hR j hj)
        (fun x hx t ht' => hslope j hj x hx t ht') (fun t ht' => hres j hj t ht') hL t ht)
    (by simpa only [Nat.cast_zero, mul_zero, zero_div, hu0] using hQ0) hQ
  intro t ht
  refine chain t ⟨?_, ?_⟩
  · simpa using ht.1
  · show t ≤ T * (N : ℝ) / N
    rw [mul_div_assoc, div_self hNr.ne', mul_one]; exact ht.2

end Library.Numerics.KuramotoSivashinsky
