module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
An energy estimate for the viscous Burgers equation `u_t + u u_x - ν u_xx = f` with period `L` in
`x` on the times `[0, T]`.  For a candidate `v` with the same regularity and period, the error
`e = v - u` has `d/dt ∫₀ᴸ e² = ∫₀ᴸ (2 e r - v_x e² - 2ν e_x²)`, where `r = v_t + v v_x - ν v_xx - f`,
since the boundary terms of `v e²`, `e³`, and `e e_x` cancel over a period (`energy_identity`).
On a slab of times where `-v_x ≤ 2γ` and `∫₀ᴸ r² ≤ R²`, the norm `‖e‖ = (∫₀ᴸ e²)^(1/2)` grows at
most as `exp(γ (t - a)) (‖e(a)‖ + R (t - a))` (`burgers_slab`), and the slabs of a uniform mesh
chain (`burgers_stability`).  The estimate needs a bound on the candidate's slope and none on the
solution.
-/

namespace Library.Numerics.Burgers

open Set Filter Topology MeasureTheory intervalIntegral

/-- Regularity of `w` with its derivatives `wt`, `wx`, `wxx` on `ℝ × [0, T]`: `w` is continuous on
`ℝ × [0, T]`; `wt`, `wx`, and `wxx` are continuous on `ℝ × (0, T)`; and at every point of
`ℝ × (0, T)` they are the derivative of `w` in `t`, the derivative of `w` in `x`, and the derivative
of `wx` in `x`.  This is the class `C^{2,1}(ℝ × (0, T)) ∩ C(ℝ × [0, T])`. -/
structure Smooth (T : ℝ) (w wt wx wxx : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (univ ×ˢ Icc 0 T)
  contt : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) (univ ×ˢ Ioo 0 T)
  contx : ContinuousOn (fun p : ℝ × ℝ => wx p.1 p.2) (univ ×ˢ Ioo 0 T)
  contxx : ContinuousOn (fun p : ℝ × ℝ => wxx p.1 p.2) (univ ×ˢ Ioo 0 T)
  dt : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => w x s) (wt x t) t
  dx : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun y => w y t) (wx x t) x
  dxx : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun y => wx y t) (wxx x t) x

/-- `w` has the period `L` in `x` at every time of `[0, T]`. -/
def Periodic (L T : ℝ) (w : ℝ → ℝ → ℝ) : Prop := ∀ x, ∀ t ∈ Icc 0 T, w (x + L) t = w x t

/-- `u` is a classical solution of `u_t + u u_x - ν u_xx = f` on `ℝ × (0, T)` with period `L` in
`x` and `u(x, 0) = u0(x)`. -/
def IsBurgersSolution (ν L T : ℝ) (f : ℝ → ℝ → ℝ) (u0 : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ ut ux uxx : ℝ → ℝ → ℝ, Smooth T u ut ux uxx ∧ Periodic L T u ∧
    (∀ x, ∀ t ∈ Ioo 0 T, ut x t + u x t * ux x t - ν * uxx x t = f x t) ∧ ∀ x, u x 0 = u0 x

/-! ### One variable -/

/-- The derivative of a function with period `L` has period `L`. -/
theorem periodic_deriv {g g' : ℝ → ℝ} {L : ℝ} (hg : ∀ y, g (y + L) = g y)
    (hd : ∀ y, HasDerivAt g (g' y) y) (y : ℝ) : g' (y + L) = g' y := by
  have h1 : HasDerivAt (fun z => g (z + L)) (g' (y + L)) y := by
    have := (hd (y + L)).comp y ((hasDerivAt_id' y).add_const L)
    simpa [Function.comp_def] using this
  have h2 : (fun z => g (z + L)) = g := funext hg
  rw [h2] at h1
  exact h1.unique (hd y)

/-- The integral over a period of the derivative of a function that takes the same value at the
ends is zero. -/
theorem integral_deriv_zero {g g' : ℝ → ℝ} {L : ℝ} (hd : ∀ y, HasDerivAt g (g' y) y)
    (hc : ContinuousOn g' (uIcc 0 L)) (hp : g L = g 0) : ∫ y in (0 : ℝ)..L, g' y = 0 := by
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable), hp, sub_self]

/-- **The energy identity at one time.**  With `e_t = r - v e_x - v_x e + e e_x + ν e_xx`, which is
the equation of the error, `∫₀ᴸ 2 e e_t = ∫₀ᴸ (2 e r - v_x e² - 2ν e_x²)` when `e`, `e_x`, and `v`
take the same values at `0` and `L`. -/
theorem energy_identity {L ν : ℝ} {e ex exx v vx r : ℝ → ℝ}
    (he : ∀ y, HasDerivAt e (ex y) y) (hex : ∀ y, HasDerivAt ex (exx y) y)
    (hv : ∀ y, HasDerivAt v (vx y) y) (hvx : Continuous vx) (hexx : ContinuousOn exx (uIcc 0 L))
    (hr : ContinuousOn r (uIcc 0 L))
    (hpe : e L = e 0) (hpex : ex L = ex 0) (hpv : v L = v 0) :
    ∫ y in (0 : ℝ)..L, 2 * e y * (r y - v y * ex y - vx y * e y + e y * ex y + ν * exx y) =
      ∫ y in (0 : ℝ)..L, (2 * e y * r y - vx y * e y ^ 2 - 2 * ν * ex y ^ 2) := by
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun y => (he y).continuousAt
  have cex : Continuous ex := continuous_iff_continuousAt.mpr fun y => (hex y).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun y => (hv y).continuousAt
  -- the three exact derivatives
  have d1 : ∀ y, HasDerivAt (fun z => v z * e z ^ 2)
      (vx y * e y ^ 2 + v y * (2 * e y * ex y)) y := fun y =>
    ((hv y).fun_mul ((he y).fun_mul (he y))).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by ring)
  have d2 : ∀ y, HasDerivAt (fun z => e z ^ 3) (3 * e y ^ 2 * ex y) y := fun y =>
    (((he y).fun_mul (he y)).fun_mul (he y)).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by ring)
  have d3 : ∀ y, HasDerivAt (fun z => e z * ex z) (ex y * ex y + e y * exx y) y := fun y =>
    (he y).mul (hex y)
  have i1 := integral_deriv_zero (L := L) d1 (by fun_prop) (by simp only [hpv, hpe])
  have i2 := integral_deriv_zero (L := L) d2 (by fun_prop) (by simp only [hpe])
  have i3 := integral_deriv_zero (L := L) d3 ((cex.mul cex).continuousOn.add (ce.continuousOn.mul hexx))
    (by simp only [hpe, hpex])
  have ii : ∀ {g : ℝ → ℝ}, ContinuousOn g (uIcc 0 L) → IntervalIntegrable g volume 0 L :=
    fun h => h.intervalIntegrable
  -- the integrand as the claimed integrand plus multiples of the three derivatives
  have key : ∀ y, 2 * e y * (r y - v y * ex y - vx y * e y + e y * ex y + ν * exx y) =
      (2 * e y * r y - vx y * e y ^ 2 - 2 * ν * ex y ^ 2) -
        (vx y * e y ^ 2 + v y * (2 * e y * ex y)) + (2 / 3) * (3 * e y ^ 2 * ex y) +
        (2 * ν) * (ex y * ex y + e y * exx y) := fun y => by ring
  simp_rw [key]
  have A : IntervalIntegrable (fun y => 2 * e y * r y - vx y * e y ^ 2 - 2 * ν * ex y ^ 2)
      volume 0 L := ii (((continuous_const.mul ce).continuousOn.mul hr).sub
        ((hvx.mul (ce.pow 2)).continuousOn)|>.sub (continuous_const.mul (cex.pow 2)).continuousOn)
  have B : IntervalIntegrable (fun y => vx y * e y ^ 2 + v y * (2 * e y * ex y)) volume 0 L :=
    ii (by fun_prop)
  have C : IntervalIntegrable (fun y => (2 / 3 : ℝ) * (3 * e y ^ 2 * ex y)) volume 0 L :=
    ii (by fun_prop)
  have D : IntervalIntegrable (fun y => (2 * ν) * (ex y * ex y + e y * exx y)) volume 0 L :=
    ii (continuousOn_const.mul ((cex.mul cex).continuousOn.add (ce.continuousOn.mul hexx)))
  rw [integral_add ((A.sub B).add C) D, integral_add (A.sub B) C, integral_sub A B,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, i1, i2, i3]
  ring

/-! ### Growth on a slab -/

/-- `√(x + η²) ≤ √x + η` for `x ≥ 0` and `η ≥ 0`. -/
theorem sqrt_add_sq_le {x η : ℝ} (hx : 0 ≤ x) (hη : 0 ≤ η) :
    Real.sqrt (x + η ^ 2) ≤ Real.sqrt x + η := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

/-- **Growth on a slab.**  If `E ≥ 0` is continuous on `[a, b]` and, inside, its derivative is at
most `2γ E + 2 (R + η) √(E + η²)` for every `η > 0`, then
`√E(t) ≤ exp(γ (t - a)) (√E(a) + R (t - a))` on `[a, b]`. -/
theorem slab_growth {E E' : ℝ → ℝ} {a b γ R : ℝ} (hγ : 0 ≤ γ) (hR : 0 ≤ R)
    (hE : ContinuousOn E (Icc a b)) (hE0 : ∀ s ∈ Icc a b, 0 ≤ E s)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt E (E' s) s)
    (hb : ∀ s ∈ Ioo a b, ∀ η > 0,
      E' s ≤ 2 * γ * E s + 2 * (R + η) * Real.sqrt (E s + η ^ 2)) :
    ∀ t ∈ Icc a b, Real.sqrt (E t) ≤ Real.exp (γ * (t - a)) * (Real.sqrt (E a) + R * (t - a)) := by
  intro t ht
  have key : ∀ η > 0, Real.sqrt (E t) ≤ Real.exp (γ * (t - a)) *
      (Real.sqrt (E a) + η + (R + η) * (t - a)) := by
    intro η hη
    set F : ℝ → ℝ := fun s => Real.sqrt (E s + η ^ 2) with hF
    set G : ℝ → ℝ := fun s => Real.exp (-(γ * (s - a))) * F s - (R + η) * (s - a) with hG
    have Fpos : ∀ s ∈ Icc a b, 0 < E s + η ^ 2 := fun s hs => by
      have := hE0 s hs; positivity
    have hcont : ContinuousOn G (Icc a b) := by
      refine ContinuousOn.sub (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
      exact (hE.add continuousOn_const).sqrt
    have hderiv : ∀ s ∈ Ioo a b, HasDerivAt G
        (Real.exp (-(γ * (s - a))) * (-γ) * F s +
          Real.exp (-(γ * (s - a))) * (E' s / (2 * Real.sqrt (E s + η ^ 2))) - (R + η)) s := by
      intro s hs
      have hEs := Fpos s (Ioo_subset_Icc_self hs)
      have h1 : HasDerivAt (fun s => Real.exp (-(γ * (s - a))))
          (Real.exp (-(γ * (s - a))) * (-γ)) s := by
        have hin : HasDerivAt (fun s => -(γ * (s - a))) (-(γ * 1)) s :=
          (((hasDerivAt_id' s).sub_const a).const_mul γ).neg
        exact hin.exp.congr_deriv (by ring)
      have h2 : HasDerivAt F (E' s / (2 * Real.sqrt (E s + η ^ 2))) s :=
        ((hd s hs).add_const (η ^ 2)).sqrt hEs.ne'
      have h3 : HasDerivAt (fun s => (R + η) * (s - a)) (R + η) s := by
        simpa using ((hasDerivAt_id' s).sub_const a).const_mul (R + η)
      exact (h1.mul h2).sub h3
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
        -- E'/(2q) ≤ γ q + (R + η)
        have hfrac : E' s / (2 * q) ≤ γ * q + (R + η) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hEq hγ]
        set w := Real.exp (-(γ * (s - a)))
        have hw0 : 0 < w := Real.exp_pos _
        have hw1 : w ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ γ * (s - a) := mul_nonneg hγ (by linarith [hs.1])
          linarith
        have hRη : 0 ≤ R + η := by linarith
        have h1 : w * (-γ) * q + w * (E' s / (2 * q)) ≤ w * (R + η) := by
          have := mul_le_mul_of_nonneg_left hfrac hw0.le
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hw1 hRη]
    have hGa := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    simp only [hG, hF, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero] at hGa
    have hexp : Real.exp (γ * (t - a)) * Real.exp (-(γ * (t - a))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hF_t : Real.sqrt (E t + η ^ 2) ≤
        Real.exp (γ * (t - a)) * (Real.sqrt (E a + η ^ 2) + (R + η) * (t - a)) := by
      have hpos := Real.exp_pos (γ * (t - a))
      have := mul_le_mul_of_nonneg_left (by linarith : Real.exp (-(γ * (t - a))) *
        Real.sqrt (E t + η ^ 2) ≤ Real.sqrt (E a + η ^ 2) + (R + η) * (t - a)) hpos.le
      rw [← mul_assoc, hexp, one_mul] at this
      exact this
    have hEt := hE0 t ht
    have hEa := hE0 a ⟨le_rfl, ht.1.trans ht.2⟩
    calc Real.sqrt (E t) ≤ Real.sqrt (E t + η ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ ≤ _ := hF_t
      _ ≤ _ := by
        gcongr
        exact sqrt_add_sq_le hEa hη.le
  -- let η tend to 0
  by_contra hlt
  push Not at hlt
  set gap := Real.sqrt (E t) - Real.exp (γ * (t - a)) * (Real.sqrt (E a) + R * (t - a))
  have hgap : 0 < gap := by simp only [gap]; linarith
  set c := Real.exp (γ * (t - a)) * (1 + (t - a))
  have hc : 0 < c := mul_pos (Real.exp_pos _) (by linarith [ht.1])
  have := key (gap / (2 * c)) (by positivity)
  have e1 : Real.exp (γ * (t - a)) * (Real.sqrt (E a) + gap / (2 * c) + (R + gap / (2 * c)) * (t - a)) =
      Real.exp (γ * (t - a)) * (Real.sqrt (E a) + R * (t - a)) + c * (gap / (2 * c)) := by
    simp only [c]; ring
  rw [e1, mul_div_assoc', mul_comm c gap, mul_div_assoc, div_mul_cancel_right₀ hc.ne'] at this
  simp only [gap] at this
  linarith

/-! ### The energy as a function of time -/

/-- The continuity in `x` at a fixed time of a function continuous on a product. -/
theorem continuous_slice {w : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hw : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (univ ×ˢ S)) {s : ℝ} (hs : s ∈ S) :
    Continuous fun x => w x s :=
  continuousOn_univ.mp (hw.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ _ => ⟨mem_univ _, hs⟩)

/-- `t ↦ ∫₀ᴸ e(x, t)²` is continuous on `[0, T]` for `e` continuous on `ℝ × [0, T]`. -/
theorem continuousOn_energy {L T : ℝ} (hT : 0 ≤ T) {e : ℝ → ℝ → ℝ}
    (he : ContinuousOn (fun p : ℝ × ℝ => e p.1 p.2) (univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..L, e x t ^ 2) (Icc 0 T) := by
  set c : ℝ → ℝ := fun s => (projIcc 0 T hT s : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hg : Continuous fun p : ℝ × ℝ => e p.2 (c p.1) ^ 2 := by
    have : Continuous fun p : ℝ × ℝ => e p.2 (c p.1) :=
      he.comp_continuous (continuous_snd.prodMk (hc.comp continuous_fst))
        fun p => ⟨mem_univ _, (projIcc 0 T hT p.1).2⟩
    exact this.pow 2
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun s x => e x (c s) ^ 2) hg 0 L
  refine hcont.continuousOn.congr fun t ht => ?_
  simp only [c, projIcc_of_mem hT ht]

/-- The derivative of `t ↦ ∫₀ᴸ e(x, t)²` inside `(0, T)` is `∫₀ᴸ 2 e e_t`, for `e` and `e_t`
continuous on `ℝ × (0, T)`. -/
theorem hasDerivAt_energy {L T : ℝ} {e et : ℝ → ℝ → ℝ}
    (he : ContinuousOn (fun p : ℝ × ℝ => e p.1 p.2) (univ ×ˢ Ioo 0 T))
    (het : ContinuousOn (fun p : ℝ × ℝ => et p.1 p.2) (univ ×ˢ Ioo 0 T))
    (hd : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => e x s) (et x t) t) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, e x s ^ 2) (∫ x in (0 : ℝ)..L, 2 * e x t * et x t) t := by
  set δ := min t (T - t) / 2 with hδ
  have hδ0 : 0 < δ := by have := ht.1; have := ht.2; simp only [hδ]; positivity
  have hsub : Icc (t - δ) (t + δ) ⊆ Ioo 0 T := by
    intro s hs
    have h1 : δ < t := by simp only [hδ]; have := min_le_left t (T - t); linarith [ht.1]
    have h2 : δ < T - t := by
      simp only [hδ]; have := min_le_right t (T - t); linarith [ht.2]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hK : IsCompact (uIcc (0 : ℝ) L ×ˢ Icc (t - δ) (t + δ)) := isCompact_uIcc.prod isCompact_Icc
  have hF'c : ContinuousOn (fun p : ℝ × ℝ => 2 * e p.1 p.2 * et p.1 p.2)
      (uIcc (0 : ℝ) L ×ˢ Icc (t - δ) (t + δ)) :=
    ((continuousOn_const.mul he).mul het).mono (prod_mono (subset_univ _) hsub)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'c
  have hs : Ioo (t - δ) (t + δ) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hmem : ∀ s ∈ Ioo (t - δ) (t + δ), s ∈ Ioo 0 T := fun s h => hsub (Ioo_subset_Icc_self h)
  have res := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := L) (F := fun s x => e x s ^ 2)
    (F' := fun s x => 2 * e x s * et x s) (x₀ := t) (bound := fun _ => C) hs
    (Filter.eventually_of_mem hs fun s h =>
      ((continuous_slice he (hmem s h)).pow 2).aestronglyMeasurable)
    (((continuous_slice he ht).pow 2).intervalIntegrable 0 L)
    ((continuous_const.mul (continuous_slice he ht)).mul
      (continuous_slice het ht)).aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs' => by
      have := hC (x, s) ⟨uIoc_subset_uIcc hx, Ioo_subset_Icc_self hs'⟩
      simpa using this)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ s hs' => by
      have := (hd x s (hmem s hs')).pow 2
      exact this.congr_deriv (by ring))
  exact res.2

/-! ### Stability -/

/-- **Growth of the error on a slab of times.**  For a classical solution `u` and a candidate `v`
with the same regularity and period, if `-v_x ≤ 2γ` on `[0, L] × (a, b)` and the residual
`r = v_t + v v_x - ν v_xx - f` has `∫₀ᴸ r² ≤ R²` at every time of `(a, b)`, then
`‖v - u‖(t) ≤ exp(γ (t - a)) (‖v - u‖(a) + R (t - a))` on `[a, b]`, where `‖w‖(t)` is
`(∫₀ᴸ w(x, t)² dx)^(1/2)`. -/
theorem burgers_slab {ν L T : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℝ → ℝ} {u0 : ℝ → ℝ}
    {u v vt vx vxx : ℝ → ℝ → ℝ} (hu : IsBurgersSolution ν L T f u0 u) (hv : Smooth T v vt vx vxx)
    (hvp : Periodic L T v) {a b γ R : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hγ : 0 ≤ γ) (hR : 0 ≤ R)
    (hslope : ∀ x ∈ Icc 0 L, ∀ t ∈ Ioo a b, -vx x t ≤ 2 * γ)
    (hres : ∀ t ∈ Ioo a b,
      ∫ x in (0 : ℝ)..L, (vt x t + v x t * vx x t - ν * vxx x t - f x t) ^ 2 ≤ R ^ 2)
    (hL : 0 ≤ L) :
    ∀ t ∈ Icc a b, Real.sqrt (∫ x in (0 : ℝ)..L, (v x t - u x t) ^ 2) ≤
      Real.exp (γ * (t - a)) * (Real.sqrt (∫ x in (0 : ℝ)..L, (v x a - u x a) ^ 2) + R * (t - a)) := by
  obtain ⟨ut, ux, uxx, hus, hup, hpde, -⟩ := hu
  have hfc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ioo 0 T) :=
    ((hus.contt.add ((hus.cont.mono (prod_mono subset_rfl Ioo_subset_Icc_self)).mul
      hus.contx)).sub (continuousOn_const.mul hus.contxx)).congr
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
  refine slab_growth hγ hR hEc
    (fun s _ => intervalIntegral.integral_nonneg hL fun x _ => sq_nonneg _) hdE ?_ t ht
  intro s hs η hη
  have hs0 := hsubO hs
  have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs0
  -- the functions of `x` at the time `s`
  have cv := continuous_slice hv.cont hsI
  have cu := continuous_slice hus.cont hsI
  have cvx := continuous_slice hv.contx hs0
  have cux := continuous_slice hus.contx hs0
  have cvxx := continuous_slice hv.contxx hs0
  have cuxx := continuous_slice hus.contxx hs0
  have cvt := continuous_slice hv.contt hs0
  have cf := continuous_slice hfc hs0
  set E := ∫ x in (0 : ℝ)..L, (v x s - u x s) ^ 2 with hEdef
  set r : ℝ → ℝ := fun y => vt y s + v y s * vx y s - ν * vxx y s - f y s with hr
  -- the integrand of the derivative through the equation of `u`
  have hpt : ∀ y, 2 * (v y s - u y s) * (vt y s - ut y s) =
      2 * (v y s - u y s) * (r y - v y s * (vx y s - ux y s) - vx y s * (v y s - u y s) +
        (v y s - u y s) * (vx y s - ux y s) + ν * (vxx y s - uxx y s)) := fun y => by
    have := hpde y s hs0
    simp only [hr]
    rw [show ut y s = f y s - u y s * ux y s + ν * uxx y s by linarith]
    ring
  simp_rw [hpt]
  have hper : ∀ (w : ℝ → ℝ → ℝ), Periodic L T w → w L s = w 0 s := fun w hw => by
    simpa using hw 0 s hsI
  have hperx : ∀ (w wx : ℝ → ℝ → ℝ), Periodic L T w →
      (∀ y, HasDerivAt (fun z => w z s) (wx y s) y) → wx L s = wx 0 s := fun w wx hw hd => by
    simpa using periodic_deriv (g := fun z => w z s) (fun y => hw y s hsI) hd 0
  rw [energy_identity (L := L) (ν := ν) (e := fun y => v y s - u y s)
    (ex := fun y => vx y s - ux y s) (exx := fun y => vxx y s - uxx y s) (v := fun y => v y s)
    (vx := fun y => vx y s) (r := r)
    (fun y => (hv.dx y s hs0).sub (hus.dx y s hs0)) (fun y => (hv.dxx y s hs0).sub (hus.dxx y s hs0))
    (fun y => hv.dx y s hs0) cvx (cvxx.sub cuxx).continuousOn (by simp only [hr]; fun_prop)
    (by simp only [hper v hvp, hper u hup])
    (by simp only [hperx v vx hvp (fun y => hv.dx y s hs0), hperx u ux hup (fun y => hus.dx y s hs0)])
    (hper v hvp)]
  -- the bound of the integrand
  have cr : Continuous r := by simp only [hr]; fun_prop
  have ce : Continuous fun y => v y s - u y s := cv.sub cu
  have cex : Continuous fun y => vx y s - ux y s := cvx.sub cux
  have ii : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume 0 L :=
    fun h => h.intervalIntegrable 0 L
  set F := Real.sqrt (E + η ^ 2) with hF
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hL fun x _ => sq_nonneg _
  have hFpos : 0 < F := Real.sqrt_pos.mpr (by positivity)
  have hFF : E ≤ F ^ 2 := by rw [hF, Real.sq_sqrt (by positivity)]; nlinarith
  set R' := R + η with hR'
  have hR'pos : 0 < R' := by linarith
  have step1 : ∫ y in (0 : ℝ)..L, (2 * (v y s - u y s) * r y - vx y s * (v y s - u y s) ^ 2 -
      2 * ν * (vx y s - ux y s) ^ 2) ≤
      ∫ y in (0 : ℝ)..L, ((R' / F) * (v y s - u y s) ^ 2 + (F / R') * r y ^ 2 +
        2 * γ * (v y s - u y s) ^ 2) := by
    refine intervalIntegral.integral_mono_on hL (ii (by fun_prop)) (ii (by fun_prop)) fun y hy => ?_
    have h1 := hslope y hy s hs
    have h2 : 2 * (v y s - u y s) * r y ≤ (R' / F) * (v y s - u y s) ^ 2 + (F / R') * r y ^ 2 := by
      have hsq : 0 ≤ (R' * (v y s - u y s) - F * r y) ^ 2 / (R' * F) := by positivity
      have : (R' / F) * (v y s - u y s) ^ 2 + (F / R') * r y ^ 2 - 2 * (v y s - u y s) * r y =
          (R' * (v y s - u y s) - F * r y) ^ 2 / (R' * F) := by
        field_simp
        ring
      linarith
    have h3 : -(vx y s * (v y s - u y s) ^ 2) ≤ 2 * γ * (v y s - u y s) ^ 2 := by
      nlinarith [sq_nonneg (v y s - u y s)]
    have h4 : 0 ≤ 2 * ν * (vx y s - ux y s) ^ 2 := by positivity
    linarith
  have step2 : ∫ y in (0 : ℝ)..L, ((R' / F) * (v y s - u y s) ^ 2 + (F / R') * r y ^ 2 +
      2 * γ * (v y s - u y s) ^ 2) = (R' / F) * E + (F / R') * (∫ y in (0 : ℝ)..L, r y ^ 2) +
        2 * γ * E := by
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

/-- **Stability of the viscous Burgers equation in the energy norm.**  Divide `[0, T]` into `N`
slabs `[T j / N, T (j + 1) / N]`.  For a classical solution `u` and a candidate `v` with the same
regularity and period, if for each `j < N`, at the interior times of slab `j`, the slope satisfies
`-v_x ≤ 2 γ_j` with `γ_j ≥ 0` and the residual `r = v_t + v v_x - ν v_xx - f` satisfies
`∫₀ᴸ r² ≤ R_j²` with `R_j ≥ 0`, and
`‖v(·, 0) - u0‖ ≤ Q_0` and `exp(γ_j T / N) (Q_j + R_j T / N) ≤ Q_{j+1}`, then
`‖v(·, t) - u(·, t)‖ ≤ Q_N` at every time `t` of `[0, T]`. -/
theorem burgers_stability {ν L T : ℝ} (hν : 0 ≤ ν) (hL : 0 ≤ L) (hT : 0 < T) {f : ℝ → ℝ → ℝ}
    {u0 : ℝ → ℝ} {u v vt vx vxx : ℝ → ℝ → ℝ} (hu : IsBurgersSolution ν L T f u0 u)
    (hv : Smooth T v vt vx vxx) (hvp : Periodic L T v)
    {N : ℕ} (hN : 0 < N) {γ R Q : ℕ → ℝ} (hγ : ∀ j < N, 0 ≤ γ j) (hR : ∀ j < N, 0 ≤ R j)
    (hslope : ∀ j < N, ∀ x ∈ Icc 0 L, ∀ t ∈ Ioo (T * j / N) (T * (j + 1) / N),
      -vx x t ≤ 2 * γ j)
    (hres : ∀ j < N, ∀ t ∈ Ioo (T * j / N) (T * (j + 1) / N),
      ∫ x in (0 : ℝ)..L, (vt x t + v x t * vx x t - ν * vxx x t - f x t) ^ 2 ≤ R j ^ 2)
    (hQ0 : Real.sqrt (∫ x in (0 : ℝ)..L, (v x 0 - u0 x) ^ 2) ≤ Q 0)
    (hQ : ∀ j < N, Real.exp (γ j * (T / N)) * (Q j + R j * (T / N)) ≤ Q (j + 1)) :
    ∀ t ∈ Icc 0 T, Real.sqrt (∫ x in (0 : ℝ)..L, (v x t - u x t) ^ 2) ≤ Q N := by
  have hu' := hu
  obtain ⟨-, -, -, -, -, -, hu0⟩ := hu'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set g : ℕ → ℝ := fun j => T * j / N with hg
  have hstep : g 1 - g 0 = T / N := by simp only [hg]; push_cast; ring
  have hg_succ : ∀ j : ℕ, g (j + 1) - g j = T / N := fun j => by
    simp only [hg]; push_cast; ring
  have hg0 : ∀ j : ℕ, 0 ≤ g j := fun j => by simp only [hg]; positivity
  have hgT : ∀ j ≤ N, g j ≤ T := fun j hj => by
    simp only [hg]
    rw [div_le_iff₀ hNr]
    have : (j : ℝ) ≤ N := by exact_mod_cast hj
    nlinarith
  have hgmono : ∀ j : ℕ, g j ≤ g (j + 1) := fun j => by
    have := hg_succ j; have : 0 ≤ T / N := by positivity
    linarith
  have hΔ : 0 ≤ T / N := by positivity
  -- the energy at the start of each slab and inside it
  have hslab : ∀ j < N, ∀ t ∈ Icc (g j) (g (j + 1)),
      Real.sqrt (∫ x in (0 : ℝ)..L, (v x t - u x t) ^ 2) ≤
        Real.exp (γ j * (T / N)) *
          (Real.sqrt (∫ x in (0 : ℝ)..L, (v x (g j) - u x (g j)) ^ 2) + R j * (T / N)) := by
    intro j hj t ht
    have hgs : g (j + 1) = T * ((j : ℝ) + 1) / N := by simp only [hg]; push_cast; ring
    have hb := burgers_slab hν hu hv hvp (hg0 j) (hgT (j + 1) hj) (hγ j hj) (hR j hj)
      (fun x hx t ht' => hslope j hj x hx t ⟨ht'.1, by rw [← hgs]; exact ht'.2⟩)
      (fun t ht' => hres j hj t ⟨ht'.1, by rw [← hgs]; exact ht'.2⟩) hL t ht
    refine hb.trans ?_
    have hta : t - g j ≤ T / N := by have := hg_succ j; linarith [ht.2]
    have hta0 : 0 ≤ t - g j := by linarith [ht.1]
    refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hta (hγ j hj))) ?_
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hR j hj) hta0)) (Real.exp_pos _).le
    linarith [mul_le_mul_of_nonneg_left hta (hR j hj)]
  have hstart : ∀ j ≤ N, Real.sqrt (∫ x in (0 : ℝ)..L, (v x (g j) - u x (g j)) ^ 2) ≤ Q j := by
    intro j
    induction j with
    | zero =>
      intro _
      have : g 0 = 0 := by simp [hg]
      rw [this]
      simpa only [hu0] using hQ0
    | succ j ih =>
      intro hj
      have h1 := hslab j (by omega) (g (j + 1)) ⟨hgmono j, le_rfl⟩
      refine h1.trans (le_trans ?_ (hQ j (by omega)))
      exact mul_le_mul_of_nonneg_left (by linarith [ih (by omega)]) (Real.exp_pos _).le
  have hQmono : ∀ j < N, Q j ≤ Q (j + 1) := fun j hj => by
    have hq0 : 0 ≤ Q j := (Real.sqrt_nonneg _).trans (hstart j hj.le)
    refine le_trans ?_ (hQ j hj)
    have he1 : 1 ≤ Real.exp (γ j * (T / N)) := Real.one_le_exp (mul_nonneg (hγ j hj) hΔ)
    have := mul_nonneg (hR j hj) hΔ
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
        · exact absurd (by simpa [hg] using ht.1) h
        · obtain ⟨j, hj, h1, h2⟩ := ih hpos (by omega) (le_of_lt (not_le.mp h))
          exact ⟨j, by omega, h1, h2⟩
  have hgN : g N = T := by simp only [hg]; field_simp
  obtain ⟨j, hj, h1, h2⟩ := hbracket N hN le_rfl (by rw [hgN]; exact ht.2)
  refine (hslab j hj t ⟨h1, h2⟩).trans ?_
  refine le_trans ?_ ((hQ j hj).trans (hQN (j + 1) hj))
  exact mul_le_mul_of_nonneg_left (by linarith [hstart j hj.le]) (Real.exp_pos _).le

end Library.Numerics.Burgers
