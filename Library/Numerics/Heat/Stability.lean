module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

/-!
The stability of the heat equation `u_t - κ u_xx = f` on the rectangle `[0, L] × [0, T]` with
data on the parabolic boundary, in the maximum over the closed rectangle.  `Regular` states the
classical regularity: continuity on the closed rectangle and, at every point of the open
rectangle, a derivative in `t`, a derivative in `x`, and a derivative in `x` of that derivative.
`nonneg_of_heat` is the weak maximum principle: a regular function with `w_t - κ w_xx ≥ 0` in the
open rectangle that is nonnegative on the parabolic boundary is nonnegative on the closed
rectangle.  `heat_stability` applies it to `D + ε ψ ± (v - u)` with the barriers `ψ = t` and
`ψ = x (L - x) / (2κ)`.
-/

namespace Library.Numerics.Heat

open Set Filter Topology

/-- Classical regularity of `w` on `[0, L] × [0, T]`, with `wt`, `wx`, and `wxx` its derivatives
in the open rectangle: `w` is continuous on the closed rectangle, and at every point of the open
rectangle `wt` is the derivative of `w` in `t`, `wx` its derivative in `x`, and `wxx` the
derivative of `wx` in `x`.  The class contains `C^{2,1}((0, L) × (0, T]) ∩ C([0, L] × [0, T])`,
and it asks no continuity of the derivatives. -/
structure Regular (L T : ℝ) (w wt wx wxx : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Icc 0 L ×ˢ Icc 0 T)
  dt : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => w x s) (wt x t) t
  dx : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, HasDerivAt (fun y => w y t) (wx x t) x
  dxx : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, HasDerivAt (fun y => wx y t) (wxx x t) x

/-- `u` is a classical solution of `u_t - κ u_xx = f` in `(0, L) × (0, T)` with `u = g` on the
parabolic boundary: the bottom `t = 0, 0 ≤ x ≤ L` and the sides `x = 0` and `x = L`,
`0 ≤ t ≤ T`. -/
def IsHeatSolution (κ L T : ℝ) (f g u : ℝ → ℝ → ℝ) : Prop :=
  ∃ ut ux uxx : ℝ → ℝ → ℝ, Regular L T u ut ux uxx ∧
    (∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, ut x t - κ * uxx x t = f x t) ∧
    (∀ x ∈ Icc 0 L, u x 0 = g x 0) ∧
    (∀ t ∈ Icc 0 T, u 0 t = g 0 t ∧ u L t = g L t)

/-! ### Regularity of combinations -/

namespace Regular

variable {L T : ℝ}

theorem add {a at' ax axx b bt bx bxx : ℝ → ℝ → ℝ} (ha : Regular L T a at' ax axx)
    (hb : Regular L T b bt bx bxx) :
    Regular L T (fun x t => a x t + b x t) (fun x t => at' x t + bt x t)
      (fun x t => ax x t + bx x t) (fun x t => axx x t + bxx x t) where
  cont := ha.cont.add hb.cont
  dt x hx t ht := (ha.dt x hx t ht).add (hb.dt x hx t ht)
  dx x hx t ht := (ha.dx x hx t ht).add (hb.dx x hx t ht)
  dxx x hx t ht := (ha.dxx x hx t ht).add (hb.dxx x hx t ht)

theorem sub {a at' ax axx b bt bx bxx : ℝ → ℝ → ℝ} (ha : Regular L T a at' ax axx)
    (hb : Regular L T b bt bx bxx) :
    Regular L T (fun x t => a x t - b x t) (fun x t => at' x t - bt x t)
      (fun x t => ax x t - bx x t) (fun x t => axx x t - bxx x t) where
  cont := ha.cont.sub hb.cont
  dt x hx t ht := (ha.dt x hx t ht).sub (hb.dt x hx t ht)
  dx x hx t ht := (ha.dx x hx t ht).sub (hb.dx x hx t ht)
  dxx x hx t ht := (ha.dxx x hx t ht).sub (hb.dxx x hx t ht)

theorem const_mul (c : ℝ) {a at' ax axx : ℝ → ℝ → ℝ} (ha : Regular L T a at' ax axx) :
    Regular L T (fun x t => c * a x t) (fun x t => c * at' x t) (fun x t => c * ax x t)
      (fun x t => c * axx x t) where
  cont := continuousOn_const.mul ha.cont
  dt x hx t ht := (ha.dt x hx t ht).const_mul c
  dx x hx t ht := (ha.dx x hx t ht).const_mul c
  dxx x hx t ht := (ha.dxx x hx t ht).const_mul c

theorem const (c : ℝ) : Regular L T (fun _ _ => c) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  cont := continuousOn_const
  dt _ _ t _ := hasDerivAt_const t c
  dx x _ _ _ := hasDerivAt_const x c
  dxx x _ _ _ := hasDerivAt_const x (0 : ℝ)

/-- The barrier `ψ = t`. -/
theorem time : Regular L T (fun _ t => t) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) where
  cont := continuous_snd.continuousOn
  dt _ _ t _ := hasDerivAt_id t
  dx x _ t _ := hasDerivAt_const x t
  dxx x _ _ _ := hasDerivAt_const x (0 : ℝ)

/-- The barrier `ψ = x (L - x) / (2κ)`. -/
theorem parabola (κ : ℝ) :
    Regular L T (fun x _ => x * (L - x) / (2 * κ)) (fun _ _ => 0)
      (fun x _ => (L - 2 * x) / (2 * κ)) (fun _ _ => -2 / (2 * κ)) where
  cont := by fun_prop
  dt x _ t _ := hasDerivAt_const t _
  dx x _ _ _ := by
    have h := ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub L)).div_const (2 * κ)
    exact h.congr_deriv (by ring)
  dxx x _ _ _ := by
    have h := (((hasDerivAt_id' x).const_mul 2).const_sub L).div_const (2 * κ)
    exact h.congr_deriv (by ring)

end Regular

/-! ### Extrema and derivatives -/

/-- At a minimum of `f` over an open interval, the derivative of the derivative is nonnegative. -/
theorem deriv2_nonneg_of_min {f f' : ℝ → ℝ} {a b x₀ c : ℝ} (hx : x₀ ∈ Ioo a b)
    (hmin : ∀ y ∈ Ioo a b, f x₀ ≤ f y) (hd : ∀ y ∈ Ioo a b, HasDerivAt f (f' y) y)
    (hd2 : HasDerivAt f' c x₀) : 0 ≤ c := by
  by_contra hc
  push Not at hc
  have hloc : IsLocalMin f x₀ :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy => hmin y hy
  have h0 : f' x₀ = 0 := hloc.hasDerivAt_eq_zero (hd x₀ hx)
  have hs : Tendsto (slope f' x₀) (𝓝[>] x₀) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left (nhdsGT_le_nhdsNE x₀)
  have hev : ∀ᶠ y in 𝓝[>] x₀, slope f' x₀ y < 0 ∧ y < b :=
    (hs.eventually (Iio_mem_nhds hc)).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hneg : ∀ y ∈ Ioo x₀ u, f' y < 0 := by
    intro y hy
    obtain ⟨hsl, -⟩ := hsub hy
    rw [slope_def_field, h0, sub_zero] at hsl
    have hpos : 0 < y - x₀ := sub_pos.mpr hy.1
    by_contra hge
    push Not at hge
    exact absurd hsl (not_lt.mpr (div_nonneg hge hpos.le))
  set y₁ := (x₀ + u) / 2 with hy₁
  have hu' : x₀ < u := hu
  have hxy : x₀ < y₁ := by rw [hy₁]; linarith
  have hyu : y₁ < u := by rw [hy₁]; linarith
  have hyb : y₁ < b := (hsub ⟨hxy, hyu⟩).2
  have hcont : ContinuousOn f (Icc x₀ y₁) := fun y hy =>
    (hd y ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hyb⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' hxy hcont fun y hy =>
    hd y ⟨lt_trans hx.1 hy.1, lt_trans hy.2 hyb⟩
  have hfξ : f' ξ < 0 := hneg ξ ⟨hξ.1, lt_trans hξ.2 hyu⟩
  rw [hξe] at hfξ
  have hlt : f y₁ - f x₀ < 0 := by
    by_contra hge
    push Not at hge
    exact absurd hfξ (not_lt.mpr (div_nonneg hge (sub_pos.mpr hxy).le))
  have := hmin y₁ ⟨lt_trans hx.1 hxy, hyb⟩
  linarith

/-- At a minimum of `g` over the times before `t₀`, the derivative at `t₀` is not positive. -/
theorem deriv_nonpos_of_min_left {g : ℝ → ℝ} {a t₀ d : ℝ} (ha : a < t₀)
    (hmin : ∀ s ∈ Ioo a t₀, g t₀ ≤ g s) (hd : HasDerivAt g d t₀) : d ≤ 0 := by
  have hs : Tendsto (slope g t₀) (𝓝[<] t₀) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE t₀)
  refine le_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs'
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin s hs'))
    (sub_nonpos.mpr hs'.2.le)

/-! ### The weak maximum principle -/

/-- The continuity of `w` in `t` on `[0, T]` at a point `x` of `[0, L]`. -/
theorem Regular.cont_t {L T : ℝ} {w wt wx wxx : ℝ → ℝ → ℝ} (hr : Regular L T w wt wx wxx)
    {x : ℝ} (hx : x ∈ Icc 0 L) : ContinuousOn (fun s => w x s) (Icc 0 T) :=
  hr.cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs => ⟨hx, hs⟩

/-- `w + η t ≥ 0` on `[0, L] × [0, T']` for `η > 0` and `T' < T`. -/
theorem nonneg_shift {κ L T : ℝ} (hκ : 0 ≤ κ) {w wt wx wxx : ℝ → ℝ → ℝ}
    (hr : Regular L T w wt wx wxx)
    (hpde : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, 0 ≤ wt x t - κ * wxx x t)
    (h0 : ∀ x ∈ Icc 0 L, 0 ≤ w x 0) (hside : ∀ t ∈ Icc 0 T, 0 ≤ w 0 t ∧ 0 ≤ w L t)
    {η T' : ℝ} (hη : 0 < η) (hT' : T' < T) :
    ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T', 0 ≤ w x t + η * t := by
  intro x hx t ht
  have hK : IsCompact (Icc 0 L ×ˢ Icc 0 T') := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc 0 L ×ˢ Icc (0 : ℝ) T').Nonempty := ⟨(x, t), hx, ht⟩
  have hsubT : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'.le
  have hc : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2 + η * p.2) (Icc 0 L ×ˢ Icc 0 T') :=
    (hr.cont.mono (prod_mono le_rfl hsubT)).add (continuousOn_const.mul continuous_snd.continuousOn)
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hmin⟩ := hK.exists_isMinOn hne hc
  have hle : w x₀ t₀ + η * t₀ ≤ w x t + η * t := hmin (show (x, t) ∈ _ from ⟨hx, ht⟩)
  by_contra hneg
  push Not at hneg
  have hm : w x₀ t₀ + η * t₀ < 0 := lt_of_le_of_lt hle hneg
  have ht₀T : t₀ ∈ Icc 0 T := hsubT ht₀
  have ht0 : 0 < t₀ := by
    rcases ht₀.1.lt_or_eq with h | h
    · exact h
    · subst h
      have := h0 x₀ hx₀
      linarith
  have hx0 : 0 < x₀ := by
    rcases hx₀.1.lt_or_eq with h | h
    · exact h
    · subst h
      have := (hside t₀ ht₀T).1
      nlinarith
  have hxL : x₀ < L := by
    rcases hx₀.2.lt_or_eq with h | h
    · exact h
    · subst h
      have := (hside t₀ ht₀T).2
      nlinarith
  have hxo : x₀ ∈ Ioo 0 L := ⟨hx0, hxL⟩
  have hto : t₀ ∈ Ioo 0 T := ⟨ht0, lt_of_le_of_lt ht₀.2 hT'⟩
  have hxx : 0 ≤ wxx x₀ t₀ := by
    refine deriv2_nonneg_of_min (f := fun y => w y t₀) (f' := fun y => wx y t₀) hxo ?_
      (fun y hy => hr.dx y hy t₀ hto) (hr.dxx x₀ hxo t₀ hto)
    intro y hy
    have h := hmin (show (y, t₀) ∈ _ from ⟨Ioo_subset_Icc_self hy, ht₀⟩)
    simp only [mem_ofPred_eq] at h
    linarith
  have htt : wt x₀ t₀ + η ≤ 0 := by
    refine deriv_nonpos_of_min_left (g := fun s => w x₀ s + η * s) ht0 ?_ ?_
    · intro s hs
      exact hmin (show (x₀, s) ∈ _ from ⟨hx₀, hs.1.le, hs.2.le.trans ht₀.2⟩)
    · exact ((hr.dt x₀ hxo t₀ hto).fun_add ((hasDerivAt_id' t₀).const_mul η)).congr_deriv
        (by ring)
  have hp := hpde x₀ hxo t₀ hto
  nlinarith [mul_nonneg hκ hxx]

/-- **The weak maximum principle.**  A regular function with `w_t - κ w_xx ≥ 0` in the open
rectangle, for `κ ≥ 0`, that is nonnegative on the parabolic boundary is nonnegative on the closed
rectangle. -/
theorem nonneg_of_heat {κ L T : ℝ} (hκ : 0 ≤ κ) {w wt wx wxx : ℝ → ℝ → ℝ}
    (hr : Regular L T w wt wx wxx)
    (hpde : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, 0 ≤ wt x t - κ * wxx x t)
    (h0 : ∀ x ∈ Icc 0 L, 0 ≤ w x 0) (hside : ∀ t ∈ Icc 0 T, 0 ≤ w 0 t ∧ 0 ≤ w L t) :
    ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, 0 ≤ w x t := by
  have below : ∀ x ∈ Icc 0 L, ∀ t ∈ Ico 0 T, 0 ≤ w x t := by
    intro x hx t ht
    rcases ht.1.lt_or_eq with htp | hteq
    · by_contra hneg
      push Not at hneg
      have hη : 0 < -w x t / (2 * t) := div_pos (by linarith) (by linarith)
      have := nonneg_shift hκ hr hpde h0 hside hη ht.2 x hx t ⟨ht.1, le_rfl⟩
      have e : -w x t / (2 * t) * t = -w x t / 2 := by field_simp
      rw [e] at this
      linarith
    · subst hteq
      exact h0 x hx
  intro x hx t ht
  rcases ht.2.lt_or_eq with htT | htT
  · exact below x hx t ⟨ht.1, htT⟩
  · subst htT
    rcases ht.1.lt_or_eq with hT | hT
    · have hc : ContinuousWithinAt (fun s => w x s) (Ico 0 t) t :=
        ((hr.cont_t hx) t ht).mono Ico_subset_Icc_self
      have hlim : Tendsto (fun s => w x s) (𝓝[<] t) (𝓝 (w x t)) := by
        refine hc.tendsto.mono_left ?_
        rw [← nhdsWithin_Ico_eq_nhdsLT hT]
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hT] with s hs
      exact below x hx s ⟨hs.1.le, hs.2⟩
    · rw [← hT]
      exact h0 x hx

/-! ### Stability -/

/-- A barrier `ψ ≥ 0` with `ψ_t - κ ψ_xx = 1` bounds a function `e` whose residual
`e_t - κ e_xx` is at most `ε` in magnitude and that is at most `D` in magnitude on the parabolic
boundary: `|e| ≤ D + ε ψ` on the closed rectangle. -/
theorem bound_of_barrier {κ L T ε D : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    {e et ex exx ψ ψt ψx ψxx : ℝ → ℝ → ℝ} (he : Regular L T e et ex exx)
    (hψ : Regular L T ψ ψt ψx ψxx) (hψ1 : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, ψt x t - κ * ψxx x t = 1)
    (hψ0 : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, 0 ≤ ψ x t)
    (hr : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, |et x t - κ * exx x t| ≤ ε)
    (h0 : ∀ x ∈ Icc 0 L, |e x 0| ≤ D) (hside : ∀ t ∈ Icc 0 T, |e 0 t| ≤ D ∧ |e L t| ≤ D) :
    ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, |e x t| ≤ D + ε * ψ x t := by
  intro x hx t ht
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hL0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hx.1.trans hx.2⟩
  have hLL : L ∈ Icc 0 L := ⟨hx.1.trans hx.2, le_rfl⟩
  have hb := (Regular.const (L := L) (T := T) D).add (hψ.const_mul ε)
  have key : ∀ y ∈ Ioo 0 L, ∀ s ∈ Ioo 0 T,
      ε * ψt y s - κ * (ε * ψxx y s) = ε := fun y hy s hs => by
    linear_combination ε * hψ1 y hy s hs
  have hm := nonneg_of_heat hκ (hb.sub he)
    (fun y hy s hs => by
      have h2 := (abs_le.mp (hr y hy s hs)).2
      have := key y hy s hs
      nlinarith)
    (fun y hy => by
      have := (abs_le.mp (h0 y hy)).2
      have := mul_nonneg hε (hψ0 y hy 0 hT)
      linarith)
    (fun s hs => by
      have h1 := (abs_le.mp (hside s hs).1).2
      have h2 := (abs_le.mp (hside s hs).2).2
      have h3 := mul_nonneg hε (hψ0 0 hL0 s hs)
      have h4 := mul_nonneg hε (hψ0 L hLL s hs)
      constructor <;> linarith)
    x hx t ht
  have hp := nonneg_of_heat hκ (hb.add he)
    (fun y hy s hs => by
      have h2 := (abs_le.mp (hr y hy s hs)).1
      have := key y hy s hs
      nlinarith)
    (fun y hy => by
      have := (abs_le.mp (h0 y hy)).1
      have := mul_nonneg hε (hψ0 y hy 0 hT)
      linarith)
    (fun s hs => by
      have h1 := (abs_le.mp (hside s hs).1).1
      have h2 := (abs_le.mp (hside s hs).2).1
      have h3 := mul_nonneg hε (hψ0 0 hL0 s hs)
      have h4 := mul_nonneg hε (hψ0 L hLL s hs)
      constructor <;> linarith)
    x hx t ht
  beta_reduce at hm hp
  rw [abs_le]
  constructor <;> linarith

/-- **Stability of the heat equation in the maximum norm.**  Let `u` be a classical solution of
`u_t - κ u_xx = f` in `(0, L) × (0, T)` with `u = g` on the parabolic boundary, and let `v` be
regular with derivatives `vt`, `vx`, `vxx`.  If the residual `v_t - κ v_xx - f` is at most `ε` in
magnitude in the open rectangle, `|v - g| ≤ δ0` on the bottom, and `|v - g| ≤ δb` on the sides,
then `|v - u| ≤ max δ0 δb + ε min(t, x (L - x) / (2κ))` at every point of the closed rectangle. -/
theorem heat_stability {κ L T ε δ0 δb : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hT : 0 < T)
    {f g u v vt vx vxx : ℝ → ℝ → ℝ} (hu : IsHeatSolution κ L T f g u)
    (hv : Regular L T v vt vx vxx)
    (hres : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, |vt x t - κ * vxx x t - f x t| ≤ ε)
    (hinit : ∀ x ∈ Icc 0 L, |v x 0 - g x 0| ≤ δ0)
    (hside : ∀ t ∈ Icc 0 T, |v 0 t - g 0 t| ≤ δb ∧ |v L t - g L t| ≤ δb) :
    ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T,
      |v x t - u x t| ≤ max δ0 δb + ε * min t (x * (L - x) / (2 * κ)) := by
  obtain ⟨ut, ux, uxx, hr, hpde, hb0, hbs⟩ := hu
  have he := hv.sub hr
  have hε : 0 ≤ ε :=
    (abs_nonneg _).trans (hres (L / 2) ⟨by linarith, by linarith⟩ (T / 2) ⟨by linarith, by linarith⟩)
  have hre : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T,
      |(vt x t - ut x t) - κ * (vxx x t - uxx x t)| ≤ ε := fun x hx t ht => by
    have e : (vt x t - ut x t) - κ * (vxx x t - uxx x t) = vt x t - κ * vxx x t - f x t := by
      rw [← hpde x hx t ht]; ring
    rw [e]
    exact hres x hx t ht
  have h0e : ∀ x ∈ Icc 0 L, |v x 0 - u x 0| ≤ max δ0 δb := fun x hx => by
    rw [hb0 x hx]; exact (hinit x hx).trans (le_max_left _ _)
  have hse : ∀ t ∈ Icc 0 T, |v 0 t - u 0 t| ≤ max δ0 δb ∧ |v L t - u L t| ≤ max δ0 δb :=
    fun t ht => by
      rw [(hbs t ht).1, (hbs t ht).2]
      exact ⟨(hside t ht).1.trans (le_max_right _ _), (hside t ht).2.trans (le_max_right _ _)⟩
  intro x hx t ht
  have b1 := bound_of_barrier hκ.le hε he Regular.time (fun _ _ _ _ => by ring)
    (fun _ _ s hs => hs.1) hre h0e hse x hx t ht
  have b2 := bound_of_barrier hκ.le hε he (Regular.parabola κ)
    (fun _ _ _ _ => by field_simp; ring)
    (fun y hy _ _ => div_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)) (by positivity))
    hre h0e hse x hx t ht
  beta_reduce at b1 b2
  rw [mul_min_of_nonneg _ _ hε, ← min_add_add_left]
  exact le_min b1 b2

/-- The uniform form of `heat_stability`: `|v - u| ≤ max δ0 δb + ε min(T, L² / (8κ))` on the
closed rectangle. -/
theorem heat_stability_uniform {κ L T ε δ0 δb : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hT : 0 < T)
    {f g u v vt vx vxx : ℝ → ℝ → ℝ} (hu : IsHeatSolution κ L T f g u)
    (hv : Regular L T v vt vx vxx)
    (hres : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T, |vt x t - κ * vxx x t - f x t| ≤ ε)
    (hinit : ∀ x ∈ Icc 0 L, |v x 0 - g x 0| ≤ δ0)
    (hside : ∀ t ∈ Icc 0 T, |v 0 t - g 0 t| ≤ δb ∧ |v L t - g L t| ≤ δb) :
    ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T,
      |v x t - u x t| ≤ max δ0 δb + ε * min T (L ^ 2 / (8 * κ)) := by
  intro x hx t ht
  have hε : 0 ≤ ε :=
    (abs_nonneg _).trans (hres (L / 2) ⟨by linarith, by linarith⟩ (T / 2) ⟨by linarith, by linarith⟩)
  refine (heat_stability hκ hL hT hu hv hres hinit hside x hx t ht).trans ?_
  have hq : x * (L - x) / (2 * κ) ≤ L ^ 2 / (8 * κ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (L - 2 * x)]
  linarith [mul_le_mul_of_nonneg_left (min_le_min ht.2 hq) hε]

/-- Two classical solutions with the same data agree on the closed rectangle. -/
theorem heat_unique {κ L T : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hT : 0 < T)
    {f g u w : ℝ → ℝ → ℝ} (hu : IsHeatSolution κ L T f g u) (hw : IsHeatSolution κ L T f g w) :
    ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, w x t = u x t := by
  obtain ⟨wt, wx, wxx, hr, hpde, hb0, hbs⟩ := hw
  intro x hx t ht
  have h := heat_stability (ε := 0) (δ0 := 0) (δb := 0) hκ hL hT hu hr
    (fun y hy s hs => by simp [hpde y hy s hs])
    (fun y hy => by simp [hb0 y hy])
    (fun s hs => by simp [(hbs s hs).1, (hbs s hs).2])
    x hx t ht
  rw [max_self, zero_mul, add_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end Library.Numerics.Heat
