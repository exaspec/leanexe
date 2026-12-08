module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
The error of a polynomial candidate on one segment, over the reals.  A solution `w` of
`w' = F(w)` on `[0, h]` and a polynomial `p` whose residual `p' - F(p)` is at most `R` stay within
`gronwallBound δ K R s` of each other at each `s ∈ [0, h]`, where `δ` bounds the initial error and
`K` bounds `|F'|` on a tube that holds every point within `rad` of `p([0, h])`, provided that the
bound at `h` lies below `rad`.  Mathlib's `dist_le_of_approx_trajectories_ODE_of_mem` gives the
bound while both functions stay in the tube, and `segment_bound` proves that the solution stays in
it: the first time at which `|w - p|` reaches `rad` would be a time at which the bound, below
`rad`, holds.
-/

namespace Library.Numerics.Trajectory

open Set

/-- A polynomial is `K`-Lipschitz on `[a, b]` when `|F'| ≤ K` there. -/
theorem lipschitz_of_deriv {F : Polynomial ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ Icc a b, |F.derivative.eval y| ≤ K) :
    LipschitzOnWith (⟨K, hK⟩ : NNReal) (fun y => F.eval y) (Icc a b) :=
  Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
    (fun y _ => (F.hasDerivAt y).hasDerivWithinAt) fun y hy => by
      refine NNReal.coe_le_coe.mp ?_
      simp only [coe_nnNorm, Real.norm_eq_abs]
      exact h y hy

/-- **Error on a segment** for a field `G` that is `K`-Lipschitz on `[ylo, yhi]`.  Let `w` solve
`w' = G(w)` on `[0, h]`, let every point within `rad` of `p(s)` lie in `[ylo, yhi]` for
`s ∈ [0, h]`, let `R` bound the residual `|p' - G(p)|` on `[0, h]`, and let `δ` bound
`|w 0 - p 0|`.  When `gronwallBound δ K R h ≤ E < rad`, `|w s - p s| ≤ E` at every
`s ∈ [0, h]`. -/
theorem segment_bound_fun {G : ℝ → ℝ} {p : Polynomial ℝ} {w : ℝ → ℝ} {h ylo yhi rad K R δ E : ℝ}
    (hK : 0 < K)
    (hw : ∀ s ∈ Icc 0 h, HasDerivWithinAt w (G (w s)) (Icc 0 h) s)
    (htube : ∀ s ∈ Icc 0 h, ∀ e, |e| ≤ rad → p.eval s + e ∈ Icc ylo yhi)
    (hlipF : LipschitzOnWith (⟨K, hK.le⟩ : NNReal) G (Icc ylo yhi))
    (hres : ∀ s ∈ Icc 0 h, |p.derivative.eval s - G (p.eval s)| ≤ R)
    (h0 : |w 0 - p.eval 0| ≤ δ) (hE : gronwallBound δ K R h ≤ E) (hrad : E < rad) :
    ∀ s ∈ Icc 0 h, |w s - p.eval s| ≤ E := by
  intro s hs
  have hh : 0 ≤ h := hs.1.trans hs.2
  have hR : 0 ≤ R := (abs_nonneg _).trans (hres 0 ⟨le_rfl, hh⟩)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  have mono : ∀ t ∈ Icc 0 h, gronwallBound δ K R t ≤ E := fun t ht =>
    (gronwallBound_mono hδ hR hK.le ht.2).trans hE
  have hrad0 : 0 ≤ rad := by
    have := mono 0 ⟨le_rfl, hh⟩
    rw [gronwallBound_x0] at this
    linarith
  have hwc : ContinuousOn w (Icc 0 h) := fun t ht => (hw t ht).continuousWithinAt
  -- The bound on `[0, c]` while `w` stays in the tube before `c`.
  have bound : ∀ c ∈ Icc 0 h, (∀ t ∈ Ico 0 c, w t ∈ Icc ylo yhi) →
      |w c - p.eval c| ≤ gronwallBound δ K R c := by
    intro c hc hin
    have hsub : Icc 0 c ⊆ Icc 0 h := Icc_subset_Icc_right hc.2
    have hg' : ∀ t ∈ Ico 0 c, HasDerivWithinAt w (G (w t)) (Ici t) t := fun t ht =>
      (hw t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, lt_of_lt_of_le ht.2 hc.2⟩)
    have hd := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ y => G y)
      (s := fun _ => Icc ylo yhi) (K := (⟨K, hK.le⟩ : NNReal)) (f := fun t => p.eval t)
      (f' := fun t => p.derivative.eval t) (g := w) (g' := fun t => G (w t))
      (εf := R) (εg := 0) (δ := δ) (a := 0) (b := c)
      (fun _ _ => hlipF) p.continuousOn
      (fun t _ => (p.hasDerivAt t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.dist_eq]
        exact hres t (hsub (Ico_subset_Icc_self ht)))
      (fun t ht => by
        simpa using htube t (hsub (Ico_subset_Icc_self ht)) 0 (by simpa using hrad0))
      (hwc.mono hsub) hg' (fun t _ => by simp) hin
      (by rw [Real.dist_eq, abs_sub_comm]; exact h0) c ⟨hc.1, le_rfl⟩
    rw [Real.dist_eq, abs_sub_comm, add_zero, sub_zero] at hd
    exact hd
  -- `w` stays within `rad` of `p` on `[0, h]`.
  have inside : ∀ t ∈ Icc 0 h, |w t - p.eval t| < rad := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t0, ht0, hr0⟩ := hcon
    let S := Icc 0 h ∩ (fun t => |w t - p.eval t|) ⁻¹' Ici rad
    have hne : S.Nonempty := ⟨t0, ht0, hr0⟩
    have hcont : ContinuousOn (fun t => |w t - p.eval t|) (Icc 0 h) :=
      (hwc.sub p.continuousOn).abs
    have hclosed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    have hmem := hclosed.csInf_mem hne hbdd
    have hin : ∀ t ∈ Ico 0 (sInf S), w t ∈ Icc ylo yhi := by
      intro t ht
      have ht' : t ∈ Icc 0 h := ⟨ht.1, ht.2.le.trans hmem.1.2⟩
      have hnot : t ∉ S := fun hts => (not_le.mpr ht.2) (csInf_le hbdd hts)
      have hlt : |w t - p.eval t| < rad := by
        by_contra hc
        exact hnot ⟨ht', not_lt.mp hc⟩
      have := htube t ht' (w t - p.eval t) hlt.le
      rwa [add_sub_cancel] at this
    have h1 := bound (sInf S) hmem.1 hin
    have h2 : rad ≤ |w (sInf S) - p.eval (sInf S)| := hmem.2
    linarith [mono (sInf S) hmem.1]
  refine (bound s hs fun t ht => ?_).trans (mono s hs)
  have ht' : t ∈ Icc 0 h := ⟨ht.1, ht.2.le.trans hs.2⟩
  have := htube t ht' (w t - p.eval t) (inside t ht').le
  rwa [add_sub_cancel] at this

/-- **Error on a segment.**  Let `w` solve `w' = F(w)` on `[0, h]`, let every point within `rad`
of `p(s)` lie in `[ylo, yhi]` for `s ∈ [0, h]`, let `|F'| ≤ K` on `[ylo, yhi]` with `K > 0`, let
`R` bound the residual `|p' - F(p)|` on `[0, h]`, and let `δ` bound `|w 0 - p 0|`.  When
`gronwallBound δ K R h ≤ E < rad`, `|w s - p s| ≤ E` at every `s ∈ [0, h]`. -/
theorem segment_bound {F p : Polynomial ℝ} {w : ℝ → ℝ} {h ylo yhi rad K R δ E : ℝ}
    (hK : 0 < K)
    (hw : ∀ s ∈ Icc 0 h, HasDerivWithinAt w (F.eval (w s)) (Icc 0 h) s)
    (htube : ∀ s ∈ Icc 0 h, ∀ e, |e| ≤ rad → p.eval s + e ∈ Icc ylo yhi)
    (hlip : ∀ y ∈ Icc ylo yhi, |F.derivative.eval y| ≤ K)
    (hres : ∀ s ∈ Icc 0 h, |p.derivative.eval s - F.eval (p.eval s)| ≤ R)
    (h0 : |w 0 - p.eval 0| ≤ δ) (hE : gronwallBound δ K R h ≤ E) (hrad : E < rad) :
    ∀ s ∈ Icc 0 h, |w s - p.eval s| ≤ E :=
  segment_bound_fun (G := fun y => F.eval y) hK hw htube (lipschitz_of_deriv hK.le hlip) hres h0
    hE hrad

/-! ### Existence -/

/-- The projection of `y` on `[a, b]`. -/
noncomputable def clip (a b y : ℝ) : ℝ := max a (min b y)

theorem clip_mem {a b : ℝ} (hab : a ≤ b) (y : ℝ) : clip a b y ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem clip_of_mem {a b y : ℝ} (h : y ∈ Icc a b) : clip a b y = y := by
  unfold clip
  rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_clip_sub_le (a b y z : ℝ) : |clip a b y - clip a b z| ≤ |y - z| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

/-- **A solution exists on the segment.**  Under the premises of `segment_bound`, for every
initial value `x0` within `δ` of `p 0`, a solution of `w' = F(w)` on `[0, h]` with `w 0 = x0`
exists.  The field clipped to `[ylo, yhi]` is bounded and `K`-Lipschitz everywhere, so the
Picard–Lindelöf theorem gives a solution of the clipped equation on `[0, h]`.  `segment_bound_fun`
shows that it stays within `rad` of `p`, inside `[ylo, yhi]`, where the clipped field is `F`. -/
theorem segment_exists {F p : Polynomial ℝ} {h ylo yhi rad K R δ E x0 : ℝ}
    (hK : 0 < K) (hh : 0 ≤ h)
    (htube : ∀ s ∈ Icc 0 h, ∀ e, |e| ≤ rad → p.eval s + e ∈ Icc ylo yhi)
    (hlip : ∀ y ∈ Icc ylo yhi, |F.derivative.eval y| ≤ K)
    (hres : ∀ s ∈ Icc 0 h, |p.derivative.eval s - F.eval (p.eval s)| ≤ R)
    (h0 : |x0 - p.eval 0| ≤ δ) (hE : gronwallBound δ K R h ≤ E) (hrad : E < rad) :
    ∃ w : ℝ → ℝ, w 0 = x0 ∧ ∀ s ∈ Icc 0 h, HasDerivWithinAt w (F.eval (w s)) (Icc 0 h) s := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  have hR : 0 ≤ R := (abs_nonneg _).trans (hres 0 ⟨le_rfl, hh⟩)
  have hrad0 : 0 ≤ rad := by
    have := (gronwallBound_mono hδ hR hK.le hh).trans hE
    rw [gronwallBound_x0] at this
    linarith
  have hp0 := htube 0 ⟨le_rfl, hh⟩ 0 (by simpa using hrad0)
  have hab : ylo ≤ yhi := hp0.1.trans hp0.2
  have hlipF := lipschitz_of_deriv hK.le hlip
  set G : ℝ → ℝ := fun y => F.eval (clip ylo yhi y) with hGdef
  have hG : LipschitzWith (⟨K, hK.le⟩ : NNReal) G := LipschitzWith.of_dist_le_mul fun y z => by
    simp only [hGdef, Real.dist_eq]
    have := hlipF.dist_le_mul _ (clip_mem hab y) _ (clip_mem hab z)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left (abs_clip_sub_le _ _ _ _) hK.le)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (F.continuousOn (s := Icc ylo yhi))
  set L : NNReal := ⟨max C 0, le_max_right _ _⟩ with hL
  have hGb : ∀ y, ‖G y‖ ≤ L := fun y => (hC _ (clip_mem hab y)).trans (le_max_left _ _)
  have hPL : IsPicardLindelof (fun _ => G) (tmin := 0) (tmax := h) ⟨0, ⟨le_rfl, hh⟩⟩ x0
      (L * ⟨h, hh⟩) 0 L ⟨K, hK.le⟩ :=
    IsPicardLindelof.of_time_independent (fun y _ => hGb y) hG.lipschitzOnWith (by
      simp only [sub_zero, NNReal.coe_zero, max_eq_left hh]
      exact le_rfl)
  obtain ⟨w, hw0, hw⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hw0' : w 0 = x0 := hw0
  have hresG : ∀ s ∈ Icc 0 h, |p.derivative.eval s - G (p.eval s)| ≤ R := by
    intro s hs
    have hin : p.eval s ∈ Icc ylo yhi := by simpa using htube s hs 0 (by simpa using hrad0)
    simp only [hGdef, clip_of_mem hin]
    exact hres s hs
  have hbound := segment_bound_fun (G := G) hK hw htube hG.lipschitzOnWith hresG
    (by rw [hw0']; exact h0) hE hrad
  refine ⟨w, hw0', fun s hs => ?_⟩
  have hin : w s ∈ Icc ylo yhi := by
    have := htube s hs (w s - p.eval s) ((hbound s hs).trans hrad.le)
    rwa [add_sub_cancel] at this
  have := hw s hs
  simp only [hGdef, clip_of_mem hin] at this
  exact this

end Library.Numerics.Trajectory
