module

public import Library.Numerics.Flow.Series
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
One segment of the flow enclosure, over the reals.  `Segment` collects the hypotheses: a function
`x` on `[0, h]` whose right derivative lies within `w` of `F(x)` while `x` is in the tube, a
candidate `p` with residual at most `d`, a matrix `M` with `M(0) = 1`, a family `K` of
sets of matrices with entries bounded by `Ā`, and bounds `m` and `g`.  For each `y` in the tube
of radii `rad` about `p(s)`, some `A ∈ K s` satisfies `F(y) − F(p(s)) = A (y − p(s))`.  The bound
`m` applies to `M(s) (x(0) − p(0))` and `g` to `(A M(s) − M'(s)) (x(0) − p(0))` for `A ∈ K s`.

`Segment.enclosure` states that when `m + bound Ā (g + d + w) (rad + m) J h` lies below `rad` in
every component, `x(s) − p(s) − M(s) (x(0) − p(0))` is at most `bound Ā (g + d + w) (rad + m) J s`
and `x(s) − p(s)` is at most `m + bound Ā (g + d + w) (rad + m) J h` on `[0, h]`, entry by entry.

The proof has three parts.  `deviation_le` compares a function `D` with `D(0) = 0`, `|D| ≤ u`, and
`|D'| ≤ Ā |D| + R` with the bounds of every order, by induction on the order: Mathlib's
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` bounds `|D|` by a function whose derivative
bounds `|D'|`, and the derivative of the bound of order `J + 1` is `Ā` applied to the bound of
order `J`, plus `R`.  `Segment.deviation_of_inTube` applies it to
`D(s) = x(s) − p(s) − M(s) (x(0) − p(0))` on `[0, T]` when `x` lies in the tube before `T`, where
`D' = A D + (A M − M') (x(0) − p(0)) + (x' − F(x)) − (p' − F(p))`.  `Segment.enclosure` then shows
that `x` stays in the tube: the set of times `T` before which `x` lies in the tube is closed,
and at such a `T` the bound gives `|x(T) − p(T)| < rad`, which continuity extends to the right
of `T`.  The test is strict because a field that is not Lipschitz outside the tube admits a
solution that leaves the tube from its boundary.
-/

namespace Library.Numerics.Flow

open Set Matrix Filter Topology

variable {ι : Type*} [Fintype ι]

/-- **Comparison with the bounds.**  Let `D` be continuous on `[0, T]` with `D(0) = 0` and a
right derivative `D'` on `[0, T)`, let `A` have nonnegative entries, and let `|D| ≤ u` and
`|D'| ≤ A |D| + R` hold on `[0, T)`, entry by entry.  Then `|D(s)| ≤ bound A R u (J + 1) s` on
`[0, T]` for every `J`. -/
theorem deviation_le {A : Matrix ι ι ℝ} {R u : ι → ℝ} {T : ℝ} {D D' : ℝ → ι → ℝ}
    (hA : ∀ i k, 0 ≤ A i k)
    (hc : ∀ i, ContinuousOn (fun s => D s i) (Icc 0 T))
    (hd : ∀ s ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun t => D t i) (D' s i) (Ici s) s)
    (h0 : ∀ i, D 0 i = 0)
    (hb : ∀ s ∈ Ico 0 T, ∀ i, |D' s i| ≤ (A *ᵥ fun k => |D s k|) i + R i)
    (hu : ∀ s ∈ Ico 0 T, ∀ i, |D s i| ≤ u i) (J : ℕ) :
    ∀ s ∈ Icc 0 T, ∀ i, |D s i| ≤ bound A R u (J + 1) s i := by
  have fence : ∀ J, (∀ s ∈ Ico 0 T, ∀ i, |D s i| ≤ bound A R u J s i) →
      ∀ s ∈ Icc 0 T, ∀ i, |D s i| ≤ bound A R u (J + 1) s i := by
    intro J hJ s hs i
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => D t i)
      (f' := fun t => D' t i) (a := 0) (b := T) (B := fun t => bound A R u (J + 1) t i)
      (B' := fun t => (A *ᵥ bound A R u J t) i + R i) (hc i) (fun t ht => hd t ht i)
      (by simp [h0 i, bound_at_zero]) (fun t => hasDerivAt_bound A R u J t i)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact (hb t ht i).trans (add_le_add (mulVec_le_mulVec hA (hJ t ht) i) le_rfl))
      hs
    simpa only [Real.norm_eq_abs] using key
  have all : ∀ J, ∀ s ∈ Ico 0 T, ∀ i, |D s i| ≤ bound A R u J s i := by
    intro J
    induction J with
    | zero =>
      intro s hs i
      rw [bound_order_zero]
      exact hu s hs i
    | succ J ih => exact fun s hs i => fence J ih s (Ico_subset_Icc_self hs) i
  exact fence J (all J)

/-- `y` lies in the tube of radii `rad` about `c`. -/
def InTube (rad c y : ι → ℝ) : Prop := ∀ i, |y i - c i| ≤ rad i

/-- The hypotheses of one segment of length `h` for a function `x` with right derivative `x'`, a
candidate `p` with right derivative `p'`, and a matrix function `M` with right derivative `M'`.
The vectors bound, entry by entry: `w` the disturbance `x' − F(x)` in the tube, `d` the residual,
`m` the image `M(s) (x(0) − p(0))`, and `g` the vector `(A M(s) − M'(s)) (x(0) − p(0))` for every
`A ∈ K s`.  For each `y` in the tube about `p(s)`, some `A ∈ K s` satisfies
`F(y) − F(p(s)) = A (y − p(s))`.  The same `Abar` bounds every `K s` on `[0, h)`. -/
structure Segment [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ) (h : ℝ) (x x' p p' : ℝ → ι → ℝ)
    (M M' : ℝ → Matrix ι ι ℝ) (K : ℝ → Set (Matrix ι ι ℝ)) (Abar : Matrix ι ι ℝ)
    (rad m g d w : ι → ℝ) : Prop where
  pos : 0 < h
  rad_nonneg : ∀ i, 0 ≤ rad i
  x_cont : ∀ i, ContinuousOn (fun t => x t i) (Icc 0 h)
  x_deriv : ∀ s ∈ Ico 0 h, ∀ i, HasDerivWithinAt (fun t => x t i) (x' s i) (Ici s) s
  w_nonneg : ∀ i, 0 ≤ w i
  disturbance : ∀ s ∈ Ico 0 h, InTube rad (p s) (x s) → ∀ i, |x' s i - F (x s) i| ≤ w i
  p_cont : ∀ i, ContinuousOn (fun t => p t i) (Icc 0 h)
  p_deriv : ∀ s ∈ Ico 0 h, ∀ i, HasDerivWithinAt (fun t => p t i) (p' s i) (Ici s) s
  residual : ∀ s ∈ Ico 0 h, ∀ i, |p' s i - F (p s) i| ≤ d i
  M_zero : M 0 = 1
  M_cont : ∀ i k, ContinuousOn (fun t => M t i k) (Icc 0 h)
  M_deriv : ∀ s ∈ Ico 0 h, ∀ i k, HasDerivWithinAt (fun t => M t i k) (M' s i k) (Ici s) s
  jacobian : ∀ s ∈ Ico 0 h, ∀ y, InTube rad (p s) y → ∃ A ∈ K s, F y - F (p s) = A *ᵥ (y - p s)
  jacobian_le : ∀ s ∈ Ico 0 h, ∀ A ∈ K s, ∀ i k, |A i k| ≤ Abar i k
  image_le : ∀ s ∈ Icc 0 h, ∀ i, |(M s *ᵥ (x 0 - p 0)) i| ≤ m i
  linear_le : ∀ s ∈ Ico 0 h, ∀ A ∈ K s, ∀ i,
    |(A *ᵥ (M s *ᵥ (x 0 - p 0))) i - (M' s *ᵥ (x 0 - p 0)) i| ≤ g i

namespace Segment

variable [DecidableEq ι] {F : (ι → ℝ) → ι → ℝ} {h : ℝ} {x x' p p' : ℝ → ι → ℝ}
  {M M' : ℝ → Matrix ι ι ℝ} {K : ℝ → Set (Matrix ι ι ℝ)} {Abar : Matrix ι ι ℝ}
  {rad m g d w : ι → ℝ}

theorem m_nonneg (S : Segment F h x x' p p' M M' K Abar rad m g d w) (i : ι) : 0 ≤ m i :=
  (abs_nonneg _).trans (S.image_le 0 ⟨le_rfl, S.pos.le⟩ i)

theorem exists_mem (S : Segment F h x x' p p' M M' K Abar rad m g d w)
    (s : ℝ) (hs : s ∈ Ico 0 h) : ∃ A, A ∈ K s := by
  obtain ⟨A, hA, -⟩ := S.jacobian s hs (p s) (by
    intro i
    rw [sub_self, abs_zero]
    exact S.rad_nonneg i)
  exact ⟨A, hA⟩

theorem Abar_nonneg (S : Segment F h x x' p p' M M' K Abar rad m g d w) (i k : ι) :
    0 ≤ Abar i k := by
  have h0 : (0 : ℝ) ∈ Ico 0 h := ⟨le_rfl, S.pos⟩
  obtain ⟨A, hA⟩ := S.exists_mem 0 h0
  exact (abs_nonneg _).trans (S.jacobian_le 0 h0 A hA i k)

theorem R_nonneg (S : Segment F h x x' p p' M M' K Abar rad m g d w) (i : ι) :
    0 ≤ (g + d + w) i := by
  have h0 : (0 : ℝ) ∈ Ico 0 h := ⟨le_rfl, S.pos⟩
  obtain ⟨A, hA⟩ := S.exists_mem 0 h0
  have hg := (abs_nonneg _).trans (S.linear_le 0 h0 A hA i)
  have hd := (abs_nonneg _).trans (S.residual 0 h0 i)
  exact add_nonneg (add_nonneg hg hd) (S.w_nonneg i)

theorem u_nonneg (S : Segment F h x x' p p' M M' K Abar rad m g d w) (i : ι) :
    0 ≤ (rad + m) i :=
  add_nonneg (S.rad_nonneg i) (S.m_nonneg i)

/-- While `x` lies in the tube before `T`, the difference between `x − p` and the image of the
initial difference under `M` is at most the bound of every positive order on `[0, T]`. -/
theorem deviation_of_inTube (S : Segment F h x x' p p' M M' K Abar rad m g d w) {T : ℝ}
    (hT : T ∈ Icc 0 h) (hin : ∀ τ ∈ Ico 0 T, InTube rad (p τ) (x τ)) (J : ℕ) :
    ∀ s ∈ Icc 0 T, ∀ i, |x s i - p s i - (M s *ᵥ (x 0 - p 0)) i| ≤
      bound Abar (g + d + w) (rad + m) (J + 1) s i := by
  have hsub : Ico 0 T ⊆ Ico 0 h := Ico_subset_Ico_right hT.2
  have hMd : ∀ s ∈ Ico 0 h, ∀ i, HasDerivWithinAt (fun t => (M t *ᵥ (x 0 - p 0)) i)
      ((M' s *ᵥ (x 0 - p 0)) i) (Ici s) s := fun s hs i => by
    simp only [mulVec_apply_eq_sum]
    exact HasDerivWithinAt.fun_sum fun k _ => (S.M_deriv s hs i k).mul_const _
  have hMc : ∀ i, ContinuousOn (fun t => (M t *ᵥ (x 0 - p 0)) i) (Icc 0 h) := fun i => by
    simp only [mulVec_apply_eq_sum]
    exact continuousOn_finsetSum _ fun k _ => (S.M_cont i k).mul continuousOn_const
  refine deviation_le (D := fun s i => x s i - p s i - (M s *ᵥ (x 0 - p 0)) i)
    (D' := fun s i => x' s i - p' s i - (M' s *ᵥ (x 0 - p 0)) i) S.Abar_nonneg
    (fun i => (((S.x_cont i).sub (S.p_cont i)).sub (hMc i)).mono (Icc_subset_Icc_right hT.2))
    (fun s hs i =>
      ((S.x_deriv s (hsub hs) i).fun_sub (S.p_deriv s (hsub hs) i)).fun_sub (hMd s (hsub hs) i))
    (fun i => ?_) (fun s hs i => ?_) (fun s hs i => ?_) J
  · simp [S.M_zero]
  · obtain ⟨A, hAK, hA⟩ := S.jacobian s (hsub hs) (x s) (hin s hs)
    have hsplit : x s - p s =
        (fun k => x s k - p s k - (M s *ᵥ (x 0 - p 0)) k) + M s *ᵥ (x 0 - p 0) := by
      funext k
      simp
    have hAi : F (x s) i - F (p s) i =
        (A *ᵥ fun k => x s k - p s k - (M s *ᵥ (x 0 - p 0)) k) i +
          (A *ᵥ (M s *ᵥ (x 0 - p 0))) i := by
      have hi := congrFun hA i
      rw [hsplit, mulVec_add] at hi
      exact hi
    have h1 := abs_le.mp (S.disturbance s (hsub hs) (hin s hs) i)
    have h2 := abs_le.mp (S.residual s (hsub hs) i)
    have h3 := abs_le.mp (S.linear_le s (hsub hs) A hAK i)
    have h4 := abs_le.mp (abs_mulVec_le_mulVec (S.jacobian_le s (hsub hs) A hAK)
      (fun k => x s k - p s k - (M s *ᵥ (x 0 - p 0)) k) i)
    beta_reduce at h4 ⊢
    simp only [Pi.add_apply]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  · have h1 := abs_le.mp (hin s hs i)
    have h2 := abs_le.mp (S.image_le s ⟨hs.1, (hs.2.trans_le hT.2).le⟩ i)
    rw [Pi.add_apply, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Enclosure on a segment.**  When `m + bound Abar (g + d + w) (rad + m) J h` lies below `rad`
in every component, then at every `s ∈ [0, h]` and in every component, `x − p` differs from the
image `M(s) (x(0) − p(0))` by at most `bound Abar (g + d + w) (rad + m) J s`, and `x − p` is at
most `m + bound Abar (g + d + w) (rad + m) J h`. -/
theorem enclosure (S : Segment F h x x' p p' M M' K Abar rad m g d w) {J : ℕ}
    (hE : ∀ i, m i + bound Abar (g + d + w) (rad + m) J h i < rad i) :
    ∀ s ∈ Icc 0 h, ∀ i,
      |x s i - p s i - (M s *ᵥ (x 0 - p 0)) i| ≤ bound Abar (g + d + w) (rad + m) J s i ∧
        |x s i - p s i| ≤ m i + bound Abar (g + d + w) (rad + m) J h i := by
  obtain _ | J := J
  · intro s _ i
    have hi := hE i
    rw [bound_order_zero, Pi.add_apply] at hi
    exfalso
    linarith [S.m_nonneg i]
  have strict : ∀ T ∈ Icc 0 h, (∀ τ ∈ Ico 0 T, InTube rad (p τ) (x τ)) → ∀ i,
      |x T i - p T i - (M T *ᵥ (x 0 - p 0)) i| ≤
          bound Abar (g + d + w) (rad + m) (J + 1) T i ∧
        |x T i - p T i| ≤ m i + bound Abar (g + d + w) (rad + m) (J + 1) h i := by
    intro T hT hin i
    have h1 := S.deviation_of_inTube hT hin J T ⟨hT.1, le_rfl⟩ i
    have h2 := abs_le.mp (S.image_le T hT i)
    have h3 := bound_mono S.Abar_nonneg S.R_nonneg S.u_nonneg (J + 1) hT.1 hT.2 i
    refine ⟨h1, ?_⟩
    have h1' := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2.1, h2.2]
  have stay : Icc 0 h ⊆ {T : ℝ | ∀ τ, 0 ≤ τ → τ < T → τ ≤ h → InTube rad (p τ) (x τ)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (IsClosed.inter ?_ isClosed_Icc) ?_ ?_
    · have hset : {T : ℝ | ∀ τ, 0 ≤ τ → τ < T → τ ≤ h → InTube rad (p τ) (x τ)} =
          ⋂ τ ∈ {τ : ℝ | 0 ≤ τ ∧ τ ≤ h ∧ ¬InTube rad (p τ) (x τ)}, Iic τ := by
        ext T
        simp only [mem_ofPred_eq, mem_iInter, mem_Iic]
        constructor
        · rintro hT τ ⟨h0, hh, hn⟩
          by_contra hlt
          exact hn (hT τ h0 (not_le.mp hlt) hh)
        · intro hT τ h0 hlt hh
          by_contra hn
          exact absurd (hT τ ⟨h0, hh, hn⟩) (not_le.mpr hlt)
      rw [hset]
      exact isClosed_biInter fun τ _ => isClosed_Iic
    · intro τ h0 hlt _
      exact absurd hlt (not_lt.mpr h0)
    · rintro T ⟨hTP, hT⟩
      have hTc : T ∈ Icc 0 h := Ico_subset_Icc_self hT
      have hs := strict T hTc fun τ hτ => hTP τ hτ.1 hτ.2 (hτ.2.le.trans hT.2.le)
      have hev : ∀ᶠ t in 𝓝[Icc 0 h] T, ∀ i, |x t i - p t i| < rad i := by
        rw [eventually_all]
        intro i
        have hc : ContinuousWithinAt (fun t => |x t i - p t i|) (Icc 0 h) T :=
          ((S.x_cont i).sub (S.p_cont i)).abs T hTc
        exact hc.tendsto.eventually (Iio_mem_nhds ((hs i).2.trans_lt (hE i)))
      obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
      obtain ⟨l, r, hTlr, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
      refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r, hTlr.2, ?_⟩
      intro T' hT' τ h0 hlt hh
      rcases lt_or_ge τ T with hτ | hτ
      · exact hTP τ h0 hτ hh
      · intro i
        exact (hUsub ⟨hlr ⟨hTlr.1.trans_le hτ, hlt.trans hT'.2⟩, h0, hh⟩ i).le
  intro s hs i
  exact strict s hs
    (fun τ hτ => stay (right_mem_Icc.mpr S.pos.le) τ hτ.1 (hτ.2.trans_le hs.2)
      (hτ.2.le.trans hs.2)) i

end Segment

end Library.Numerics.Flow
