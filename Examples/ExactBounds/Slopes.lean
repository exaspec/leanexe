module

public import Examples.ExactBounds.Grid

@[expose] public section

/-!
This module states which Lipschitz bounds `M` pass on the grid of `Examples.ExactBounds.Grid`.  A
bound passes when `M ≥ 0`, some function meets the readings with the bound `M`, and every such
function `e` has `|e x| ≤ r` on `[0, 1]` (`PassingSlopes`).  The theorems conclude about slopes,
the envelopes, and the functions `e` that meet or miss the readings: a bound `|e x| ≤ r`, a function
that exceeds `r`, a function that misses a reading, or a function admissible at one bound and at no
smaller one.  No theorem concludes about anything computed from such a function.

As the slope rises from `M` to `M'`, no term of the upper envelope falls and no term of the lower
envelope rises, so `upperEnd` of the upper envelope's values at a cell's nodes rises by at least
`(M' - M) h / 2` and `lowerEnd` of the lower envelope's values falls by as much, for any data and
any sign of the slopes (`upperEnd_add_le`, `lowerEnd_le_sub`).  Under the pair criterion and for
`M ≥ 0` these are the cell's greatest and least values (`cell_sharp`).  If the pair criterion holds
at a slope, it holds at every larger slope, and if the cells' conditions of the bound criterion
hold at a slope, they hold at every smaller slope, so the passing slopes are empty or a closed
interval (`slopes_empty_or_Icc`).

`LeastSlope L` states `0 ≤ L`, the pair criterion at `L`, and `L = 0` or a pair of distinct nodes
whose constraint holds with equality at `L`, so that no smaller nonnegative slope meets the pair
criterion (`le_of_leastSlope`).  `CellAtRadius M r` states that at the slope `M` some cell's
`upperEnd` equals `r` or its `lowerEnd` equals `-r`, so that at every larger slope that end lies
outside `[-r, r]`.  With `BoundCriterion` at `H`, these witnesses give the passing slopes as
`Set.Icc L H` (`slopes_eq_Icc`), which is empty when `H < L`, a case that forces `L = 0` and
`H < 0` (`least_eq_zero_of_lt`).  `SlopeInterval` adds `L ≤ H`, and it holds exactly when the
passing slopes are the nonempty interval `[L, H]` (`slopeInterval_iff`), so the ends of every
nonempty set meet it.

No slope passes exactly when a reading is empty, `b i < a i`, which makes every slope infeasible,
or when the bound criterion fails at a slope that meets the witnesses at `L`, which makes it fail
at every feasible slope (`slopes_eq_empty_iff`).  A supplied slope can fail while other slopes
pass.  Below `L` no function meets the readings with the Lipschitz bound `M` (`below_least`), and
above `H` some function that meets them exceeds `r` (`above_greatest`).

The readings bound the slope from below only (`feasible_slopes_eq`, `exists_admissible_not_below`,
`readings_do_not_bound_slope`), so `bounded_of_slope_le` takes the Lipschitz bound of a function
as a hypothesis.  Every theorem holds for real data and real `r`.  When the data and `r` are
rational, the ends are rational: `L` is 0 or a quotient `(a i - b j) / |i h - j h|`, and `H` solves
an equation that is affine in the slope on each range of slopes where the nodes whose terms give
the envelopes' nodal values stay fixed.  No theorem states this observation.
-/

namespace Examples.ExactBounds.Grid

/-- The passing slopes: `M ≥ 0`, some function meets the readings with the Lipschitz bound `M`,
and every such function has `|e x| ≤ r` on `[0, 1]`. -/
def PassingSlopes (n : ℕ) (h : ℝ) (a b : ℕ → ℝ) (r : ℝ) : Set ℝ :=
  {M | 0 ≤ M ∧ Feasible n h M a b ∧
    ∀ e, GridAdmissible n h M a b e → ∀ x ∈ Set.Icc (0 : ℝ) 1, |e x| ≤ r}

/-- The witnesses at `L`: `0 ≤ L`, the pair criterion at `L`, and `L = 0` or a pair of distinct
nodes whose constraint holds with equality at `L`. -/
def LeastSlope (n : ℕ) (h : ℝ) (a b : ℕ → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ PairCompatible n h L a b ∧
    (L = 0 ∨ ∃ i : ℕ, i ≤ n ∧ ∃ j : ℕ, j ≤ n ∧ i ≠ j ∧
      a i = b j + L * |(i : ℝ) * h - (j : ℝ) * h|)

/-- At the slope `M`, for some cell `i < n`, `upperEnd` of the upper envelope's values at the
cell's nodes equals `r`, or `lowerEnd` of the lower envelope's values equals `-r`.  Under the pair
criterion and for `M ≥ 0` these are the cell's greatest and least values (`cell_sharp`). -/
def CellAtRadius (n : ℕ) (h M : ℝ) (a b : ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ i : ℕ, i < n ∧
    (upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M = r ∨
      lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M = -r)

/-- The finite test of the endpoints `L ≤ H` of a nonempty interval. -/
def SlopeInterval (n : ℕ) (h : ℝ) (a b : ℕ → ℝ) (r L H : ℝ) : Prop :=
  LeastSlope n h a b L ∧ L ≤ H ∧ BoundCriterion n h H a b r ∧ CellAtRadius n h H a b r

variable {n : ℕ} {h : ℝ} {a b : ℕ → ℝ} {r L H M : ℝ}

/-! ## The envelopes as functions of the slope -/

theorem upperEnv_mono_slope {M M' : ℝ} (hMM : M ≤ M') (x : ℝ) :
    upperEnv n h M b x ≤ upperEnv n h M' b x :=
  le_upperEnv fun j hj => by
    have h1 := upperEnv_le (n := n) (h := h) (M := M) (b := b) hj x
    have h2 := mul_le_mul_of_nonneg_right hMM (abs_nonneg (x - j * h))
    linarith

theorem lowerEnv_anti_slope {M M' : ℝ} (hMM : M ≤ M') (x : ℝ) :
    lowerEnv n h M' a x ≤ lowerEnv n h M a x :=
  lowerEnv_le fun j hj => by
    have h1 := le_lowerEnv (n := n) (h := h) (M := M) (a := a) hj x
    have h2 := mul_le_mul_of_nonneg_right hMM (abs_nonneg (x - j * h))
    linarith

/-- From the slope `M` to `M' ≥ M`, `upperEnd` of a cell's nodal values of the upper envelope
rises by at least `(M' - M) h / 2`, for any data. -/
theorem upperEnd_add_le {M M' : ℝ} (hMM : M ≤ M') (i : ℕ) :
    upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M +
        (M' - M) * h / 2 ≤
      upperEnd (upperEnv n h M' b (i * h)) (upperEnv n h M' b ((i + 1 : ℕ) * h)) h M' := by
  have h1 := upperEnv_mono_slope (n := n) (h := h) (b := b) hMM (i * h)
  have h2 := upperEnv_mono_slope (n := n) (h := h) (b := b) hMM ((i + 1 : ℕ) * h)
  unfold upperEnd
  linarith

/-- From the slope `M` to `M' ≥ M`, `lowerEnd` of a cell's nodal values of the lower envelope
falls by at least `(M' - M) h / 2`, for any data. -/
theorem lowerEnd_le_sub {M M' : ℝ} (hMM : M ≤ M') (i : ℕ) :
    lowerEnd (lowerEnv n h M' a (i * h)) (lowerEnv n h M' a ((i + 1 : ℕ) * h)) h M' ≤
      lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M -
        (M' - M) * h / 2 := by
  have h1 := lowerEnv_anti_slope (n := n) (h := h) (a := a) hMM (i * h)
  have h2 := lowerEnv_anti_slope (n := n) (h := h) (a := a) hMM ((i + 1 : ℕ) * h)
  unfold lowerEnd
  linarith

theorem pairCompatible_mono {M M' : ℝ} (hc : PairCompatible n h M a b) (hMM : M ≤ M') :
    PairCompatible n h M' a b := fun i hi j hj => by
  have := mul_le_mul_of_nonneg_right hMM (abs_nonneg ((i : ℝ) * h - (j : ℝ) * h))
  linarith [hc i hi j hj]

/-- The pair criterion at any slope contains `a i ≤ b i` at every node. -/
theorem diag_le (hc : PairCompatible n h M a b) {i : ℕ} (hi : i ≤ n) : a i ≤ b i := by
  simpa using hc i hi i hi

/-- The bound criterion at a slope gives it at every smaller slope that meets the pair
criterion. -/
theorem boundCriterion_anti (hh : 0 ≤ h) {M M' : ℝ} (hc : PairCompatible n h M a b)
    (hMM : M ≤ M') (hb : BoundCriterion n h M' a b r) : BoundCriterion n h M a b r := by
  have hd := mul_nonneg (sub_nonneg.mpr hMM) hh
  refine ⟨hc, fun i hi => ⟨?_, ?_⟩⟩
  · have := lowerEnd_le_sub (n := n) (h := h) (a := a) hMM i
    linarith [(hb.2 i hi).1]
  · have := upperEnd_add_le (n := n) (h := h) (b := b) hMM i
    linarith [(hb.2 i hi).2]

theorem continuous_upperEnv_slope (x : ℝ) : Continuous fun M => upperEnv n h M b x := by
  unfold upperEnv
  exact Continuous.finset_inf'_apply (f := fun j M => b j + M * |x - (j : ℝ) * h|) _
    fun j _ => continuous_const.add (continuous_id.mul continuous_const)

theorem continuous_lowerEnv_slope (x : ℝ) : Continuous fun M => lowerEnv n h M a x := by
  unfold lowerEnv
  exact Continuous.finset_sup'_apply (f := fun j M => a j - M * |x - (j : ℝ) * h|) _
    fun j _ => continuous_const.sub (continuous_id.mul continuous_const)

theorem continuous_upperEnd_slope (x y : ℝ) :
    Continuous fun M => upperEnd (upperEnv n h M b x) (upperEnv n h M b y) h M := by
  unfold upperEnd
  exact (((continuous_upperEnv_slope x).add (continuous_upperEnv_slope y)).add
    (continuous_id.mul continuous_const)).div_const 2

theorem continuous_lowerEnd_slope (x y : ℝ) :
    Continuous fun M => lowerEnd (lowerEnv n h M a x) (lowerEnv n h M a y) h M := by
  unfold lowerEnd
  exact (((continuous_lowerEnv_slope x).add (continuous_lowerEnv_slope y)).sub
    (continuous_id.mul continuous_const)).div_const 2

/-- The slopes at which every cell meets the cells' conditions of the bound criterion form a
closed set. -/
theorem isClosed_cells (r : ℝ) :
    IsClosed (⋂ i ∈ Finset.range n, {M : ℝ |
      -r ≤ lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M ∧
        upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M ≤ r}) :=
  isClosed_biInter fun i _ =>
    (isClosed_le continuous_const (continuous_lowerEnd_slope (n := n) (h := h) (a := a) (i * h)
      ((i + 1 : ℕ) * h))).inter
      (isClosed_le (continuous_upperEnd_slope (n := n) (h := h) (b := b) (i * h)
        ((i + 1 : ℕ) * h)) continuous_const)

/-! ## Passing slopes -/

theorem node_dist_pos (hnh : (n : ℝ) * h = 1) {i j : ℕ} (hij : i ≠ j) :
    0 < |(i : ℝ) * h - (j : ℝ) * h| := by
  refine abs_pos.mpr fun he => hij ?_
  exact_mod_cast mul_right_cancel₀ (grid_pos hnh).2.ne' (sub_eq_zero.mp he)

theorem mem_passingSlopes (hnh : (n : ℝ) * h = 1) :
    M ∈ PassingSlopes n h a b r ↔ 0 ≤ M ∧ BoundCriterion n h M a b r :=
  ⟨fun ⟨hM, hf⟩ => ⟨hM, (bound_iff hnh hM r).mpr hf⟩,
    fun ⟨hM, hb⟩ => ⟨hM, (bound_iff hnh hM r).mp hb⟩⟩

/-- No nonnegative slope below a slope that meets the witnesses at `L` meets the pair
criterion. -/
theorem le_of_leastSlope (hnh : (n : ℝ) * h = 1) (hL : LeastSlope n h a b L) (hM : 0 ≤ M)
    (hc : PairCompatible n h M a b) : L ≤ M := by
  rcases hL.2.2 with h0 | ⟨i, hi, j, hj, hij, he⟩
  · rw [h0]
    exact hM
  · refine le_of_not_gt fun hlt => ?_
    have := mul_lt_mul_of_pos_right hlt (node_dist_pos hnh hij)
    linarith [hc i hi j hj]

/-- A slope `H` that meets the pair criterion below a slope `L` that meets the witnesses at `L`
forces `L = 0` and `H < 0`. -/
theorem least_eq_zero_of_lt (hnh : (n : ℝ) * h = 1) (hL : LeastSlope n h a b L)
    (hc : PairCompatible n h H a b) (hHL : H < L) : L = 0 ∧ H < 0 := by
  rcases hL.2.2 with h0 | ⟨i, hi, j, hj, hij, he⟩
  · exact ⟨h0, h0 ▸ hHL⟩
  · have := mul_lt_mul_of_pos_right hHL (node_dist_pos hnh hij)
    exact absurd (hc i hi j hj) (not_le.mpr (by linarith))

/-- The witnesses at `L` and at `H`, without `L ≤ H`, give the passing slopes.  When `H < L`,
which forces `L = 0` and `H < 0` (`least_eq_zero_of_lt`), the conclusion states that no slope
passes. -/
theorem slopes_eq_Icc (hnh : (n : ℝ) * h = 1) (hL : LeastSlope n h a b L)
    (hH : BoundCriterion n h H a b r) (hc : CellAtRadius n h H a b r) :
    PassingSlopes n h a b r = Set.Icc L H := by
  have hh := (grid_pos hnh).2
  ext M
  rw [mem_passingSlopes hnh, Set.mem_Icc]
  constructor
  · rintro ⟨hM, hb⟩
    refine ⟨le_of_leastSlope hnh hL hM hb.1, le_of_not_gt fun hHM => ?_⟩
    have hd := mul_pos (sub_pos.mpr hHM) hh
    obtain ⟨i, hi, hu | hl⟩ := hc
    · have := upperEnd_add_le (n := n) (h := h) (b := b) hHM.le i
      linarith [(hb.2 i hi).2]
    · have := lowerEnd_le_sub (n := n) (h := h) (a := a) hHM.le i
      linarith [(hb.2 i hi).1]
  · rintro ⟨hLM, hMH⟩
    exact ⟨hL.1.trans hLM, boundCriterion_anti hh.le (pairCompatible_mono hL.2.1 hLM) hMH hH⟩

/-- With every reading nonempty, some slope meets the witnesses at `L`: the largest of 0 and the
quotients `(a i - b j) / |i h - j h|` over distinct nodes. -/
theorem exists_leastSlope (hnh : (n : ℝ) * h = 1) (hd : ∀ i : ℕ, i ≤ n → a i ≤ b i) :
    ∃ L, LeastSlope n h a b L := by
  have hs : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).Nonempty :=
    Finset.nonempty_range_add_one.product Finset.nonempty_range_add_one
  let g : ℕ × ℕ → ℝ := fun p =>
    if p.1 = p.2 then 0 else (a p.1 - b p.2) / |(p.1 : ℝ) * h - (p.2 : ℝ) * h|
  have hmem : ∀ i j : ℕ, i ≤ n → j ≤ n → (i, j) ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) :=
    fun i j hi hj => Finset.mem_product.mpr ⟨mem_range_of_le hi, mem_range_of_le hj⟩
  refine ⟨(Finset.range (n + 1) ×ˢ Finset.range (n + 1)).sup' hs g, ?_, fun i hi j hj => ?_, ?_⟩
  · have h0 : g (0, 0) = 0 := by simp [g]
    have := Finset.le_sup' g (hmem 0 0 (Nat.zero_le n) (Nat.zero_le n))
    rwa [h0] at this
  · by_cases hij : i = j
    · subst hij
      simpa using hd i hi
    · have hle := Finset.le_sup' g (hmem i j hi hj)
      dsimp only [g] at hle
      rw [ite_eq_right hij, div_le_iff₀ (node_dist_pos hnh hij)] at hle
      linarith
  · obtain ⟨⟨i, j⟩, hp, he⟩ := Finset.exists_mem_eq_sup' hs g
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    by_cases hij : i = j
    · left
      rw [he]
      simp [g, hij]
    · right
      refine ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), j,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hij, ?_⟩
      rw [he]
      dsimp only [g]
      rw [ite_eq_right hij, div_mul_cancel₀ _ (node_dist_pos hnh hij).ne']
      ring

/-- If every cell's ends lie strictly inside `[-r, r]` at `H`, they lie in it at some larger
slope. -/
theorem exists_gt_cells
    (hs : ∀ i : ℕ, i < n →
      -r < lowerEnd (lowerEnv n h H a (i * h)) (lowerEnv n h H a ((i + 1 : ℕ) * h)) h H ∧
        upperEnd (upperEnv n h H b (i * h)) (upperEnv n h H b ((i + 1 : ℕ) * h)) h H < r) :
    ∃ M, H < M ∧ ∀ i : ℕ, i < n →
      -r ≤ lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M ∧
        upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M ≤ r := by
  have hev : ∀ᶠ M in nhds H, ∀ i ∈ Finset.range n,
      -r < lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M ∧
        upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M < r := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨h1, h2⟩ := hs i (Finset.mem_range.mp hi)
    exact (((continuous_lowerEnd_slope (n := n) (h := h) (a := a) (i * h)
      ((i + 1 : ℕ) * h)).tendsto H).eventually (lt_mem_nhds h1)).and
      (((continuous_upperEnd_slope (n := n) (h := h) (b := b) (i * h)
        ((i + 1 : ℕ) * h)).tendsto H).eventually (gt_mem_nhds h2))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hd : dist (H + ε / 2) H < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  refine ⟨H + ε / 2, by linarith, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hball hd i (Finset.mem_range.mpr hi)
  exact ⟨h1.le, h2.le⟩

/-- The test holds exactly when the passing slopes are the nonempty interval `[L, H]`: it is sound,
and the ends of every nonempty set meet it. -/
theorem slopeInterval_iff (hnh : (n : ℝ) * h = 1) :
    SlopeInterval n h a b r L H ↔ L ≤ H ∧ PassingSlopes n h a b r = Set.Icc L H := by
  have hh := (grid_pos hnh).2
  constructor
  · rintro ⟨hL, hLH, hH, hc⟩
    exact ⟨hLH, slopes_eq_Icc hnh hL hH hc⟩
  · rintro ⟨hLH, hS⟩
    have hmem : ∀ M : ℝ, M ∈ Set.Icc L H ↔ 0 ≤ M ∧ BoundCriterion n h M a b r := fun M => by
      rw [← hS, mem_passingSlopes hnh]
    obtain ⟨hL0, hbL⟩ := (hmem L).mp ⟨le_rfl, hLH⟩
    obtain ⟨hH0, hbH⟩ := (hmem H).mp ⟨hLH, le_rfl⟩
    refine ⟨?_, hLH, hbH, ?_⟩
    · obtain ⟨L₀, hL₀⟩ := exists_leastSlope hnh fun i hi => diag_le hbL.1 hi
      have hL₀L := le_of_leastSlope hnh hL₀ hL0 hbL.1
      have hLL₀ := ((hmem L₀).mpr ⟨hL₀.1, boundCriterion_anti hh.le hL₀.2.1 hL₀L hbL⟩).1
      obtain rfl : L₀ = L := le_antisymm hL₀L hLL₀
      exact hL₀
    · by_contra hne
      obtain ⟨M, hHM, hcells⟩ := exists_gt_cells (n := n) (h := h) (a := a) (b := b) (r := r)
        (H := H) fun i hi =>
          ⟨lt_of_le_of_ne (hbH.2 i hi).1 fun he => hne ⟨i, hi, Or.inr he.symm⟩,
            lt_of_le_of_ne (hbH.2 i hi).2 fun he => hne ⟨i, hi, Or.inl he⟩⟩
      have := ((hmem M).mpr ⟨hH0.trans hHM.le, pairCompatible_mono hbH.1 hHM.le, hcells⟩).2
      linarith

/-- The passing slopes are the single slope `L` exactly when the test holds with `H = L`. -/
theorem slopes_eq_singleton_iff (hnh : (n : ℝ) * h = 1) :
    PassingSlopes n h a b r = {L} ↔ SlopeInterval n h a b r L L := by
  rw [slopeInterval_iff hnh, Set.Icc_self]
  exact ⟨fun hS => ⟨le_rfl, hS⟩, fun hS => hS.2⟩

/-! ## No passing slope -/

/-- An empty reading makes every slope infeasible. -/
theorem infeasible_of_reading (hnh : (n : ℝ) * h = 1) {i : ℕ} (hi : i ≤ n) (hab : b i < a i)
    (M : ℝ) : ¬Feasible n h M a b := fun ⟨_, he⟩ => by
  have := diag_le (pairCompatible_of_admissible hnh he) hi
  linarith

theorem slopes_eq_empty_of_reading (hnh : (n : ℝ) * h = 1) {i : ℕ} (hi : i ≤ n)
    (hab : b i < a i) : PassingSlopes n h a b r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun M hM => infeasible_of_reading hnh hi hab M hM.2.1

/-- When the bound criterion fails at `L`, every slope `M ≥ L` is feasible and some function that
meets the readings with the Lipschitz bound `M` exceeds `r` in absolute value on `[0, 1]`. -/
theorem exceeds_of_least (hnh : (n : ℝ) * h = 1) (hL : LeastSlope n h a b L)
    (hb : ¬BoundCriterion n h L a b r) (hM : L ≤ M) :
    Feasible n h M a b ∧
      ∃ e, GridAdmissible n h M a b e ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, r < |e x| := by
  have hh := (grid_pos hnh).2
  have hM0 := hL.1.trans hM
  have hf : Feasible n h M a b := (feasible_iff hnh hM0).mpr (pairCompatible_mono hL.2.1 hM)
  refine ⟨hf, ?_⟩
  by_contra hall
  exact hb (boundCriterion_anti hh.le hL.2.1 hM ((bound_iff hnh hM0 r).mpr
    ⟨hf, fun e he x hx => le_of_not_gt fun hlt => hall ⟨e, he, x, hx, hlt⟩⟩))

theorem slopes_eq_empty_of_least (hnh : (n : ℝ) * h = 1) (hL : LeastSlope n h a b L)
    (hb : ¬BoundCriterion n h L a b r) : PassingSlopes n h a b r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun M hM => by
    obtain ⟨hM0, hbM⟩ := (mem_passingSlopes hnh).mp hM
    exact hb (boundCriterion_anti (grid_pos hnh).2.le hL.2.1
      (le_of_leastSlope hnh hL hM0 hbM.1) hbM)

/-- No slope passes exactly when a reading is empty or the bound criterion fails at a slope that
meets the witnesses at `L`. -/
theorem slopes_eq_empty_iff (hnh : (n : ℝ) * h = 1) :
    PassingSlopes n h a b r = ∅ ↔
      (∃ i : ℕ, i ≤ n ∧ b i < a i) ∨
        ∃ L, LeastSlope n h a b L ∧ ¬BoundCriterion n h L a b r := by
  constructor
  · intro hS
    by_cases hd : ∀ i : ℕ, i ≤ n → a i ≤ b i
    · obtain ⟨L, hL⟩ := exists_leastSlope hnh hd
      refine Or.inr ⟨L, hL, fun hb => ?_⟩
      have : L ∈ PassingSlopes n h a b r := (mem_passingSlopes hnh).mpr ⟨hL.1, hb⟩
      rw [hS] at this
      exact Set.notMem_empty L this
    · refine Or.inl ?_
      by_contra hno
      exact hd fun i hi => le_of_not_gt fun hlt => hno ⟨i, hi, hlt⟩
  · rintro (⟨i, hi, hab⟩ | ⟨L, hL, hb⟩)
    · exact slopes_eq_empty_of_reading hnh hi hab
    · exact slopes_eq_empty_of_least hnh hL hb

/-- Under the pair criterion, the bound criterion fails exactly when some cell's `upperEnd`
exceeds `r` or its `lowerEnd` lies below `-r`. -/
theorem not_boundCriterion_iff (hc : PairCompatible n h M a b) :
    ¬BoundCriterion n h M a b r ↔
      ∃ i : ℕ, i < n ∧
        (r < upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M ∨
          lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M < -r) := by
  constructor
  · intro hn
    by_contra hall
    simp only [not_exists, not_and, not_or, not_lt] at hall
    exact hn ⟨hc, fun i hi => ⟨(hall i hi).2, (hall i hi).1⟩⟩
  · rintro ⟨i, hi, hu | hl⟩ ⟨_, hb⟩
    · exact absurd (hb i hi).2 (not_le.mpr hu)
    · exact absurd (hb i hi).1 (not_le.mpr hl)

/-! ## The shape of the passing set -/

/-- The passing slopes are empty or a closed interval `[L, H]` with `L ≤ H`. -/
theorem slopes_empty_or_Icc (hnh : (n : ℝ) * h = 1) :
    PassingSlopes n h a b r = ∅ ∨
      ∃ L H, L ≤ H ∧ PassingSlopes n h a b r = Set.Icc L H := by
  rcases (PassingSlopes n h a b r).eq_empty_or_nonempty with hS | ⟨M₀, hM₀⟩
  · exact Or.inl hS
  right
  obtain ⟨hn, hh⟩ := grid_pos hnh
  obtain ⟨hM₀0, hbM₀⟩ := (mem_passingSlopes hnh).mp hM₀
  obtain ⟨L, hL⟩ := exists_leastSlope hnh fun i hi => diag_le hbM₀.1 hi
  have hge : ∀ M ∈ PassingSlopes n h a b r, L ≤ M := fun M hM => by
    obtain ⟨hM0, hbM⟩ := (mem_passingSlopes hnh).mp hM
    exact le_of_leastSlope hnh hL hM0 hbM.1
  have hLS : L ∈ PassingSlopes n h a b r :=
    (mem_passingSlopes hnh).mpr ⟨hL.1, boundCriterion_anti hh.le hL.2.1 (hge M₀ hM₀) hbM₀⟩
  have hbdd : BddAbove (PassingSlopes n h a b r) := by
    obtain ⟨U0, hU0⟩ : ∃ U0 : ℝ, ∀ M ∈ PassingSlopes n h a b r, U0 + (M - L) * h / 2 ≤ r :=
      ⟨_, fun M hM => (upperEnd_add_le (n := n) (h := h) (b := b) (hge M hM) 0).trans
        (((mem_passingSlopes hnh).mp hM).2.2 0 hn).2⟩
    refine ⟨L + 2 * (r - U0) / h, fun M hM => ?_⟩
    have h1 := hU0 M hM
    have h3 := (le_div_iff₀ hh).mpr (show (M - L) * h ≤ 2 * (r - U0) by linarith)
    linarith
  have hLH : L ≤ sSup (PassingSlopes n h a b r) := le_csSup hbdd hLS
  have hcells : sSup (PassingSlopes n h a b r) ∈ ⋂ i ∈ Finset.range n, {M : ℝ |
      -r ≤ lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M ∧
        upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M ≤ r} :=
    (isClosed_cells r).closure_subset_iff.mpr (fun M hM => Set.mem_iInter₂.mpr fun i hi =>
      ((mem_passingSlopes hnh).mp hM).2.2 i (Finset.mem_range.mp hi))
      (csSup_mem_closure ⟨M₀, hM₀⟩ hbdd)
  have hbH : BoundCriterion n h (sSup (PassingSlopes n h a b r)) a b r :=
    ⟨pairCompatible_mono hL.2.1 hLH, fun i hi =>
      Set.mem_iInter₂.mp hcells i (Finset.mem_range.mpr hi)⟩
  refine ⟨L, sSup (PassingSlopes n h a b r), hLH, Set.Subset.antisymm
    (fun M hM => ⟨hge M hM, le_csSup hbdd hM⟩) fun M hM => ?_⟩
  exact (mem_passingSlopes hnh).mpr ⟨hL.1.trans hM.1,
    boundCriterion_anti hh.le (pairCompatible_mono hL.2.1 hM.1) hM.2 hbH⟩

/-! ## The slope as a hypothesis -/

/-- The readings bound the slope from below only: every `M ≥ L` is feasible. -/
theorem feasible_slopes_eq (hnh : (n : ℝ) * h = 1) (hL : LeastSlope n h a b L) :
    {M | 0 ≤ M ∧ Feasible n h M a b} = Set.Ici L := by
  ext M
  constructor
  · rintro ⟨hM, hf⟩
    exact le_of_leastSlope hnh hL hM ((feasible_iff hnh hM).mp hf)
  · intro hLM
    have hM : 0 ≤ M := hL.1.trans hLM
    exact ⟨hM, (feasible_iff hnh hM).mpr (pairCompatible_mono hL.2.1 hLM)⟩

/-- Below `L` no function meets the readings with the Lipschitz bound `M`: for every pair of
distinct nodes whose constraint holds with equality at `L`, every function with the Lipschitz
bound `M` on `[0, 1]` that is at least the lower end at node `i` exceeds the upper end at node `j`.
For `0 ≤ M < L`, `LeastSlope L` contains such a pair. -/
theorem below_least (hnh : (n : ℝ) * h = 1) (hL : LeastSlope n h a b L) (hM : 0 ≤ M)
    (hML : M < L) :
    ¬Feasible n h M a b ∧
      ∀ i : ℕ, i ≤ n → ∀ j : ℕ, j ≤ n → i ≠ j →
        a i = b j + L * |(i : ℝ) * h - (j : ℝ) * h| → ∀ e : ℝ → ℝ,
          (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |e x - e y| ≤ M * |x - y|) →
            a i ≤ e (i * h) → b j < e (j * h) := by
  refine ⟨fun hf => absurd (le_of_leastSlope hnh hL hM ((feasible_iff hnh hM).mp hf))
    (not_le.mpr hML), fun i hi j hj hij he e hLip hai => ?_⟩
  have h1 := abs_le.mp (hLip _ (node_mem hnh hi) _ (node_mem hnh hj))
  have h2 := mul_lt_mul_of_pos_right hML (node_dist_pos hnh hij)
  linarith [h1.2]

/-- Above `H` some function meets the readings with the Lipschitz bound `M` and exceeds `r` in
absolute value at a point of `[0, 1]`. -/
theorem above_greatest (hnh : (n : ℝ) * h = 1) (ht : SlopeInterval n h a b r L H)
    (hM : H < M) :
    Feasible n h M a b ∧
      ∃ e, GridAdmissible n h M a b e ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, r < |e x| := by
  obtain ⟨hL, hLH, _, i, hi, hc⟩ := ht
  have hh := (grid_pos hnh).2
  have hM0 : 0 ≤ M := hL.1.trans (hLH.trans hM.le)
  have hpc := pairCompatible_mono hL.2.1 (hLH.trans hM.le)
  have hd := mul_pos (sub_pos.mpr hM) hh
  refine ⟨(feasible_iff hnh hM0).mpr hpc, ?_⟩
  obtain ⟨⟨⟨e, he, t, ht, hte⟩, _⟩, ⟨⟨e', he', t', ht', hte'⟩, _⟩⟩ := cell_sharp hnh hM0 hpc hi
  rcases hc with hu | hl
  · have := upperEnd_add_le (n := n) (h := h) (b := b) hM.le i
    refine ⟨e', he', t', cell_subset hnh hi ht', ?_⟩
    rw [hte']
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have := lowerEnd_le_sub (n := n) (h := h) (a := a) hM.le i
    refine ⟨e, he, t, cell_subset hnh hi ht, ?_⟩
    rw [hte]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- A function that meets the readings with a Lipschitz bound `M` no greater than a passing slope
`H` has `|e x| ≤ r` on `[0, 1]`.  The readings do not supply the bound `M`. -/
theorem bounded_of_slope_le (hH : H ∈ PassingSlopes n h a b r) (hM : M ≤ H) {e : ℝ → ℝ}
    (he : GridAdmissible n h M a b e) : ∀ x ∈ Set.Icc (0 : ℝ) 1, |e x| ≤ r :=
  hH.2.2 e ⟨he.1, fun x hx y hy =>
    (he.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _))⟩

/-- For `M ≥ L`, the upper envelope at `M` meets the readings with the Lipschitz bound `M` and with
no smaller bound: it rises with slope `M` from a node with the least upper end. -/
theorem exists_admissible_not_below (hnh : (n : ℝ) * h = 1) (hL : LeastSlope n h a b L)
    (hLM : L ≤ M) :
    GridAdmissible n h M a b (upperEnv n h M b) ∧
      ∀ M' : ℝ, M' < M → ¬GridAdmissible n h M' a b (upperEnv n h M b) := by
  obtain ⟨hn, hh⟩ := grid_pos hnh
  have hM0 : 0 ≤ M := hL.1.trans hLM
  refine ⟨(envelopes_admissible hM0 (pairCompatible_mono hL.2.1 hLM)).2, fun M' hM hadm => ?_⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.range (n + 1)) b
    Finset.nonempty_range_add_one
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hbk : ∀ j : ℕ, j ≤ n → b k ≤ b j := fun j hj => hmin j (mem_range_of_le hj)
  obtain ⟨c, hcn, hck⟩ : ∃ c : ℕ, c < n ∧ ((c : ℝ) = k ∨ (c : ℝ) + 1 = k) := by
    rcases Nat.lt_or_ge k n with hlt | hge
    · exact ⟨k, hlt, Or.inl rfl⟩
    · refine ⟨n - 1, by omega, Or.inr ?_⟩
      have : n - 1 + 1 = k := by omega
      exact_mod_cast this
  have hy : (c : ℝ) * h + h / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    cell_subset hnh hcn ⟨by linarith, by push_cast; linarith⟩
  have hyk : |(c : ℝ) * h + h / 2 - k * h| = h / 2 := by
    rcases hck with e | e
    · rw [← e, add_sub_cancel_left, abs_of_pos (half_pos hh)]
    · rw [← e, show (c : ℝ) * h + h / 2 - (c + 1) * h = -(h / 2) by ring, abs_neg,
        abs_of_pos (half_pos hh)]
  have hUx : upperEnv n h M b (k * h) = b k :=
    upperEnv_eq_of (k := k) (fun j hj => by
      have := mul_nonneg hM0 (abs_nonneg ((k : ℝ) * h - j * h))
      linarith [hbk j hj]) hkn (by rw [sub_self, abs_zero, mul_zero, add_zero])
  have hUy : upperEnv n h M b ((c : ℝ) * h + h / 2) = b k + M * (h / 2) :=
    upperEnv_eq_of (k := k) (fun j hj => by
      have hj' : h / 2 ≤ |(c : ℝ) * h + h / 2 - j * h| := by
        rcases Nat.lt_or_ge c j with hcj | hcj
        · have : (c : ℝ) + 1 ≤ j := by exact_mod_cast hcj
          have := mul_le_mul_of_nonneg_right this hh.le
          rw [abs_sub_comm]
          exact le_abs.mpr (Or.inl (by linarith))
        · have : (j : ℝ) ≤ c := by exact_mod_cast hcj
          have := mul_le_mul_of_nonneg_right this hh.le
          exact le_abs.mpr (Or.inl (by linarith))
      have := mul_le_mul_of_nonneg_left hj' hM0
      linarith [hbk j hj]) hkn (by rw [hyk])
  have hlip := hadm.2 _ hy _ (node_mem hnh hkn)
  rw [hUy, hUx, hyk, add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg hM0 (half_pos hh).le)] at hlip
  have := mul_lt_mul_of_pos_right hM (half_pos hh)
  linarith

/-- The readings establish no upper bound on the slope: for `L ≤ M' < M`, some function meets
the readings with the Lipschitz bound `M` and with no Lipschitz bound `M'`. -/
theorem readings_do_not_bound_slope (hnh : (n : ℝ) * h = 1) (hL : LeastSlope n h a b L)
    {M' : ℝ} (hLM' : L ≤ M') (hM : M' < M) :
    ∃ e, GridAdmissible n h M a b e ∧ ¬GridAdmissible n h M' a b e := by
  obtain ⟨he, hne⟩ := exists_admissible_not_below hnh hL (hLM'.trans hM.le)
  exact ⟨_, he, hne M' hM⟩

#print axioms slopes_eq_Icc
#print axioms least_eq_zero_of_lt
#print axioms slopeInterval_iff
#print axioms slopes_eq_singleton_iff
#print axioms infeasible_of_reading
#print axioms slopes_eq_empty_of_reading
#print axioms exceeds_of_least
#print axioms slopes_eq_empty_of_least
#print axioms slopes_eq_empty_iff
#print axioms not_boundCriterion_iff
#print axioms slopes_empty_or_Icc
#print axioms feasible_slopes_eq
#print axioms below_least
#print axioms above_greatest
#print axioms bounded_of_slope_le
#print axioms exists_admissible_not_below
#print axioms readings_do_not_bound_slope

end Examples.ExactBounds.Grid
