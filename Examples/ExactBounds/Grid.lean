module

public import Examples.ExactBounds.Math

@[expose] public section

/-!
This module states the exact range, on each cell of a uniform grid of `[0, 1]`, of the functions
that meet interval measurements at the nodes with a Lipschitz bound `M`, and it relates the range to
`rangeResult`, the specification of the export `lipschitzRange`.

The grid has `n` cells of width `h`, with `n h = 1`, and nodes `i h` for natural `i ≤ n`.  A
function `e` on ℝ is admissible (`GridAdmissible`) when `a i ≤ e (i h) ≤ b i` at every node and
`|e x - e y| ≤ M |x - y|` on `[0, 1]`.  The data are functions on ℕ, of which only the entries at
`i ≤ n` matter (`data_congr`).

The lower envelope `lowerEnv`, the maximum over all nodes `j ≤ n` of `a j - M |x - j h|`, and the
upper envelope `upperEnv`, the minimum of `b j + M |x - j h|`, are `M`-Lipschitz on ℝ for any data.
The pair criterion `PairCompatible`, `a i ≤ b j + M |i h - j h|` for every ordered pair with
`i = j` included, is equivalent to the existence of an admissible function (`feasible_iff`), and so
is `lowerEnv ≤ upperEnv` at every node (`feasible_iff_nodes`).  Under the criterion both envelopes
are admissible (`envelopes_admissible`) and every admissible function lies between them on
`[0, 1]` (`envelope_bounds`).  The adjusted values `L i` and `U i` are the envelopes' values at
node `i`.

On cell `i`, the lower envelope lies at or below the larger of the lines of slopes `-M` and `M`
through its nodal values (`lowerEnv_cell_le`) and at or above their mean (`lowerEnd_le_lowerEnv`),
and `crossing` gives a point of the cell where both lines lie at or below `lowerEnd` of the nodal
values, so the lower envelope reaches that value on the cell (`exists_lowerEnv_eq`).  The upper
envelope lies at or above the smaller of the lines through its nodal values and reaches `upperEnd`
of them (`exists_upperEnv_eq`).  Under the criterion, the lower envelope is one admissible function
that takes both adjusted lower nodal values `L i` and `L (i + 1)` and reaches
`lowerEnd (L i) (L (i + 1)) h M` on the cell, and the upper envelope is one that takes `U i` and
`U (i + 1)` and reaches `upperEnd (U i) (U (i + 1)) h M` (`envelopes_attain`).  With
`envelope_bounds`, these give the least and the greatest values on the cell of all admissible
functions (`cell_sharp`).  One admissible function need not attain both the least and the greatest
value: with `M = 0` every admissible function is constant on `[0, 1]`.  `cell_values_eq` shows
that the values fill the interval between the two ends, through the convex combinations of the two
envelopes and the intermediate value theorem.

The adjusted pairs `(L i, L (i + 1))` and `(U i, U (i + 1))` satisfy `|B - A| ≤ M h` for any data,
feasible or not (`adjusted_compatible`).  `rangeResult` therefore returns status 0 on their words
whether or not any function meets the measurements (`lower_status`, `upper_status`), and
`lipschitzRange_eq` equates the program with `rangeResult`.  The results give the cell's extremes
under the pair criterion (`lower_result`, `upper_result`), and without it no cell has a value
(`cell_values_empty`).
-/

namespace Examples.ExactBounds.Grid

/-! ## Definitions -/

/-- `e` meets the measurement `[a i, b i]` at the node `i h` for every natural `i ≤ n`, and
`|e x - e y| ≤ M |x - y|` for all `x` and `y` in `[0, 1]`. -/
def GridAdmissible (n : ℕ) (h M : ℝ) (a b : ℕ → ℝ) (e : ℝ → ℝ) : Prop :=
  (∀ i : ℕ, i ≤ n → a i ≤ e (i * h) ∧ e (i * h) ≤ b i) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |e x - e y| ≤ M * |x - y|

/-- Some function on ℝ is admissible. -/
def Feasible (n : ℕ) (h M : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∃ e : ℝ → ℝ, GridAdmissible n h M a b e

/-- The pair criterion: `a i ≤ b j + M |i h - j h|` for every ordered pair of natural indices
`i, j ≤ n`, the pairs `i = j` included. -/
def PairCompatible (n : ℕ) (h M : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i ≤ n → ∀ j : ℕ, j ≤ n → a i ≤ b j + M * |(i : ℝ) * h - (j : ℝ) * h|

/-- The lower envelope `max_{j ≤ n} (a j - M |x - j h|)`, over all nodes. -/
noncomputable def lowerEnv (n : ℕ) (h M : ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun j => a j - M * |x - (j : ℝ) * h|

/-- The upper envelope `min_{j ≤ n} (b j + M |x - j h|)`, over all nodes. -/
noncomputable def upperEnv (n : ℕ) (h M : ℝ) (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one fun j => b j + M * |x - (j : ℝ) * h|

/-- The values at the points of the closed cell `[i h, (i + 1) h]` of all admissible functions. -/
def CellValues (n : ℕ) (h M : ℝ) (a b : ℕ → ℝ) (i : ℕ) : Set ℝ :=
  {v | ∃ e, GridAdmissible n h M a b e ∧
    ∃ t ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h), e t = v}

/-- The finite criterion for `|e x| ≤ r` on `[0, 1]`: the pair criterion and, for every cell
`i < n`, `-r ≤ lowerEnd (L i) (L (i + 1)) h M` and `upperEnd (U i) (U (i + 1)) h M ≤ r`, where
`L` and `U` are the envelopes' values at the nodes. -/
def BoundCriterion (n : ℕ) (h M : ℝ) (a b : ℕ → ℝ) (r : ℝ) : Prop :=
  PairCompatible n h M a b ∧ ∀ i : ℕ, i < n →
    -r ≤ lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M ∧
    upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M ≤ r

variable {n : ℕ} {h M : ℝ} {a b : ℕ → ℝ}

/-! ## The grid -/

/-- `n h = 1` gives `n > 0` and `h > 0`. -/
theorem grid_pos (hnh : (n : ℝ) * h = 1) : 0 < n ∧ 0 < h := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp at hnh
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨hn, lt_of_not_ge fun hh => ?_⟩
    have := mul_nonpos_of_nonneg_of_nonpos hn'.le hh
    linarith

theorem node_mem (hnh : (n : ℝ) * h = 1) {i : ℕ} (hi : i ≤ n) :
    (i : ℝ) * h ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := (grid_pos hnh).2
  refine ⟨mul_nonneg (Nat.cast_nonneg i) hh.le, ?_⟩
  rw [← hnh]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le

theorem cell_subset (hnh : (n : ℝ) * h = 1) {i : ℕ} (hi : i < n) :
    Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc (node_mem hnh hi.le).1 (node_mem hnh (Nat.succ_le_of_lt hi)).2

theorem node_step (i : ℕ) : ((i + 1 : ℕ) : ℝ) * h - i * h = h := by
  push_cast
  ring

/-- Every point of `[0, 1]` lies in a cell `i < n`. -/
theorem exists_cell (hnh : (n : ℝ) * h = 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i : ℕ, i < n ∧ x ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) := by
  obtain ⟨hn, hh⟩ := grid_pos hnh
  have hq : 0 ≤ x / h := div_nonneg hx.1 hh.le
  by_cases hk : ⌊x / h⌋₊ < n
  · refine ⟨⌊x / h⌋₊, hk, ?_, ?_⟩
    · have := Nat.floor_le hq
      rwa [le_div_iff₀ hh] at this
    · have := Nat.lt_floor_add_one (x / h)
      rw [div_lt_iff₀ hh] at this
      push_cast
      exact this.le
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · have h1 : (n : ℝ) ≤ x / h :=
        le_trans (by exact_mod_cast not_lt.mp hk) (Nat.floor_le hq)
      rw [le_div_iff₀ hh, hnh] at h1
      have h2 : ((n - 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hh.le
      linarith
    · rw [Nat.sub_add_cancel hn, hnh]
      exact hx.2

/-! ## Envelopes -/

theorem mem_range_of_le {j : ℕ} (hj : j ≤ n) : j ∈ Finset.range (n + 1) :=
  Finset.mem_range.mpr (by omega)

theorem le_lowerEnv {j : ℕ} (hj : j ≤ n) (x : ℝ) :
    a j - M * |x - j * h| ≤ lowerEnv n h M a x :=
  Finset.le_sup' (fun j : ℕ => a j - M * |x - (j : ℝ) * h|) (mem_range_of_le hj)

theorem lowerEnv_le {x c : ℝ} (hc : ∀ j : ℕ, j ≤ n → a j - M * |x - j * h| ≤ c) :
    lowerEnv n h M a x ≤ c :=
  Finset.sup'_le _ _ fun j hj => hc j (by have := Finset.mem_range.mp hj; omega)

theorem upperEnv_le {j : ℕ} (hj : j ≤ n) (x : ℝ) :
    upperEnv n h M b x ≤ b j + M * |x - j * h| :=
  Finset.inf'_le (fun j : ℕ => b j + M * |x - (j : ℝ) * h|) (mem_range_of_le hj)

theorem le_upperEnv {x c : ℝ} (hc : ∀ j : ℕ, j ≤ n → c ≤ b j + M * |x - j * h|) :
    c ≤ upperEnv n h M b x :=
  Finset.le_inf' _ _ fun j hj => hc j (by have := Finset.mem_range.mp hj; omega)

/-- The value of the lower envelope from a bound on every term and a term that reaches it. -/
theorem lowerEnv_eq_of {x c : ℝ} (hle : ∀ j : ℕ, j ≤ n → a j - M * |x - j * h| ≤ c) {k : ℕ}
    (hk : k ≤ n) (hkc : a k - M * |x - k * h| = c) : lowerEnv n h M a x = c :=
  le_antisymm (lowerEnv_le hle) (hkc ▸ le_lowerEnv hk x)

/-- The value of the upper envelope from a bound on every term and a term that reaches it. -/
theorem upperEnv_eq_of {x c : ℝ} (hle : ∀ j : ℕ, j ≤ n → c ≤ b j + M * |x - j * h|) {k : ℕ}
    (hk : k ≤ n) (hkc : b k + M * |x - k * h| = c) : upperEnv n h M b x = c :=
  le_antisymm (hkc ▸ upperEnv_le hk x) (le_upperEnv hle)

theorem abs_sub_le_sum_abs (x y z : ℝ) : |y - z| ≤ |x - y| + |x - z| := by
  rw [abs_sub_comm x y]
  exact abs_sub_le y x z

theorem lowerEnv_le_add (hM : 0 ≤ M) (x y : ℝ) :
    lowerEnv n h M a x ≤ lowerEnv n h M a y + M * |x - y| := by
  refine lowerEnv_le fun j hj => ?_
  have h1 := le_lowerEnv (a := a) (M := M) (h := h) hj y
  have h2 := mul_le_mul_of_nonneg_left (abs_sub_le_sum_abs x y (j * h)) hM
  linarith

theorem upperEnv_le_add (hM : 0 ≤ M) (x y : ℝ) :
    upperEnv n h M b x ≤ upperEnv n h M b y + M * |x - y| := by
  have : upperEnv n h M b x - M * |x - y| ≤ upperEnv n h M b y := by
    refine le_upperEnv fun j hj => ?_
    have h1 := upperEnv_le (b := b) (M := M) (h := h) hj x
    have h2 := mul_le_mul_of_nonneg_left (abs_sub_le_sum_abs y x (j * h)) hM
    rw [abs_sub_comm y x] at h2
    linarith
  linarith

/-- The lower envelope is `M`-Lipschitz on ℝ, for any data. -/
theorem lowerEnv_lipschitz (hM : 0 ≤ M) (x y : ℝ) :
    |lowerEnv n h M a x - lowerEnv n h M a y| ≤ M * |x - y| := by
  have h1 := lowerEnv_le_add (n := n) (h := h) (a := a) hM x y
  have h2 := lowerEnv_le_add (n := n) (h := h) (a := a) hM y x
  rw [abs_sub_comm y x] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The upper envelope is `M`-Lipschitz on ℝ, for any data. -/
theorem upperEnv_lipschitz (hM : 0 ≤ M) (x y : ℝ) :
    |upperEnv n h M b x - upperEnv n h M b y| ≤ M * |x - y| := by
  have h1 := upperEnv_le_add (n := n) (h := h) (b := b) hM x y
  have h2 := upperEnv_le_add (n := n) (h := h) (b := b) hM y x
  rw [abs_sub_comm y x] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-! ## Feasibility -/

/-- Every admissible function lies between the envelopes on `[0, 1]`. -/
theorem envelope_bounds (hnh : (n : ℝ) * h = 1) {e : ℝ → ℝ} (he : GridAdmissible n h M a b e)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lowerEnv n h M a x ≤ e x ∧ e x ≤ upperEnv n h M b x := by
  obtain ⟨hm, hL⟩ := he
  constructor
  · refine lowerEnv_le fun j hj => ?_
    have := abs_le.mp (hL x hx _ (node_mem hnh hj))
    linarith [(hm j hj).1]
  · refine le_upperEnv fun j hj => ?_
    have := abs_le.mp (hL x hx _ (node_mem hnh hj))
    linarith [(hm j hj).2]

/-- An admissible function gives the pair criterion. -/
theorem pairCompatible_of_admissible (hnh : (n : ℝ) * h = 1) {e : ℝ → ℝ}
    (he : GridAdmissible n h M a b e) : PairCompatible n h M a b := by
  intro i hi j hj
  have := abs_le.mp (he.2 _ (node_mem hnh hi) _ (node_mem hnh hj))
  linarith [(he.1 i hi).1, (he.1 j hj).2]

/-- Under the pair criterion both envelopes are admissible. -/
theorem envelopes_admissible (hM : 0 ≤ M) (hc : PairCompatible n h M a b) :
    GridAdmissible n h M a b (lowerEnv n h M a) ∧ GridAdmissible n h M a b (upperEnv n h M b) := by
  refine ⟨⟨fun i hi => ⟨?_, ?_⟩, fun x _ y _ => lowerEnv_lipschitz hM x y⟩,
    ⟨fun i hi => ⟨?_, ?_⟩, fun x _ y _ => upperEnv_lipschitz hM x y⟩⟩
  · simpa using le_lowerEnv (a := a) (M := M) (h := h) hi (i * h)
  · refine lowerEnv_le fun j hj => ?_
    have := hc j hj i hi
    rw [abs_sub_comm] at this
    linarith
  · exact le_upperEnv fun j hj => hc i hi j hj
  · simpa using upperEnv_le (b := b) (M := M) (h := h) hi (i * h)

/-- The pair criterion is equivalent to feasibility, for every `M ≥ 0`, `M = 0` included. -/
theorem feasible_iff (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M) :
    Feasible n h M a b ↔ PairCompatible n h M a b :=
  ⟨fun ⟨_, he⟩ => pairCompatible_of_admissible hnh he,
    fun hc => ⟨_, (envelopes_admissible hM hc).1⟩⟩

/-- Equivalent nodal form: `L i ≤ U i` at every node. -/
theorem feasible_iff_nodes (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M) :
    Feasible n h M a b ↔
      ∀ i : ℕ, i ≤ n → lowerEnv n h M a (i * h) ≤ upperEnv n h M b (i * h) := by
  constructor
  · rintro ⟨e, he⟩ i hi
    have := envelope_bounds hnh he (node_mem hnh hi)
    exact this.1.trans this.2
  · intro hn
    refine (feasible_iff hnh hM).mpr fun i hi j hj => ?_
    have h1 : a i ≤ lowerEnv n h M a (i * h) := by
      simpa using le_lowerEnv (a := a) (M := M) (h := h) hi (i * h)
    exact h1.trans ((hn i hi).trans (upperEnv_le hj _))

/-- `M = 0`: feasible exactly when every lower end is at most every upper end. -/
theorem feasible_slope_zero (hnh : (n : ℝ) * h = 1) :
    Feasible n h 0 a b ↔ ∀ i : ℕ, i ≤ n → ∀ j : ℕ, j ≤ n → a i ≤ b j := by
  rw [feasible_iff hnh le_rfl]
  simp only [PairCompatible, zero_mul, add_zero]

/-- At each point of `[0, 1]` the envelopes are the least and the greatest admissible values. -/
theorem point_sharp (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M) (hc : PairCompatible n h M a b)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {v | ∃ e, GridAdmissible n h M a b e ∧ e x = v} (lowerEnv n h M a x) ∧
      IsGreatest {v | ∃ e, GridAdmissible n h M a b e ∧ e x = v} (upperEnv n h M b x) := by
  obtain ⟨hl, hu⟩ := envelopes_admissible hM hc
  refine ⟨⟨⟨_, hl, rfl⟩, ?_⟩, ⟨⟨_, hu, rfl⟩, ?_⟩⟩
  · rintro v ⟨e, he, rfl⟩
    exact (envelope_bounds hnh he hx).1
  · rintro v ⟨e, he, rfl⟩
    exact (envelope_bounds hnh he hx).2

/-! ## Adjusted pairs -/

theorem lowerEnv_step (hh : 0 ≤ h) (hM : 0 ≤ M) (i : ℕ) :
    |lowerEnv n h M a ((i + 1 : ℕ) * h) - lowerEnv n h M a (i * h)| ≤ M * h := by
  have := lowerEnv_lipschitz (n := n) (h := h) (a := a) hM ((i + 1 : ℕ) * h) (i * h)
  rwa [node_step, abs_of_nonneg hh] at this

theorem upperEnv_step (hh : 0 ≤ h) (hM : 0 ≤ M) (i : ℕ) :
    |upperEnv n h M b ((i + 1 : ℕ) * h) - upperEnv n h M b (i * h)| ≤ M * h := by
  have := upperEnv_lipschitz (n := n) (h := h) (b := b) hM ((i + 1 : ℕ) * h) (i * h)
  rwa [node_step, abs_of_nonneg hh] at this

/-- The adjusted neighbor pairs are compatible in the sense of `lipschitzRange`, with no
feasibility premise: the envelopes are `M`-Lipschitz for any data. -/
theorem adjusted_compatible (hh : 0 ≤ h) (hM : 0 ≤ M) (i : ℕ) :
    |lowerEnv n h M a ((i + 1 : ℕ) * h) - lowerEnv n h M a (i * h)| ≤ M * h ∧
    |upperEnv n h M b ((i + 1 : ℕ) * h) - upperEnv n h M b (i * h)| ≤ M * h ∧
    (∃ f, Admissible (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M f) ∧
    (∃ f, Admissible (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M f) :=
  ⟨lowerEnv_step hh hM i, upperEnv_step hh hM i,
    (exists_admissible_iff hh hM).mpr (lowerEnv_step hh hM i),
    (exists_admissible_iff hh hM).mpr (upperEnv_step hh hM i)⟩

/-! ## Cells -/

/-- For `|B - A| ≤ m w`, some `s` of `[0, w]` puts both `A - m s` and `B - m (w - s)` at or below
`lowerEnd A B w m`. -/
theorem crossing {A B w m : ℝ} (hw : 0 ≤ w) (hm : 0 ≤ m) (hc : |B - A| ≤ m * w) :
    ∃ s ∈ Set.Icc 0 w, A - m * s ≤ lowerEnd A B w m ∧ B - m * (w - s) ≤ lowerEnd A B w m := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  unfold lowerEnd
  rcases hm.eq_or_lt with h0 | hp
  · subst h0
    exact ⟨0, ⟨le_rfl, hw⟩, by linarith, by linarith⟩
  · have hs : m * ((A - B + m * w) / (2 * m)) = (A - B + m * w) / 2 := by
      field_simp
    refine ⟨(A - B + m * w) / (2 * m), ⟨?_, ?_⟩, ?_, ?_⟩
    · apply div_nonneg <;> linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
    · rw [hs]
      linarith
    · rw [mul_sub, hs]
      linarith

/-- On cell `i`, the lower envelope lies at or below the larger of the lines of slope `∓M`
through its nodal values. -/
theorem lowerEnv_cell_le (hh : 0 ≤ h) {i : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)) :
    lowerEnv n h M a t ≤ max (lowerEnv n h M a (i * h) - M * (t - i * h))
      (lowerEnv n h M a ((i + 1 : ℕ) * h) - M * (((i + 1 : ℕ) : ℝ) * h - t)) := by
  refine lowerEnv_le fun j hj => ?_
  rcases le_or_gt j i with hji | hij
  · have hjh : (j : ℝ) * h ≤ i * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hji) hh
    have e1 : |t - j * h| = (t - i * h) + |(i : ℝ) * h - j * h| := by
      rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
      ring
    have := le_lowerEnv (a := a) (M := M) (h := h) hj (i * h)
    refine le_max_of_le_left ?_
    rw [e1, mul_add]
    linarith
  · have hjh : ((i + 1 : ℕ) : ℝ) * h ≤ j * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh
    have e1 : |t - j * h| = (((i + 1 : ℕ) : ℝ) * h - t) + |((i + 1 : ℕ) : ℝ) * h - j * h| := by
      rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
      ring
    have := le_lowerEnv (a := a) (M := M) (h := h) hj (((i + 1 : ℕ) : ℝ) * h)
    refine le_max_of_le_right ?_
    rw [e1, mul_add]
    linarith

/-- On cell `i`, the upper envelope lies at or above the smaller of the lines of slope `±M`
through its nodal values. -/
theorem le_upperEnv_cell (hh : 0 ≤ h) {i : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)) :
    min (upperEnv n h M b (i * h) + M * (t - i * h))
      (upperEnv n h M b ((i + 1 : ℕ) * h) + M * (((i + 1 : ℕ) : ℝ) * h - t)) ≤
      upperEnv n h M b t := by
  refine le_upperEnv fun j hj => ?_
  rcases le_or_gt j i with hji | hij
  · have hjh : (j : ℝ) * h ≤ i * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hji) hh
    have e1 : |t - j * h| = (t - i * h) + |(i : ℝ) * h - j * h| := by
      rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
      ring
    have := upperEnv_le (b := b) (M := M) (h := h) hj (i * h)
    refine min_le_of_left_le ?_
    rw [e1, mul_add]
    linarith
  · have hjh : ((i + 1 : ℕ) : ℝ) * h ≤ j * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh
    have e1 : |t - j * h| = (((i + 1 : ℕ) : ℝ) * h - t) + |((i + 1 : ℕ) : ℝ) * h - j * h| := by
      rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
      ring
    have := upperEnv_le (b := b) (M := M) (h := h) hj (((i + 1 : ℕ) : ℝ) * h)
    refine min_le_of_right_le ?_
    rw [e1, mul_add]
    linarith

/-- On cell `i`, the lower envelope is at least `lowerEnd` of its nodal values, for any data. -/
theorem lowerEnd_le_lowerEnv (hM : 0 ≤ M) {i : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)) :
    lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M ≤
      lowerEnv n h M a t := by
  have h1 := lowerEnv_le_add (n := n) (h := h) (a := a) hM (i * h) t
  have h2 := lowerEnv_le_add (n := n) (h := h) (a := a) hM ((i + 1 : ℕ) * h) t
  rw [abs_of_nonpos (by linarith [ht.1])] at h1
  rw [abs_of_nonneg (by linarith [ht.2])] at h2
  have hs : M * (((i + 1 : ℕ) : ℝ) * h - i * h) = M * h := by rw [node_step]
  unfold lowerEnd
  linarith

/-- On cell `i`, the upper envelope is at most `upperEnd` of its nodal values, for any data. -/
theorem upperEnv_le_upperEnd (hM : 0 ≤ M) {i : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)) :
    upperEnv n h M b t ≤
      upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M := by
  have h1 := upperEnv_le_add (n := n) (h := h) (b := b) hM t (i * h)
  have h2 := upperEnv_le_add (n := n) (h := h) (b := b) hM t ((i + 1 : ℕ) * h)
  rw [abs_of_nonneg (by linarith [ht.1])] at h1
  rw [abs_of_nonpos (by linarith [ht.2])] at h2
  have hs : M * (((i + 1 : ℕ) : ℝ) * h - i * h) = M * h := by rw [node_step]
  unfold upperEnd
  linarith

/-- The lower envelope reaches `lowerEnd` of its nodal values on cell `i`, for any data. -/
theorem exists_lowerEnv_eq (hh : 0 ≤ h) (hM : 0 ≤ M) (i : ℕ) :
    ∃ t ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h),
      lowerEnv n h M a t =
        lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M := by
  obtain ⟨s, hs, h1, h2⟩ := crossing hh hM (lowerEnv_step (n := n) (a := a) hh hM i)
  have hstep := node_step (h := h) i
  have ht : (i : ℝ) * h + s ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨_, ht, le_antisymm ((lowerEnv_cell_le hh ht).trans (max_le ?_ ?_))
    (lowerEnd_le_lowerEnv hM ht)⟩
  · rwa [show (i : ℝ) * h + s - i * h = s by ring]
  · rwa [show ((i + 1 : ℕ) : ℝ) * h - (i * h + s) = h - s by linarith]

/-- The upper envelope reaches `upperEnd` of its nodal values on cell `i`, for any data. -/
theorem exists_upperEnv_eq (hh : 0 ≤ h) (hM : 0 ≤ M) (i : ℕ) :
    ∃ t ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h),
      upperEnv n h M b t =
        upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M := by
  have hc : |-upperEnv n h M b ((i + 1 : ℕ) * h) - -upperEnv n h M b (i * h)| ≤ M * h := by
    rw [← abs_neg]
    convert upperEnv_step (n := n) (b := b) hh hM i using 2
    ring
  obtain ⟨s, hs, h1, h2⟩ := crossing hh hM hc
  have hstep := node_step (h := h) i
  have ht : (i : ℝ) * h + s ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  unfold lowerEnd at h1 h2
  refine ⟨_, ht, le_antisymm (upperEnv_le_upperEnd hM ht)
    (le_trans ?_ (le_upperEnv_cell hh ht))⟩
  unfold upperEnd
  refine le_min ?_ ?_
  · rw [show (i : ℝ) * h + s - i * h = s by ring]
    linarith
  · rw [show ((i + 1 : ℕ) : ℝ) * h - (i * h + s) = h - s by linarith]
    linarith

/-- Under the pair criterion, the lower envelope is an admissible function that takes the adjusted
lower nodal values `L i` and `L (i + 1)` and reaches `lowerEnd (L i) (L (i + 1)) h M` at a point of
cell `i`, and the upper envelope is an admissible function that takes `U i` and `U (i + 1)` and
reaches `upperEnd (U i) (U (i + 1)) h M` at a point of the cell.  The nodal values hold by the
definition of `L` and `U`. -/
theorem envelopes_attain (hh : 0 ≤ h) (hM : 0 ≤ M) (hc : PairCompatible n h M a b) (i : ℕ) :
    (GridAdmissible n h M a b (lowerEnv n h M a) ∧
      ∃ t ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h),
        lowerEnv n h M a t =
          lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M) ∧
    (GridAdmissible n h M a b (upperEnv n h M b) ∧
      ∃ t ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h),
        upperEnv n h M b t =
          upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M) :=
  ⟨⟨(envelopes_admissible hM hc).1, exists_lowerEnv_eq hh hM i⟩,
    ⟨(envelopes_admissible hM hc).2, exists_upperEnv_eq hh hM i⟩⟩

/-- The exact least and greatest values on cell `i` of all admissible functions.  The lower
envelope attains the least value and the upper envelope the greatest (`envelopes_attain`), and
other admissible functions can attain them as well. -/
theorem cell_sharp (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M) (hc : PairCompatible n h M a b)
    {i : ℕ} (hi : i < n) :
    IsLeast (CellValues n h M a b i)
        (lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M) ∧
      IsGreatest (CellValues n h M a b i)
        (upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M) := by
  have hh := (grid_pos hnh).2.le
  obtain ⟨hl, hu⟩ := envelopes_admissible hM hc
  obtain ⟨t, ht, hte⟩ := exists_lowerEnv_eq (n := n) (a := a) hh hM i
  obtain ⟨s, hs, hse⟩ := exists_upperEnv_eq (n := n) (b := b) hh hM i
  refine ⟨⟨⟨_, hl, t, ht, hte⟩, ?_⟩, ⟨⟨_, hu, s, hs, hse⟩, ?_⟩⟩
  · rintro v ⟨e, he, x, hx, rfl⟩
    exact (lowerEnd_le_lowerEnv hM hx).trans (envelope_bounds hnh he (cell_subset hnh hi hx)).1
  · rintro v ⟨e, he, x, hx, rfl⟩
    exact (envelope_bounds hnh he (cell_subset hnh hi hx)).2.trans (upperEnv_le_upperEnd hM hx)

/-- A convex combination of admissible functions is admissible. -/
theorem admissible_combo {e₁ e₂ : ℝ → ℝ} (h₁ : GridAdmissible n h M a b e₁)
    (h₂ : GridAdmissible n h M a b e₂) {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    GridAdmissible n h M a b fun x => (1 - l) * e₁ x + l * e₂ x := by
  obtain ⟨hl0, hl1⟩ := hl
  have hl1' : 0 ≤ 1 - l := sub_nonneg.mpr hl1
  refine ⟨fun i hi => ⟨?_, ?_⟩, fun x hx y hy => ?_⟩
  · have := mul_le_mul_of_nonneg_left (h₁.1 i hi).1 hl1'
    have := mul_le_mul_of_nonneg_left (h₂.1 i hi).1 hl0
    linarith
  · have := mul_le_mul_of_nonneg_left (h₁.1 i hi).2 hl1'
    have := mul_le_mul_of_nonneg_left (h₂.1 i hi).2 hl0
    linarith
  · have e : (1 - l) * e₁ x + l * e₂ x - ((1 - l) * e₁ y + l * e₂ y) =
        (1 - l) * (e₁ x - e₁ y) + l * (e₂ x - e₂ y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hl1', abs_of_nonneg hl0]
    have := mul_le_mul_of_nonneg_left (h₁.2 x hx y hy) hl1'
    have := mul_le_mul_of_nonneg_left (h₂.2 x hx y hy) hl0
    linarith

/-- The values on cell `i` fill the closed interval between the two ends. -/
theorem cell_values_eq (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M) (hc : PairCompatible n h M a b)
    {i : ℕ} (hi : i < n) :
    CellValues n h M a b i =
      Set.Icc (lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M)
        (upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M) := by
  obtain ⟨⟨_, hlo⟩, ⟨_, hhi⟩⟩ := cell_sharp hnh hM hc hi
  refine Set.Subset.antisymm (fun v hv => ⟨hlo hv, hhi hv⟩) ?_
  rintro v ⟨hv1, hv2⟩
  have hh := (grid_pos hnh).2.le
  obtain ⟨hl, hu⟩ := envelopes_admissible hM hc
  obtain ⟨t, ht, hte⟩ := exists_lowerEnv_eq (n := n) (a := a) hh hM i
  obtain ⟨s, hs, hse⟩ := exists_upperEnv_eq (n := n) (b := b) hh hM i
  have hcl := continuous_of_abs_le hM (lowerEnv_lipschitz (n := n) (h := h) (a := a) hM)
  have hcu := continuous_of_abs_le hM (upperEnv_lipschitz (n := n) (h := h) (b := b) hM)
  have hφ : Continuous fun l : ℝ => (1 - l) * lowerEnv n h M a ((1 - l) * t + l * s) +
      l * upperEnv n h M b ((1 - l) * t + l * s) := by
    fun_prop
  obtain ⟨l, hl01, hlv⟩ := intermediate_value_Icc zero_le_one hφ.continuousOn
    ⟨by simpa [hte] using hv1, by simpa [hse] using hv2⟩
  refine ⟨_, admissible_combo hl hu hl01, (1 - l) * t + l * s, ⟨?_, ?_⟩, hlv⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hl01.2) (sub_nonneg.mpr ht.1),
      mul_nonneg hl01.1 (sub_nonneg.mpr hs.1)]
  · linarith [mul_nonneg (sub_nonneg.mpr hl01.2) (sub_nonneg.mpr ht.2),
      mul_nonneg hl01.1 (sub_nonneg.mpr hs.2)]

/-- Without the pair criterion no cell has a value, so no least or greatest value exists. -/
theorem cell_values_empty (hnh : (n : ℝ) * h = 1) (hc : ¬PairCompatible n h M a b) (i : ℕ) :
    CellValues n h M a b i = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, he, _⟩ => hc (pairCompatible_of_admissible hnh he)

/-- The finite criterion for `|e x| ≤ r` on `[0, 1]`, with its converse and the existence of an
admissible function. -/
theorem bound_iff (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M) (r : ℝ) :
    BoundCriterion n h M a b r ↔
      Feasible n h M a b ∧
        ∀ e, GridAdmissible n h M a b e → ∀ x ∈ Set.Icc (0 : ℝ) 1, |e x| ≤ r := by
  constructor
  · rintro ⟨hc, hb⟩
    refine ⟨(feasible_iff hnh hM).mpr hc, fun e he x hx => ?_⟩
    obtain ⟨i, hi, hxi⟩ := exists_cell hnh hx
    obtain ⟨⟨_, hlo⟩, ⟨_, hhi⟩⟩ := cell_sharp hnh hM hc hi
    have h1 := hlo ⟨e, he, x, hxi, rfl⟩
    have h2 := hhi ⟨e, he, x, hxi, rfl⟩
    exact abs_le.mpr ⟨by linarith [(hb i hi).1], by linarith [(hb i hi).2]⟩
  · rintro ⟨hf, hb⟩
    have hc := (feasible_iff hnh hM).mp hf
    refine ⟨hc, fun i hi => ?_⟩
    obtain ⟨⟨⟨e, he, t, ht, hte⟩, _⟩, ⟨⟨e', he', t', ht', hte'⟩, _⟩⟩ := cell_sharp hnh hM hc hi
    have h1 := abs_le.mp (hb e he t (cell_subset hnh hi ht))
    have h2 := abs_le.mp (hb e' he' t' (cell_subset hnh hi ht'))
    rw [hte] at h1
    rw [hte'] at h2
    exact ⟨h1.1, h2.2⟩

/-- The definitions read the data only at the indices `i ≤ n`. -/
theorem data_congr {a' b' : ℕ → ℝ} (ha : ∀ i : ℕ, i ≤ n → a i = a' i)
    (hb : ∀ i : ℕ, i ≤ n → b i = b' i) :
    (∀ e, GridAdmissible n h M a b e ↔ GridAdmissible n h M a' b' e) ∧
      (PairCompatible n h M a b ↔ PairCompatible n h M a' b') ∧
      lowerEnv n h M a = lowerEnv n h M a' ∧ upperEnv n h M b = upperEnv n h M b' := by
  refine ⟨fun e => ⟨fun ⟨hm, hL⟩ => ⟨fun i hi => ?_, hL⟩, fun ⟨hm, hL⟩ => ⟨fun i hi => ?_, hL⟩⟩,
    ⟨fun hc i hi j hj => ?_, fun hc i hi j hj => ?_⟩, funext fun x => ?_, funext fun x => ?_⟩
  · rw [← ha i hi, ← hb i hi]
    exact hm i hi
  · rw [ha i hi, hb i hi]
    exact hm i hi
  · rw [← ha i hi, ← hb j hj]
    exact hc i hi j hj
  · rw [ha i hi, hb j hj]
    exact hc i hi j hj
  · refine le_antisymm (lowerEnv_le fun j hj => ?_) (lowerEnv_le fun j hj => ?_)
    · rw [ha j hj]
      exact le_lowerEnv hj x
    · rw [← ha j hj]
      exact le_lowerEnv hj x
  · refine le_antisymm (le_upperEnv fun j hj => ?_) (le_upperEnv fun j hj => ?_)
    · rw [← hb j hj]
      exact upperEnv_le hj x
    · rw [hb j hj]
      exact upperEnv_le hj x

/-! ## Words: `rangeResult` on the adjusted pairs -/

/-- The words of an adjusted lower pair are `Compatible`, and `rangeResult` returns status 0, for
any data, feasible or not. -/
theorem lower_status (hh : 0 ≤ h) (hM : 0 ≤ M) {i : ℕ} {l0 l1 hw mw : UInt64}
    (hf : Fits l0 ∧ Fits l1 ∧ Fits hw ∧ Fits mw)
    (e0 : val l0 = lowerEnv n h M a (i * h)) (e1 : val l1 = lowerEnv n h M a ((i + 1 : ℕ) * h))
    (eh : val hw = h) (em : val mw = M) :
    Compatible l0 l1 hw mw ∧ (rangeResult l0 l1 hw mw).1 = 0 := by
  have hc : Compatible l0 l1 hw mw := by
    unfold Compatible
    rw [e0, e1, eh, em]
    exact (exists_admissible_iff hh hM).mpr (lowerEnv_step hh hM i)
  have hw' : RangeWellFormed l0 l1 hw mw :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, by rw [eh]; exact hh, by rw [em]; exact hM⟩
  exact ⟨hc, (rangeResult_spec l0 l1 hw mw).2.2.1.mpr ⟨hw', hc⟩⟩

/-- The words of an adjusted upper pair are `Compatible`, and `rangeResult` returns status 0, for
any data, feasible or not. -/
theorem upper_status (hh : 0 ≤ h) (hM : 0 ≤ M) {i : ℕ} {u0 u1 hw mw : UInt64}
    (hf : Fits u0 ∧ Fits u1 ∧ Fits hw ∧ Fits mw)
    (e0 : val u0 = upperEnv n h M b (i * h)) (e1 : val u1 = upperEnv n h M b ((i + 1 : ℕ) * h))
    (eh : val hw = h) (em : val mw = M) :
    Compatible u0 u1 hw mw ∧ (rangeResult u0 u1 hw mw).1 = 0 := by
  have hc : Compatible u0 u1 hw mw := by
    unfold Compatible
    rw [e0, e1, eh, em]
    exact (exists_admissible_iff hh hM).mpr (upperEnv_step hh hM i)
  have hw' : RangeWellFormed u0 u1 hw mw :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, by rw [eh]; exact hh, by rw [em]; exact hM⟩
  exact ⟨hc, (rangeResult_spec u0 u1 hw mw).2.2.1.mpr ⟨hw', hc⟩⟩

/-- The `lo` word of an adjusted lower pair, over `2^33`, is `lowerEnd` of the pair, for any
data. -/
theorem lower_value (hh : 0 ≤ h) (hM : 0 ≤ M) {i : ℕ} {l0 l1 hw mw : UInt64}
    (hf : Fits l0 ∧ Fits l1 ∧ Fits hw ∧ Fits mw)
    (e0 : val l0 = lowerEnv n h M a (i * h)) (e1 : val l1 = lowerEnv n h M a ((i + 1 : ℕ) * h))
    (eh : val hw = h) (em : val mw = M) :
    ((rangeResult l0 l1 hw mw).2.1.toInt64.toInt : ℝ) / 2 ^ 33 =
      lowerEnd (lowerEnv n h M a (i * h)) (lowerEnv n h M a ((i + 1 : ℕ) * h)) h M := by
  rw [((rangeResult_spec l0 l1 hw mw).2.2.2.2 (lower_status hh hM hf e0 e1 eh em).2).2.2.1,
    e0, e1, eh, em]

/-- The `hi` word of an adjusted upper pair, over `2^33`, is `upperEnd` of the pair, for any
data. -/
theorem upper_value (hh : 0 ≤ h) (hM : 0 ≤ M) {i : ℕ} {u0 u1 hw mw : UInt64}
    (hf : Fits u0 ∧ Fits u1 ∧ Fits hw ∧ Fits mw)
    (e0 : val u0 = upperEnv n h M b (i * h)) (e1 : val u1 = upperEnv n h M b ((i + 1 : ℕ) * h))
    (eh : val hw = h) (em : val mw = M) :
    ((rangeResult u0 u1 hw mw).2.2.toInt64.toInt : ℝ) / 2 ^ 33 =
      upperEnd (upperEnv n h M b (i * h)) (upperEnv n h M b ((i + 1 : ℕ) * h)) h M := by
  rw [((rangeResult_spec u0 u1 hw mw).2.2.2.2 (upper_status hh hM hf e0 e1 eh em).2).2.2.2.1,
    e0, e1, eh, em]

/-- Under the pair criterion, the `lo` word of the adjusted lower pair of cell `i`, over `2^33`,
is the least value on the cell. -/
theorem lower_result (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M) (hc : PairCompatible n h M a b)
    {i : ℕ} (hi : i < n) {l0 l1 hw mw : UInt64} (hf : Fits l0 ∧ Fits l1 ∧ Fits hw ∧ Fits mw)
    (e0 : val l0 = lowerEnv n h M a (i * h)) (e1 : val l1 = lowerEnv n h M a ((i + 1 : ℕ) * h))
    (eh : val hw = h) (em : val mw = M) :
    IsLeast (CellValues n h M a b i)
      (((rangeResult l0 l1 hw mw).2.1.toInt64.toInt : ℝ) / 2 ^ 33) := by
  rw [lower_value (grid_pos hnh).2.le hM hf e0 e1 eh em]
  exact (cell_sharp hnh hM hc hi).1

/-- Under the pair criterion, the `hi` word of the adjusted upper pair of cell `i`, over `2^33`,
is the greatest value on the cell. -/
theorem upper_result (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M) (hc : PairCompatible n h M a b)
    {i : ℕ} (hi : i < n) {u0 u1 hw mw : UInt64} (hf : Fits u0 ∧ Fits u1 ∧ Fits hw ∧ Fits mw)
    (e0 : val u0 = upperEnv n h M b (i * h)) (e1 : val u1 = upperEnv n h M b ((i + 1 : ℕ) * h))
    (eh : val hw = h) (em : val mw = M) :
    IsGreatest (CellValues n h M a b i)
      (((rangeResult u0 u1 hw mw).2.2.toInt64.toInt : ℝ) / 2 ^ 33) := by
  rw [upper_value (grid_pos hnh).2.le hM hf e0 e1 eh em]
  exact (cell_sharp hnh hM hc hi).2

/-- The bound criterion in words, for arrays of adjusted words read at natural indices: the nodal
test `val (lw i) ≤ val (uw i)` at every node, which is feasibility, and the cells' result words
against `r`.  No premise assumes feasibility. -/
theorem bound_iff_results (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M)
    {lw uw : ℕ → UInt64} {hw mw : UInt64}
    (hl : ∀ i : ℕ, i ≤ n → Fits (lw i) ∧ val (lw i) = lowerEnv n h M a (i * h))
    (hu : ∀ i : ℕ, i ≤ n → Fits (uw i) ∧ val (uw i) = upperEnv n h M b (i * h))
    (hh : Fits hw ∧ val hw = h) (hm : Fits mw ∧ val mw = M) (r : ℝ) :
    ((∀ i : ℕ, i ≤ n → val (lw i) ≤ val (uw i)) ∧
      ∀ i : ℕ, i < n →
        -r ≤ ((rangeResult (lw i) (lw (i + 1)) hw mw).2.1.toInt64.toInt : ℝ) / 2 ^ 33 ∧
        ((rangeResult (uw i) (uw (i + 1)) hw mw).2.2.toInt64.toInt : ℝ) / 2 ^ 33 ≤ r) ↔
    Feasible n h M a b ∧
      ∀ e, GridAdmissible n h M a b e → ∀ x ∈ Set.Icc (0 : ℝ) 1, |e x| ≤ r := by
  have h0 := (grid_pos hnh).2.le
  rw [← bound_iff hnh hM r, BoundCriterion, ← feasible_iff hnh hM, feasible_iff_nodes hnh hM]
  refine and_congr (forall_congr' fun i => forall_congr' fun hi => ?_)
    (forall_congr' fun i => forall_congr' fun hi => ?_)
  · rw [(hl i hi).2, (hu i hi).2]
  · rw [lower_value h0 hM ⟨(hl i hi.le).1, (hl (i + 1) hi).1, hh.1, hm.1⟩ (hl i hi.le).2
        (hl (i + 1) hi).2 hh.2 hm.2,
      upper_value h0 hM ⟨(hu i hi.le).1, (hu (i + 1) hi).1, hh.1, hm.1⟩ (hu i hi.le).2
        (hu (i + 1) hi).2 hh.2 hm.2]

#print axioms feasible_iff
#print axioms feasible_iff_nodes
#print axioms feasible_slope_zero
#print axioms lowerEnv_lipschitz
#print axioms upperEnv_lipschitz
#print axioms envelopes_admissible
#print axioms envelope_bounds
#print axioms point_sharp
#print axioms adjusted_compatible
#print axioms envelopes_attain
#print axioms cell_sharp
#print axioms cell_values_eq
#print axioms cell_values_empty
#print axioms bound_iff
#print axioms data_congr
#print axioms lower_status
#print axioms upper_status
#print axioms lower_result
#print axioms upper_result
#print axioms bound_iff_results

end Examples.ExactBounds.Grid
