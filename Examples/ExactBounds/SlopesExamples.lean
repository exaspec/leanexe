module

public import Examples.ExactBounds.GridExamples
public import Examples.ExactBounds.Slopes

@[expose] public section

/-!
This module checks the theorems of `Examples.ExactBounds.Slopes` on small data, where a reading at
node `i` is the interval `[a i, b i]`.  Each envelope value at a node follows from
`upperEnv_eq_of` or `lowerEnv_eq_of`, with a named node whose term reaches the value and every term
checked by `interval_cases` and `norm_num`, or from `lowerEnv_node_const` and
`upperEnv_node_const` of `Examples.ExactBounds.GridExamples` for constant data.  Each passing set
follows from `slopeInterval_iff`, `slopes_eq_singleton_iff`, `slopes_eq_Icc`, or the theorems of
emptiness.

The cases on one cell with `[0, 0]` and `[1, 1]` give `[1, 3]`, `{1}`, and the empty set for the
radii 2, 1, and 9/10.  They also show candidate ends near the true ends that the test rejects,
supplied slopes on both sides of the interval, the term of the index `n`, whose nodes bound points
beyond `x = 1`, and a value beyond `x = 1` at a passing slope.  `lower_side` takes `H` from a
cell's least value, and `empty_reading` has no feasible slope, so that no `L` meets the witnesses
at `L`.

The cases with `[-1, 1]` at both nodes give `[0, 2]` with no tight pair at 0, `{0}`, the
witnesses at `L = 0` and at a negative `H` on data with no passing slope, and a negative radius,
and `zero_radius` gives `{0}` for the radius 0.  `distant_least` and `distant_switch` take `L` from
nodes that are not adjacent, and in `distant_switch` the node whose term gives the upper envelope
at the cell's nodes changes between `L` and `H`.  In `binding_switch` the cell that fixes `H` is
not the one whose end lies nearest the radius at `L`, `diagonal_pair` shows that a diagonal pair at
equality does not fix `L`, and `node_maximum` reaches the radius at a node, where a reading's upper
end equals `r`.
-/

namespace Examples.ExactBounds.Grid

/-- `[0, 0]` at node 0 and `[1, 1]` at node 1, for both `a` and `b`. -/
noncomputable def stepAB : ℕ → ℝ := fun i => if i = 0 then 0 else 1

/-- `[0, 0]` at node 0 and `[-1, -1]` at node 1. -/
noncomputable def dropAB : ℕ → ℝ := fun i => if i = 0 then 0 else -1

/-- `[1, 0]`, an empty reading, at node 0 and `[0, 0]` at node 1. -/
noncomputable def badA : ℕ → ℝ := fun i => if i = 0 then 1 else 0
noncomputable def badB : ℕ → ℝ := fun _ => 0

/-- `[-1, 1]` at every node. -/
noncomputable def unitA : ℕ → ℝ := fun _ => -1
noncomputable def unitB : ℕ → ℝ := fun _ => 1

/-- `n = 2`: `[0, 0]`, `[-10, 10]`, `[2, 2]`. -/
noncomputable def farA : ℕ → ℝ := fun i => if i = 1 then -10 else if i = 2 then 2 else 0
noncomputable def farB : ℕ → ℝ := fun i => if i = 1 then 10 else if i = 2 then 2 else 0

/-- `n = 4`: `[1, 10]`, `[-10, 10]`, `[-10, 10]`, `[-10, 0]`, `[-2, -1]`. -/
noncomputable def swA : ℕ → ℝ := fun i => if i = 0 then 1 else if i = 4 then -2 else -10
noncomputable def swB : ℕ → ℝ := fun i => if i = 3 then 0 else if i = 4 then -1 else 10

/-- `[0, 0]` at node 0 and `[-5, 5]` at node 1. -/
noncomputable def diagA : ℕ → ℝ := fun i => if i = 0 then 0 else -5
noncomputable def diagB : ℕ → ℝ := fun i => if i = 0 then 0 else 5

/-- With `unitA`: `[-1, 2]` at node 0 and `[-1, 1]` at node 1. -/
noncomputable def nodeB : ℕ → ℝ := fun i => if i = 0 then 2 else 1

/-- `[0, 0]` at every node. -/
noncomputable def zeroAB : ℕ → ℝ := fun _ => 0

/-- `n = 2`: `[-2, -2]`, `[0, 2]`, `[1, 1]`. -/
noncomputable def bindA : ℕ → ℝ := fun i => if i = 0 then -2 else if i = 1 then 0 else 1
noncomputable def bindB : ℕ → ℝ := fun i => if i = 0 then -2 else if i = 1 then 2 else 1

/-- The upper envelope of `farB` at slope 4 at the nodes. -/
noncomputable def farU : ℕ → ℝ := fun k => if k = 0 then 0 else 2
/-- The lower envelope of `farA` at slope 4 at the nodes. -/
noncomputable def farL : ℕ → ℝ := fun k => if k = 2 then 2 else 0
/-- The upper envelope of `swB` at slope 8 at the nodes: 6, 4, 2, 0, -1. -/
noncomputable def swU : ℕ → ℝ := fun k => if k = 4 then -1 else 6 - 2 * (k : ℝ)
/-- The lower envelope of `swA` at slope 8 at the nodes: 1, -1, -3, -4, -2. -/
noncomputable def swL : ℕ → ℝ := fun k =>
  if k = 3 then -4 else if k = 4 then -2 else 1 - 2 * (k : ℝ)
/-- The upper envelope of `bindB` at slope 7 at the nodes: -2, 3/2, 1. -/
noncomputable def bindU : ℕ → ℝ := fun k => if k = 0 then -2 else if k = 1 then 3 / 2 else 1

attribute [local simp] stepAB dropAB badA badB unitA unitB farA farB swA swB diagA diagB nodeB
  bindA bindB zeroAB farU farL swU swL bindU

theorem one_cell : ((1 : ℕ) : ℝ) * 1 = 1 := by norm_num

/-- On one cell the bound criterion reads cell 0 only. -/
theorem bound_one_cell {M r : ℝ} {a b : ℕ → ℝ} :
    BoundCriterion 1 1 M a b r ↔ PairCompatible 1 1 M a b ∧
      -r ≤ lowerEnd (lowerEnv 1 1 M a ((0 : ℕ) * 1)) (lowerEnv 1 1 M a ((0 + 1 : ℕ) * 1)) 1 M ∧
      upperEnd (upperEnv 1 1 M b ((0 : ℕ) * 1)) (upperEnv 1 1 M b ((0 + 1 : ℕ) * 1)) 1 M ≤ r := by
  constructor
  · rintro ⟨hc, hb⟩
    exact ⟨hc, hb 0 Nat.one_pos⟩
  · rintro ⟨hc, hb⟩
    refine ⟨hc, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hb

/-- On one cell `CellAtRadius` reads cell 0 only. -/
theorem cellAtRadius_one_cell {M r : ℝ} {a b : ℕ → ℝ} :
    CellAtRadius 1 1 M a b r ↔
      upperEnd (upperEnv 1 1 M b ((0 : ℕ) * 1)) (upperEnv 1 1 M b ((0 + 1 : ℕ) * 1)) 1 M = r ∨
        lowerEnd (lowerEnv 1 1 M a ((0 : ℕ) * 1)) (lowerEnv 1 1 M a ((0 + 1 : ℕ) * 1)) 1 M =
          -r := by
  constructor
  · rintro ⟨i, hi, hc⟩
    obtain rfl : i = 0 := by omega
    exact hc
  · exact fun hc => ⟨0, Nat.one_pos, hc⟩

/-! ## One cell with `[0, 0]` and `[1, 1]` -/

theorem step_least : LeastSlope 1 1 stepAB stepAB 1 :=
  ⟨zero_le_one, fun i hi j hj => by interval_cases i <;> interval_cases j <;> norm_num,
    Or.inr ⟨1, le_rfl, 0, zero_le_one, one_ne_zero, by norm_num⟩⟩

theorem step_values {M : ℝ} (hM : 1 ≤ M) :
    upperEnv 1 1 M stepAB ((0 : ℕ) * 1) = 0 ∧ upperEnv 1 1 M stepAB ((0 + 1 : ℕ) * 1) = 1 ∧
      lowerEnv 1 1 M stepAB ((0 : ℕ) * 1) = 0 ∧ lowerEnv 1 1 M stepAB ((0 + 1 : ℕ) * 1) = 1 := by
  refine ⟨upperEnv_eq_of (k := 0) (fun j hj => ?_) zero_le_one (by norm_num),
    upperEnv_eq_of (k := 1) (fun j hj => ?_) le_rfl (by norm_num),
    lowerEnv_eq_of (k := 0) (fun j hj => ?_) zero_le_one (by norm_num),
    lowerEnv_eq_of (k := 1) (fun j hj => ?_) le_rfl (by norm_num)⟩ <;>
    interval_cases j <;> norm_num <;> linarith

theorem step_ends {M : ℝ} (hM : 1 ≤ M) :
    upperEnd (upperEnv 1 1 M stepAB ((0 : ℕ) * 1)) (upperEnv 1 1 M stepAB ((0 + 1 : ℕ) * 1)) 1 M =
        (1 + M) / 2 ∧
      lowerEnd (lowerEnv 1 1 M stepAB ((0 : ℕ) * 1)) (lowerEnv 1 1 M stepAB ((0 + 1 : ℕ) * 1))
        1 M = (1 - M) / 2 := by
  obtain ⟨u0, u1, l0, l1⟩ := step_values hM
  rw [u0, u1, l0, l1]
  constructor <;> simp only [upperEnd, lowerEnd] <;> ring

theorem step_bound {M r : ℝ} (hM : 1 ≤ M) :
    BoundCriterion 1 1 M stepAB stepAB r ↔ -r ≤ (1 - M) / 2 ∧ (1 + M) / 2 ≤ r := by
  rw [bound_one_cell, (step_ends hM).1, (step_ends hM).2]
  exact ⟨fun hb => hb.2, fun hb => ⟨pairCompatible_mono step_least.2.1 hM, hb⟩⟩

theorem step_radius {M r : ℝ} (hM : 1 ≤ M) :
    CellAtRadius 1 1 M stepAB stepAB r ↔ (1 + M) / 2 = r ∨ (1 - M) / 2 = -r := by
  rw [cellAtRadius_one_cell, (step_ends hM).1, (step_ends hM).2]

theorem step_interval : SlopeInterval 1 1 stepAB stepAB 2 1 3 :=
  ⟨step_least, by norm_num, (step_bound (by norm_num)).mpr ⟨by norm_num, by norm_num⟩,
    (step_radius (by norm_num)).mpr (Or.inl (by norm_num))⟩

theorem step_slopes : PassingSlopes 1 1 stepAB stepAB 2 = Set.Icc 1 3 :=
  ((slopeInterval_iff one_cell).mp step_interval).2

/-- `r = 2`: the passing slopes are `[1, 3]`.  `L = 1` comes from the pair `(1, 0)`, and `H = 3`
from the greatest value 2 of cell 0. -/
theorem one_cell_interval :
    SlopeInterval 1 1 stepAB stepAB 2 1 3 ∧ PassingSlopes 1 1 stepAB stepAB 2 = Set.Icc 1 3 :=
  ⟨step_interval, step_slopes⟩

/-- `r = 1`: the passing slopes are `{1}`. -/
theorem one_cell_singleton :
    SlopeInterval 1 1 stepAB stepAB 1 1 1 ∧ PassingSlopes 1 1 stepAB stepAB 1 = {1} := by
  have ht : SlopeInterval 1 1 stepAB stepAB 1 1 1 :=
    ⟨step_least, le_rfl, (step_bound le_rfl).mpr ⟨by norm_num, by norm_num⟩,
      (step_radius le_rfl).mpr (Or.inl (by norm_num))⟩
  exact ⟨ht, (slopes_eq_singleton_iff one_cell).mpr ht⟩

/-- `r = 9/10`: every slope from 1 on is feasible, and none passes. -/
theorem one_cell_empty :
    LeastSlope 1 1 stepAB stepAB 1 ∧ ¬BoundCriterion 1 1 1 stepAB stepAB (9 / 10) ∧
      PassingSlopes 1 1 stepAB stepAB (9 / 10) = ∅ ∧
      ∀ M : ℝ, 1 ≤ M → Feasible 1 1 M stepAB stepAB := by
  have hb : ¬BoundCriterion 1 1 1 stepAB stepAB (9 / 10) :=
    (not_boundCriterion_iff step_least.2.1).mpr
      ⟨0, Nat.one_pos, Or.inl (by rw [(step_ends le_rfl).1]; norm_num)⟩
  exact ⟨step_least, hb, slopes_eq_empty_of_least one_cell step_least hb, fun M hM =>
    (feasible_iff one_cell (by linarith)).mpr (pairCompatible_mono step_least.2.1 hM)⟩

/-- `r = 2`, with the passing slopes `[1, 3]`.  At the supplied slope 1/2, below `L`, no function
is admissible, so the radius clause holds even for `r = -1`, and 1/2 fails while 1 passes.  At the
supplied slope 4, above `H`, the upper envelope is admissible, reaches `5/2` at `x = 5/8`, has no
Lipschitz bound 3, and 4 fails, although every reading lies in `[-2, 2]`. -/
theorem one_cell_sides :
    ¬Feasible 1 1 (1 / 2) stepAB stepAB ∧
      (∀ e, GridAdmissible 1 1 (1 / 2) stepAB stepAB e → ∀ x ∈ Set.Icc (0 : ℝ) 1, |e x| ≤ -1) ∧
      (1 / 2 : ℝ) ∉ PassingSlopes 1 1 stepAB stepAB 2 ∧
      (1 : ℝ) ∈ PassingSlopes 1 1 stepAB stepAB 2 ∧
      GridAdmissible 1 1 4 stepAB stepAB (upperEnv 1 1 4 stepAB) ∧
      upperEnv 1 1 4 stepAB (5 / 8) = 5 / 2 ∧
      ¬GridAdmissible 1 1 3 stepAB stepAB (upperEnv 1 1 4 stepAB) ∧
      (4 : ℝ) ∉ PassingSlopes 1 1 stepAB stepAB 2 := by
  have hnf := (below_least one_cell step_least (M := 1 / 2) (by norm_num) (by norm_num)).1
  have h58 : upperEnv 1 1 4 stepAB (5 / 8) = 5 / 2 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  have h0 : upperEnv 1 1 4 stepAB 0 = 0 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  refine ⟨hnf, fun e he => absurd ⟨e, he⟩ hnf, ?_, ?_,
    (envelopes_admissible (by norm_num) (pairCompatible_mono step_least.2.1 (by norm_num))).2,
    h58, fun hadm => ?_, ?_⟩
  · rw [step_slopes, Set.mem_Icc]
    norm_num
  · rw [step_slopes]
    exact ⟨le_rfl, by norm_num⟩
  · have := hadm.2 (5 / 8) ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
    rw [h58, h0] at this
    norm_num at this
  · rw [step_slopes, Set.mem_Icc]
    norm_num

/-- Near ends for `r = 2`: `5/2` meets the bound criterion with no cell at the radius, `7/2` fails
it, `1/2` fails the pair criterion, and `3/2` meets it with no pair at equality. -/
theorem near_ends :
    BoundCriterion 1 1 (5 / 2) stepAB stepAB 2 ∧ ¬CellAtRadius 1 1 (5 / 2) stepAB stepAB 2 ∧
      ¬BoundCriterion 1 1 (7 / 2) stepAB stepAB 2 ∧
      ¬PairCompatible 1 1 (1 / 2) stepAB stepAB ∧
      PairCompatible 1 1 (3 / 2) stepAB stepAB ∧ ¬LeastSlope 1 1 stepAB stepAB (3 / 2) := by
  refine ⟨(step_bound (by norm_num)).mpr ⟨by norm_num, by norm_num⟩, ?_, ?_,
    fun hc => ?_, pairCompatible_mono step_least.2.1 (by norm_num), ?_⟩
  · rw [step_radius (by norm_num)]
    norm_num
  · rw [step_bound (by norm_num)]
    norm_num
  · have := hc 1 le_rfl 0 zero_le_one
    norm_num at this
  · rintro ⟨-, -, h0 | ⟨i, hi, j, hj, hij, he⟩⟩
    · norm_num at h0
    · interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | norm_num at he

/-- `r = 2` at slope 1: the term of the index `i = n = 1`, whose nodes 1 and 2 bound points
beyond `x = 1`, reaches 2, and the test, which reads the cells `i < n`, rejects `H = 1`. -/
theorem cell_beyond_grid :
    upperEnd (upperEnv 1 1 1 stepAB ((1 : ℕ) * 1)) (upperEnv 1 1 1 stepAB ((1 + 1 : ℕ) * 1)) 1 1 =
        2 ∧
      ¬SlopeInterval 1 1 stepAB stepAB 2 1 1 := by
  have h1 : upperEnv 1 1 1 stepAB ((1 : ℕ) * 1) = 1 :=
    upperEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num)
  have h2 : upperEnv 1 1 1 stepAB ((1 + 1 : ℕ) * 1) = 2 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  refine ⟨by rw [h1, h2]; norm_num [upperEnd], fun ht => ?_⟩
  have hc := (step_radius le_rfl).mp ht.2.2.2
  norm_num at hc

/-- `r = 2` at slope 2, which passes: the upper envelope is admissible and equals 3 at `x = 2`,
outside `[0, 1]`, where the radius makes no claim. -/
theorem outside_unit :
    (2 : ℝ) ∈ PassingSlopes 1 1 stepAB stepAB 2 ∧
      GridAdmissible 1 1 2 stepAB stepAB (upperEnv 1 1 2 stepAB) ∧
      upperEnv 1 1 2 stepAB 2 = 3 := by
  refine ⟨?_, (envelopes_admissible (by norm_num)
    (pairCompatible_mono step_least.2.1 (by norm_num))).2,
    upperEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num)⟩
  rw [step_slopes]
  exact ⟨by norm_num, by norm_num⟩

/-! ## One cell with `[0, 0]` and `[-1, -1]` -/

theorem drop_least : LeastSlope 1 1 dropAB dropAB 1 :=
  ⟨zero_le_one, fun i hi j hj => by interval_cases i <;> interval_cases j <;> norm_num,
    Or.inr ⟨0, zero_le_one, 1, le_rfl, zero_ne_one, by norm_num⟩⟩

theorem drop_values {M : ℝ} (hM : 1 ≤ M) :
    upperEnv 1 1 M dropAB ((0 : ℕ) * 1) = 0 ∧ upperEnv 1 1 M dropAB ((0 + 1 : ℕ) * 1) = -1 ∧
      lowerEnv 1 1 M dropAB ((0 : ℕ) * 1) = 0 ∧ lowerEnv 1 1 M dropAB ((0 + 1 : ℕ) * 1) = -1 := by
  refine ⟨upperEnv_eq_of (k := 0) (fun j hj => ?_) zero_le_one (by norm_num),
    upperEnv_eq_of (k := 1) (fun j hj => ?_) le_rfl (by norm_num),
    lowerEnv_eq_of (k := 0) (fun j hj => ?_) zero_le_one (by norm_num),
    lowerEnv_eq_of (k := 1) (fun j hj => ?_) le_rfl (by norm_num)⟩ <;>
    interval_cases j <;> norm_num <;> linarith

/-- `r = 2`: `[1, 3]`, with `H` from the least value -2 of cell 0; the greatest value there is 1. -/
theorem lower_side :
    SlopeInterval 1 1 dropAB dropAB 2 1 3 ∧ PassingSlopes 1 1 dropAB dropAB 2 = Set.Icc 1 3 ∧
      lowerEnd (lowerEnv 1 1 3 dropAB ((0 : ℕ) * 1)) (lowerEnv 1 1 3 dropAB ((0 + 1 : ℕ) * 1)) 1 3 =
        -2 ∧
      upperEnd (upperEnv 1 1 3 dropAB ((0 : ℕ) * 1)) (upperEnv 1 1 3 dropAB ((0 + 1 : ℕ) * 1)) 1 3 =
        1 := by
  obtain ⟨u0, u1, l0, l1⟩ := drop_values (M := 3) (by norm_num)
  have hlo : lowerEnd (lowerEnv 1 1 3 dropAB ((0 : ℕ) * 1))
      (lowerEnv 1 1 3 dropAB ((0 + 1 : ℕ) * 1)) 1 3 = -2 := by
    rw [l0, l1]
    norm_num [lowerEnd]
  have hhi : upperEnd (upperEnv 1 1 3 dropAB ((0 : ℕ) * 1))
      (upperEnv 1 1 3 dropAB ((0 + 1 : ℕ) * 1)) 1 3 = 1 := by
    rw [u0, u1]
    norm_num [upperEnd]
  have ht : SlopeInterval 1 1 dropAB dropAB 2 1 3 :=
    ⟨drop_least, by norm_num, bound_one_cell.mpr ⟨pairCompatible_mono drop_least.2.1 (by norm_num),
      by rw [hlo], by rw [hhi]; norm_num⟩, cellAtRadius_one_cell.mpr (Or.inr hlo)⟩
  exact ⟨ht, ((slopeInterval_iff one_cell).mp ht).2, hlo, hhi⟩

/-! ## An empty reading -/

/-- An empty reading: no slope is feasible, and no `L` meets the witnesses at `L`. -/
theorem empty_reading :
    PassingSlopes 1 1 badA badB 5 = ∅ ∧ (∀ M : ℝ, ¬Feasible 1 1 M badA badB) ∧
      ∀ L : ℝ, ¬LeastSlope 1 1 badA badB L :=
  ⟨slopes_eq_empty_of_reading one_cell (i := 0) zero_le_one (by norm_num),
    infeasible_of_reading one_cell (i := 0) zero_le_one (by norm_num),
    fun _ hL => by
      have := hL.2.1 0 zero_le_one 0 zero_le_one
      norm_num at this⟩

/-! ## One cell with `[-1, 1]` at both nodes -/

theorem unit_least : LeastSlope 1 1 unitA unitB 0 :=
  ⟨le_rfl, fun i hi j hj => by norm_num, Or.inl rfl⟩

theorem unit_values {M : ℝ} (hM : 0 ≤ M) :
    upperEnv 1 1 M unitB ((0 : ℕ) * 1) = 1 ∧ upperEnv 1 1 M unitB ((0 + 1 : ℕ) * 1) = 1 ∧
      lowerEnv 1 1 M unitA ((0 : ℕ) * 1) = -1 ∧ lowerEnv 1 1 M unitA ((0 + 1 : ℕ) * 1) = -1 :=
  ⟨upperEnv_node_const hM (fun _ => rfl) zero_le_one, upperEnv_node_const hM (fun _ => rfl) le_rfl,
    lowerEnv_node_const hM (fun _ => rfl) zero_le_one,
    lowerEnv_node_const hM (fun _ => rfl) le_rfl⟩

theorem unit_ends {M : ℝ} (hM : 0 ≤ M) :
    upperEnd (upperEnv 1 1 M unitB ((0 : ℕ) * 1)) (upperEnv 1 1 M unitB ((0 + 1 : ℕ) * 1)) 1 M =
        (2 + M) / 2 ∧
      lowerEnd (lowerEnv 1 1 M unitA ((0 : ℕ) * 1)) (lowerEnv 1 1 M unitA ((0 + 1 : ℕ) * 1))
        1 M = (-2 - M) / 2 := by
  obtain ⟨u0, u1, l0, l1⟩ := unit_values hM
  rw [u0, u1, l0, l1]
  constructor <;> simp only [upperEnd, lowerEnd] <;> ring

theorem unit_bound {M r : ℝ} (hM : 0 ≤ M) :
    BoundCriterion 1 1 M unitA unitB r ↔ -r ≤ (-2 - M) / 2 ∧ (2 + M) / 2 ≤ r := by
  rw [bound_one_cell, (unit_ends hM).1, (unit_ends hM).2]
  exact ⟨fun hb => hb.2, fun hb => ⟨pairCompatible_mono unit_least.2.1 hM, hb⟩⟩

theorem unit_radius {M r : ℝ} (hM : 0 ≤ M) :
    CellAtRadius 1 1 M unitA unitB r ↔ (2 + M) / 2 = r ∨ (-2 - M) / 2 = -r := by
  rw [cellAtRadius_one_cell, (unit_ends hM).1, (unit_ends hM).2]

/-- `r = 2`: `[0, 2]`, where no pair constraint holds with equality at 0.  At the slope -2 the
pair criterion holds and the pair `(0, 1)` is tight, and only `0 ≤ L` excludes -2. -/
theorem zero_slope_interval :
    SlopeInterval 1 1 unitA unitB 2 0 2 ∧ PassingSlopes 1 1 unitA unitB 2 = Set.Icc 0 2 ∧
      (∀ i j : ℕ, unitA i ≠ unitB j + 0 * |(i : ℝ) * 1 - (j : ℝ) * 1|) ∧
      PairCompatible 1 1 (-2) unitA unitB ∧
      unitA 0 = unitB 1 + (-2) * |((0 : ℕ) : ℝ) * 1 - ((1 : ℕ) : ℝ) * 1| ∧
      ¬LeastSlope 1 1 unitA unitB (-2) := by
  have ht : SlopeInterval 1 1 unitA unitB 2 0 2 :=
    ⟨unit_least, by norm_num, (unit_bound (by norm_num)).mpr ⟨by norm_num, by norm_num⟩,
      (unit_radius (by norm_num)).mpr (Or.inl (by norm_num))⟩
  refine ⟨ht, ((slopeInterval_iff one_cell).mp ht).2, fun i j => by norm_num,
    fun i hi j hj => by interval_cases i <;> interval_cases j <;> norm_num, by norm_num,
    fun hL => ?_⟩
  have := hL.1
  norm_num at this

/-- `r = 1`: `{0}`. -/
theorem zero_slope_singleton : PassingSlopes 1 1 unitA unitB 1 = {0} :=
  (slopes_eq_singleton_iff one_cell).mpr
    ⟨unit_least, le_rfl, (unit_bound le_rfl).mpr ⟨by norm_num, by norm_num⟩,
      (unit_radius le_rfl).mpr (Or.inl (by norm_num))⟩

/-- `r = 1/2`: the witnesses at `L = 0` and at `H = -1/3` hold, where the cell's `upperEnd` is
`1/2` and its `lowerEnd` is `-1/2`, although no function is admissible at a negative slope.  The
passing set is `Set.Icc 0 (-1/3)`, an empty interval, and the test, which requires `L ≤ H`, fails.
The bound criterion fails at 0, so `slopes_eq_empty_of_least` gives the empty set as well. -/
theorem negative_end :
    LeastSlope 1 1 unitA unitB 0 ∧ BoundCriterion 1 1 (-1 / 3) unitA unitB (1 / 2) ∧
      CellAtRadius 1 1 (-1 / 3) unitA unitB (1 / 2) ∧
      PassingSlopes 1 1 unitA unitB (1 / 2) = Set.Icc 0 (-1 / 3) ∧
      ¬SlopeInterval 1 1 unitA unitB (1 / 2) 0 (-1 / 3) ∧
      ¬BoundCriterion 1 1 0 unitA unitB (1 / 2) ∧ PassingSlopes 1 1 unitA unitB (1 / 2) = ∅ := by
  have u0 : upperEnv 1 1 (-1 / 3) unitB ((0 : ℕ) * 1) = 2 / 3 :=
    upperEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num)
  have u1 : upperEnv 1 1 (-1 / 3) unitB ((0 + 1 : ℕ) * 1) = 2 / 3 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  have l0 : lowerEnv 1 1 (-1 / 3) unitA ((0 : ℕ) * 1) = -2 / 3 :=
    lowerEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num)
  have l1 : lowerEnv 1 1 (-1 / 3) unitA ((0 + 1 : ℕ) * 1) = -2 / 3 :=
    lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  have hH : BoundCriterion 1 1 (-1 / 3) unitA unitB (1 / 2) :=
    bound_one_cell.mpr ⟨fun i hi j hj => by interval_cases i <;> interval_cases j <;> norm_num,
      by rw [l0, l1]; norm_num [lowerEnd], by rw [u0, u1]; norm_num [upperEnd]⟩
  have hc : CellAtRadius 1 1 (-1 / 3) unitA unitB (1 / 2) :=
    cellAtRadius_one_cell.mpr (Or.inl (by rw [u0, u1]; norm_num [upperEnd]))
  have hb : ¬BoundCriterion 1 1 0 unitA unitB (1 / 2) := by
    rw [unit_bound le_rfl]
    norm_num
  exact ⟨unit_least, hH, hc, slopes_eq_Icc one_cell unit_least hH hc,
    fun ht => by
      have := ht.2.1
      norm_num at this, hb, slopes_eq_empty_of_least one_cell unit_least hb⟩

/-- A negative radius: no slope passes. -/
theorem negative_radius : PassingSlopes 1 1 unitA unitB (-1) = ∅ :=
  slopes_eq_empty_of_least one_cell unit_least (by rw [unit_bound le_rfl]; norm_num)

/-- `[0, 0]` at both nodes and the radius 0: the test holds with `L = H = 0`, and the passing slopes
are `{0}`. -/
theorem zero_radius :
    SlopeInterval 1 1 zeroAB zeroAB 0 0 0 ∧ PassingSlopes 1 1 zeroAB zeroAB 0 = {0} := by
  have hL : LeastSlope 1 1 zeroAB zeroAB 0 :=
    ⟨le_rfl, fun i hi j hj => by norm_num, Or.inl rfl⟩
  have u0 : upperEnv 1 1 0 zeroAB ((0 : ℕ) * 1) = 0 :=
    upperEnv_node_const le_rfl (fun _ => rfl) zero_le_one
  have u1 : upperEnv 1 1 0 zeroAB ((0 + 1 : ℕ) * 1) = 0 :=
    upperEnv_node_const le_rfl (fun _ => rfl) le_rfl
  have l0 : lowerEnv 1 1 0 zeroAB ((0 : ℕ) * 1) = 0 :=
    lowerEnv_node_const le_rfl (fun _ => rfl) zero_le_one
  have l1 : lowerEnv 1 1 0 zeroAB ((0 + 1 : ℕ) * 1) = 0 :=
    lowerEnv_node_const le_rfl (fun _ => rfl) le_rfl
  have ht : SlopeInterval 1 1 zeroAB zeroAB 0 0 0 :=
    ⟨hL, le_rfl, bound_one_cell.mpr ⟨hL.2.1, by rw [l0, l1]; norm_num [lowerEnd],
      by rw [u0, u1]; norm_num [upperEnd]⟩,
      cellAtRadius_one_cell.mpr (Or.inl (by rw [u0, u1]; norm_num [upperEnd]))⟩
  exact ⟨ht, (slopes_eq_singleton_iff one_cell).mpr ht⟩

/-! ## Distant nodes -/

theorem far_least : LeastSlope 2 (1 / 2) farA farB 2 :=
  ⟨zero_le_two, fun i hi j hj => by interval_cases i <;> interval_cases j <;> norm_num,
    Or.inr ⟨2, le_rfl, 0, zero_le_two, two_ne_zero, by norm_num⟩⟩

theorem far_values {k : ℕ} (hk : k ≤ 2) :
    upperEnv 2 (1 / 2) 4 farB ((k : ℝ) * (1 / 2)) = farU k ∧
      lowerEnv 2 (1 / 2) 4 farA ((k : ℝ) * (1 / 2)) = farL k := by
  interval_cases k
  · exact ⟨upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
      (by norm_num),
      lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
        (by norm_num)⟩
  · exact ⟨upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
      (by norm_num),
      lowerEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num) le_rfl
        (by norm_num)⟩
  · exact ⟨upperEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num) le_rfl
      (by norm_num),
      lowerEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num) le_rfl
        (by norm_num)⟩

theorem far_interval : SlopeInterval 2 (1 / 2) farA farB 3 2 4 := by
  refine ⟨far_least, by norm_num, ⟨pairCompatible_mono far_least.2.1 (by norm_num),
    fun i hi => ?_⟩, ⟨1, by norm_num, Or.inl ?_⟩⟩
  · rw [(far_values hi.le).1, (far_values (k := i + 1) hi).1, (far_values hi.le).2,
      (far_values (k := i + 1) hi).2]
    interval_cases i <;> norm_num [lowerEnd, upperEnd]
  · rw [(far_values (k := 1) (by norm_num)).1, (far_values (k := 1 + 1) (by norm_num)).1]
    norm_num [upperEnd]

/-- `r = 3`: `[2, 4]`, with `L = 2` from the pair `(2, 0)` of nodes two cells apart.  Every node
and every adjacent pair meets its constraint at slope 0, 0 does not pass, and 0 does not meet the
witnesses at `L`.  The reading `[-10, 10]` at node 1 reaches beyond `[-3, 3]` while the slopes of
`[2, 4]` pass. -/
theorem distant_least :
    SlopeInterval 2 (1 / 2) farA farB 3 2 4 ∧ PassingSlopes 2 (1 / 2) farA farB 3 = Set.Icc 2 4 ∧
      farA 2 = farB 0 + 2 * |((2 : ℕ) : ℝ) * (1 / 2) - ((0 : ℕ) : ℝ) * (1 / 2)| ∧
      (∀ i : ℕ, i ≤ 2 → farA i ≤ farB i) ∧
      (∀ i : ℕ, i < 2 → farA i ≤ farB (i + 1) ∧ farA (i + 1) ≤ farB i) ∧
      (0 : ℝ) ∉ PassingSlopes 2 (1 / 2) farA farB 3 ∧ ¬LeastSlope 2 (1 / 2) farA farB 0 := by
  have hS := ((slopeInterval_iff grid_two).mp far_interval).2
  refine ⟨far_interval, hS, by norm_num, fun i hi => by interval_cases i <;> norm_num,
    fun i hi => by interval_cases i <;> norm_num, by rw [hS, Set.mem_Icc]; norm_num,
    fun hL => ?_⟩
  have := hL.2.1 2 le_rfl 0 zero_le_two
  norm_num at this

theorem sw_least : LeastSlope 4 (1 / 4) swA swB 2 :=
  ⟨zero_le_two, fun i hi j hj => by interval_cases i <;> interval_cases j <;> norm_num,
    Or.inr ⟨0, by norm_num, 4, le_rfl, by norm_num, by norm_num⟩⟩

theorem sw_values {k : ℕ} (hk : k ≤ 4) :
    upperEnv 4 (1 / 4) 8 swB ((k : ℝ) * (1 / 4)) = swU k ∧
      lowerEnv 4 (1 / 4) 8 swA ((k : ℝ) * (1 / 4)) = swL k := by
  interval_cases k
  · exact ⟨upperEnv_eq_of (k := 3) (fun j hj => by interval_cases j <;> norm_num) (by norm_num)
      (by norm_num),
      lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) (by norm_num)
        (by norm_num)⟩
  · exact ⟨upperEnv_eq_of (k := 3) (fun j hj => by interval_cases j <;> norm_num) (by norm_num)
      (by norm_num),
      lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) (by norm_num)
        (by norm_num)⟩
  · exact ⟨upperEnv_eq_of (k := 3) (fun j hj => by interval_cases j <;> norm_num) (by norm_num)
      (by norm_num),
      lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) (by norm_num)
        (by norm_num)⟩
  · exact ⟨upperEnv_eq_of (k := 3) (fun j hj => by interval_cases j <;> norm_num) (by norm_num)
      (by norm_num),
      lowerEnv_eq_of (k := 4) (fun j hj => by interval_cases j <;> norm_num) le_rfl
        (by norm_num)⟩
  · exact ⟨upperEnv_eq_of (k := 4) (fun j hj => by interval_cases j <;> norm_num) le_rfl
      (by norm_num),
      lowerEnv_eq_of (k := 4) (fun j hj => by interval_cases j <;> norm_num) le_rfl
        (by norm_num)⟩

theorem sw_interval : SlopeInterval 4 (1 / 4) swA swB 6 2 8 := by
  refine ⟨sw_least, by norm_num, ⟨pairCompatible_mono sw_least.2.1 (by norm_num),
    fun i hi => ?_⟩, ⟨0, by norm_num, Or.inl ?_⟩⟩
  · rw [(sw_values hi.le).1, (sw_values (k := i + 1) hi).1, (sw_values hi.le).2,
      (sw_values (k := i + 1) hi).2]
    interval_cases i <;> norm_num [lowerEnd, upperEnd]
  · rw [(sw_values (k := 0) (by norm_num)).1, (sw_values (k := 0 + 1) (by norm_num)).1]
    norm_num [upperEnd]

/-- `r = 6`: `[2, 8]`, with `L = 2` from the pair `(0, 4)` and `H = 8` from the greatest value 6 of
cell 0.  At slope 8 the upper envelope's values at the cell's nodes, 6 and 4, are the terms of node
3, two cells away, and at slope 2 they are the terms of node 4.  `upperEnd` of node 4's terms at
the cell's nodes reaches 6 at slope 7, and `[2, 7]` is not the passing set. -/
theorem distant_switch :
    SlopeInterval 4 (1 / 4) swA swB 6 2 8 ∧ PassingSlopes 4 (1 / 4) swA swB 6 = Set.Icc 2 8 ∧
      upperEnv 4 (1 / 4) 8 swB ((0 : ℕ) * (1 / 4)) = 6 ∧
      upperEnv 4 (1 / 4) 8 swB ((0 + 1 : ℕ) * (1 / 4)) = 4 ∧
      swB 3 + 8 * |((0 : ℕ) : ℝ) * (1 / 4) - ((3 : ℕ) : ℝ) * (1 / 4)| = 6 ∧
      swB 3 + 8 * |((0 + 1 : ℕ) : ℝ) * (1 / 4) - ((3 : ℕ) : ℝ) * (1 / 4)| = 4 ∧
      upperEnv 4 (1 / 4) 2 swB ((0 : ℕ) * (1 / 4)) = 1 ∧
      upperEnv 4 (1 / 4) 2 swB ((0 + 1 : ℕ) * (1 / 4)) = 1 / 2 ∧
      swB 4 + 2 * |((0 : ℕ) : ℝ) * (1 / 4) - ((4 : ℕ) : ℝ) * (1 / 4)| = 1 ∧
      swB 4 + 2 * |((0 + 1 : ℕ) : ℝ) * (1 / 4) - ((4 : ℕ) : ℝ) * (1 / 4)| = 1 / 2 ∧
      upperEnd (swB 4 + 7 * |((0 : ℕ) : ℝ) * (1 / 4) - ((4 : ℕ) : ℝ) * (1 / 4)|)
        (swB 4 + 7 * |((0 + 1 : ℕ) : ℝ) * (1 / 4) - ((4 : ℕ) : ℝ) * (1 / 4)|) (1 / 4) 7 = 6 ∧
      PassingSlopes 4 (1 / 4) swA swB 6 ≠ Set.Icc 2 7 := by
  have hS := ((slopeInterval_iff grid_four).mp sw_interval).2
  have u0 := (sw_values (k := 0) (by norm_num)).1
  have u1 := (sw_values (k := 0 + 1) (by norm_num)).1
  refine ⟨sw_interval, hS, by rw [u0]; norm_num, by rw [u1]; norm_num, by norm_num, by norm_num,
    upperEnv_eq_of (k := 4) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num),
    upperEnv_eq_of (k := 4) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num),
    by norm_num, by norm_num, by norm_num [upperEnd], fun h7 => ?_⟩
  have h8 : (8 : ℝ) ∈ PassingSlopes 4 (1 / 4) swA swB 6 := by
    rw [hS]
    exact ⟨by norm_num, le_rfl⟩
  rw [h7, Set.mem_Icc] at h8
  norm_num at h8

/-! ## A change of the binding cell -/

theorem bind_least : LeastSlope 2 (1 / 2) bindA bindB 4 :=
  ⟨by norm_num, fun i hi j hj => by interval_cases i <;> interval_cases j <;> norm_num,
    Or.inr ⟨1, by norm_num, 0, zero_le_two, one_ne_zero, by norm_num⟩⟩

theorem bind_values {k : ℕ} (hk : k ≤ 2) :
    upperEnv 2 (1 / 2) 7 bindB ((k : ℝ) * (1 / 2)) = bindU k ∧
      lowerEnv 2 (1 / 2) 7 bindA ((k : ℝ) * (1 / 2)) = bindA k := by
  interval_cases k
  · exact ⟨upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
      (by norm_num),
      lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
        (by norm_num)⟩
  · exact ⟨upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
      (by norm_num),
      lowerEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) one_le_two
        (by norm_num)⟩
  · exact ⟨upperEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num) le_rfl
      (by norm_num),
      lowerEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num) le_rfl
        (by norm_num)⟩

theorem bind_interval : SlopeInterval 2 (1 / 2) bindA bindB 3 4 7 := by
  refine ⟨bind_least, by norm_num, ⟨pairCompatible_mono bind_least.2.1 (by norm_num),
    fun i hi => ?_⟩, ⟨1, by norm_num, Or.inl ?_⟩⟩
  · rw [(bind_values hi.le).1, (bind_values (k := i + 1) hi).1, (bind_values hi.le).2,
      (bind_values (k := i + 1) hi).2]
    interval_cases i <;> norm_num [lowerEnd, upperEnd]
  · rw [(bind_values (k := 1) (by norm_num)).1, (bind_values (k := 1 + 1) (by norm_num)).1]
    norm_num [upperEnd]

/-- `r = 3`, readings `[-2, -2]`, `[0, 2]`, `[1, 1]`: `[4, 7]`.  At 4 the cells' ends are -2 and 0
on cell 0 and -1/2 and 3/2 on cell 1, so cell 0's least value lies nearest the radius.  At 7 cell 1's
greatest value is 3 and cell 0's least value is -11/4, which reaches -3 at 8.  At 8 `CellAtRadius`
holds through cell 0 while cell 1's greatest value is 7/2, so the test rejects the ends 4 and 8. -/
theorem binding_switch :
    SlopeInterval 2 (1 / 2) bindA bindB 3 4 7 ∧
      PassingSlopes 2 (1 / 2) bindA bindB 3 = Set.Icc 4 7 ∧
      lowerEnd (lowerEnv 2 (1 / 2) 4 bindA ((0 : ℕ) * (1 / 2)))
        (lowerEnv 2 (1 / 2) 4 bindA ((0 + 1 : ℕ) * (1 / 2))) (1 / 2) 4 = -2 ∧
      upperEnd (upperEnv 2 (1 / 2) 4 bindB ((0 : ℕ) * (1 / 2)))
        (upperEnv 2 (1 / 2) 4 bindB ((0 + 1 : ℕ) * (1 / 2))) (1 / 2) 4 = 0 ∧
      lowerEnd (lowerEnv 2 (1 / 2) 4 bindA ((1 : ℕ) * (1 / 2)))
        (lowerEnv 2 (1 / 2) 4 bindA ((1 + 1 : ℕ) * (1 / 2))) (1 / 2) 4 = -1 / 2 ∧
      upperEnd (upperEnv 2 (1 / 2) 4 bindB ((1 : ℕ) * (1 / 2)))
        (upperEnv 2 (1 / 2) 4 bindB ((1 + 1 : ℕ) * (1 / 2))) (1 / 2) 4 = 3 / 2 ∧
      upperEnd (upperEnv 2 (1 / 2) 7 bindB ((1 : ℕ) * (1 / 2)))
        (upperEnv 2 (1 / 2) 7 bindB ((1 + 1 : ℕ) * (1 / 2))) (1 / 2) 7 = 3 ∧
      lowerEnd (lowerEnv 2 (1 / 2) 7 bindA ((0 : ℕ) * (1 / 2)))
        (lowerEnv 2 (1 / 2) 7 bindA ((0 + 1 : ℕ) * (1 / 2))) (1 / 2) 7 = -11 / 4 ∧
      lowerEnd (lowerEnv 2 (1 / 2) 8 bindA ((0 : ℕ) * (1 / 2)))
        (lowerEnv 2 (1 / 2) 8 bindA ((0 + 1 : ℕ) * (1 / 2))) (1 / 2) 8 = -3 ∧
      upperEnd (upperEnv 2 (1 / 2) 8 bindB ((1 : ℕ) * (1 / 2)))
        (upperEnv 2 (1 / 2) 8 bindB ((1 + 1 : ℕ) * (1 / 2))) (1 / 2) 8 = 7 / 2 ∧
      CellAtRadius 2 (1 / 2) 8 bindA bindB 3 ∧ ¬SlopeInterval 2 (1 / 2) bindA bindB 3 4 8 := by
  have l40 : lowerEnv 2 (1 / 2) 4 bindA ((0 : ℕ) * (1 / 2)) = -2 :=
    lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
      (by norm_num)
  have l41 : lowerEnv 2 (1 / 2) 4 bindA ((0 + 1 : ℕ) * (1 / 2)) = 0 :=
    lowerEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) one_le_two
      (by norm_num)
  have l41' : lowerEnv 2 (1 / 2) 4 bindA ((1 : ℕ) * (1 / 2)) = 0 :=
    lowerEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) one_le_two
      (by norm_num)
  have l42 : lowerEnv 2 (1 / 2) 4 bindA ((1 + 1 : ℕ) * (1 / 2)) = 1 :=
    lowerEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num)
  have u40 : upperEnv 2 (1 / 2) 4 bindB ((0 : ℕ) * (1 / 2)) = -2 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
      (by norm_num)
  have u41 : upperEnv 2 (1 / 2) 4 bindB ((0 + 1 : ℕ) * (1 / 2)) = 0 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
      (by norm_num)
  have u41' : upperEnv 2 (1 / 2) 4 bindB ((1 : ℕ) * (1 / 2)) = 0 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
      (by norm_num)
  have u42 : upperEnv 2 (1 / 2) 4 bindB ((1 + 1 : ℕ) * (1 / 2)) = 1 :=
    upperEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num)
  have l80 : lowerEnv 2 (1 / 2) 8 bindA ((0 : ℕ) * (1 / 2)) = -2 :=
    lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_two
      (by norm_num)
  have l81 : lowerEnv 2 (1 / 2) 8 bindA ((0 + 1 : ℕ) * (1 / 2)) = 0 :=
    lowerEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) one_le_two
      (by norm_num)
  have u81 : upperEnv 2 (1 / 2) 8 bindB ((1 : ℕ) * (1 / 2)) = 2 :=
    upperEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) one_le_two
      (by norm_num)
  have u82 : upperEnv 2 (1 / 2) 8 bindB ((1 + 1 : ℕ) * (1 / 2)) = 1 :=
    upperEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num)
  have h8 : upperEnd (upperEnv 2 (1 / 2) 8 bindB ((1 : ℕ) * (1 / 2)))
      (upperEnv 2 (1 / 2) 8 bindB ((1 + 1 : ℕ) * (1 / 2))) (1 / 2) 8 = 7 / 2 := by
    rw [u81, u82]
    norm_num [upperEnd]
  refine ⟨bind_interval, ((slopeInterval_iff grid_two).mp bind_interval).2,
    by rw [l40, l41]; norm_num [lowerEnd], by rw [u40, u41]; norm_num [upperEnd],
    by rw [l41', l42]; norm_num [lowerEnd], by rw [u41', u42]; norm_num [upperEnd], ?_, ?_,
    by rw [l80, l81]; norm_num [lowerEnd], h8,
    ⟨0, two_pos, Or.inr (by rw [l80, l81]; norm_num [lowerEnd])⟩, fun ht => ?_⟩
  · rw [(bind_values (k := 1) (by norm_num)).1, (bind_values (k := 1 + 1) (by norm_num)).1]
    norm_num [upperEnd]
  · rw [(bind_values (k := 0) (by norm_num)).2, (bind_values (k := 0 + 1) (by norm_num)).2]
    norm_num [lowerEnd]
  · have := (ht.2.2.1.2 1 one_lt_two).2
    rw [h8] at this
    norm_num at this

/-! ## A diagonal pair and an extreme at a node -/

/-- `r = 2`: `[0, 2]`.  At the slope 1 the pair criterion holds and the constraint of the pair
`(0, 0)` holds with equality, as it does at every slope, yet 1 does not meet the witnesses at `L`,
and `[1, 2]` is not the passing set. -/
theorem diagonal_pair :
    PassingSlopes 1 1 diagA diagB 2 = Set.Icc 0 2 ∧ PairCompatible 1 1 1 diagA diagB ∧
      diagA 0 = diagB 0 + 1 * |((0 : ℕ) : ℝ) * 1 - ((0 : ℕ) : ℝ) * 1| ∧
      BoundCriterion 1 1 2 diagA diagB 2 ∧ CellAtRadius 1 1 2 diagA diagB 2 ∧
      ¬LeastSlope 1 1 diagA diagB 1 ∧ PassingSlopes 1 1 diagA diagB 2 ≠ Set.Icc 1 2 := by
  have u0 : upperEnv 1 1 2 diagB ((0 : ℕ) * 1) = 0 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  have u1 : upperEnv 1 1 2 diagB ((0 + 1 : ℕ) * 1) = 2 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  have l0 : lowerEnv 1 1 2 diagA ((0 : ℕ) * 1) = 0 :=
    lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  have l1 : lowerEnv 1 1 2 diagA ((0 + 1 : ℕ) * 1) = -2 :=
    lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  have hL : LeastSlope 1 1 diagA diagB 0 :=
    ⟨le_rfl, fun i hi j hj => by interval_cases i <;> interval_cases j <;> norm_num, Or.inl rfl⟩
  have hH : BoundCriterion 1 1 2 diagA diagB 2 :=
    bound_one_cell.mpr ⟨pairCompatible_mono hL.2.1 (by norm_num),
      by rw [l0, l1]; norm_num [lowerEnd], by rw [u0, u1]; norm_num [upperEnd]⟩
  have hc : CellAtRadius 1 1 2 diagA diagB 2 :=
    cellAtRadius_one_cell.mpr (Or.inl (by rw [u0, u1]; norm_num [upperEnd]))
  have hS := slopes_eq_Icc one_cell hL hH hc
  refine ⟨hS, pairCompatible_mono hL.2.1 zero_le_one, by norm_num, hH, hc, ?_, fun h12 => ?_⟩
  · rintro ⟨-, -, h0 | ⟨i, hi, j, hj, hij, he⟩⟩
    · norm_num at h0
    · interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | norm_num at he
  · have h0 : (0 : ℝ) ∈ PassingSlopes 1 1 diagA diagB 2 := by
      rw [hS]
      exact ⟨le_rfl, by norm_num⟩
    rw [h12, Set.mem_Icc] at h0
    norm_num at h0

/-- `r = 2`: `[0, 1]`.  At `H = 1` the upper envelope's nodal values are 2 and 1, so the greatest
value 2 of the cell is reached at node 0, where the reading's upper end is 2. -/
theorem node_maximum :
    SlopeInterval 1 1 unitA nodeB 2 0 1 ∧ PassingSlopes 1 1 unitA nodeB 2 = Set.Icc 0 1 ∧
      upperEnv 1 1 1 nodeB ((0 : ℕ) * 1) = 2 ∧ upperEnv 1 1 1 nodeB ((0 + 1 : ℕ) * 1) = 1 ∧
      upperEnd 2 1 1 1 = 2 ∧ nodeB 0 = 2 := by
  have u0 : upperEnv 1 1 1 nodeB ((0 : ℕ) * 1) = 2 :=
    upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num) zero_le_one
      (by norm_num)
  have u1 : upperEnv 1 1 1 nodeB ((0 + 1 : ℕ) * 1) = 1 :=
    upperEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num) le_rfl (by norm_num)
  obtain ⟨-, -, l0, l1⟩ := unit_values (M := 1) zero_le_one
  have hL : LeastSlope 1 1 unitA nodeB 0 :=
    ⟨le_rfl, fun i hi j hj => by interval_cases i <;> interval_cases j <;> norm_num, Or.inl rfl⟩
  have ht : SlopeInterval 1 1 unitA nodeB 2 0 1 :=
    ⟨hL, zero_le_one, bound_one_cell.mpr ⟨pairCompatible_mono hL.2.1 zero_le_one,
      by rw [l0, l1]; norm_num [lowerEnd], by rw [u0, u1]; norm_num [upperEnd]⟩,
      cellAtRadius_one_cell.mpr (Or.inl (by rw [u0, u1]; norm_num [upperEnd]))⟩
  exact ⟨ht, ((slopeInterval_iff one_cell).mp ht).2, u0, u1, by norm_num [upperEnd], by norm_num⟩

#print axioms one_cell_interval
#print axioms one_cell_singleton
#print axioms one_cell_empty
#print axioms one_cell_sides
#print axioms near_ends
#print axioms cell_beyond_grid
#print axioms outside_unit
#print axioms lower_side
#print axioms empty_reading
#print axioms zero_slope_interval
#print axioms zero_slope_singleton
#print axioms negative_end
#print axioms negative_radius
#print axioms zero_radius
#print axioms distant_least
#print axioms distant_switch
#print axioms binding_switch
#print axioms diagonal_pair
#print axioms node_maximum

end Examples.ExactBounds.Grid
