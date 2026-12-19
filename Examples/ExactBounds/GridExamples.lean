module

public import Examples.ExactBounds.Grid
public import Examples.ExactBounds.Proof

@[expose] public section

/-!
Cases of the grid theorems on small data.  Each envelope value follows from `lowerEnv_eq_of` or
`upperEnv_eq_of`, with every term checked by `interval_cases` and `norm_num`, and each result of
`lipschitzRange` on words from kernel evaluation, as in `range_unit_example`.

`distant_tightens` and `two_sided_distant` show cells whose extremes come from nodes outside the
cell, and `distant_words` reads one of them through the words of `lipschitzRange`.
`adjacent_not_global` and `adjacent_not_global_slope_zero` show data that every adjacent pair of
nodes admits and no function meets, and the first of them shows `lipschitzRange` returning status 0
on the adjusted pairs.  `diagonal_needed` shows that the pairs `i = j` of the criterion are needed,
and `ordered_ends_infeasible` shows nonempty intervals that no function meets, with ordered ends and
status 0 on every adjusted call.  `slope_zero_cell` and `threshold_example` apply the criterion with
`M = 0` and against a threshold, `threshold_words` states the threshold's comparisons on the
integers of result words, and `one_cell_point_data` recovers the two-point range of `range_sharp`.
`slope_zero_no_single_function` shows that one function need not attain both ends of a cell.
-/

namespace Examples.ExactBounds.Grid

variable {n : ℕ} {h M : ℝ} {a b : ℕ → ℝ}

/-- `cell_sharp` at known nodal values of the envelopes. -/
theorem cell_sharp_of (hnh : (n : ℝ) * h = 1) (hM : 0 ≤ M) (hc : PairCompatible n h M a b)
    {i : ℕ} (hi : i < n) {L0 L1 U0 U1 : ℝ}
    (hL0 : lowerEnv n h M a (i * h) = L0) (hL1 : lowerEnv n h M a ((i + 1 : ℕ) * h) = L1)
    (hU0 : upperEnv n h M b (i * h) = U0) (hU1 : upperEnv n h M b ((i + 1 : ℕ) * h) = U1) :
    IsLeast (CellValues n h M a b i) (lowerEnd L0 L1 h M) ∧
      IsGreatest (CellValues n h M a b i) (upperEnd U0 U1 h M) := by
  rw [← hL0, ← hL1, ← hU0, ← hU1]
  exact cell_sharp hnh hM hc hi

/-- With constant lower ends, the lower envelope at a node is the constant. -/
theorem lowerEnv_node_const {c : ℝ} (hM : 0 ≤ M) (ha : ∀ j : ℕ, a j = c) {k : ℕ} (hk : k ≤ n) :
    lowerEnv n h M a (k * h) = c :=
  lowerEnv_eq_of (fun j _ => by
    have := mul_nonneg hM (abs_nonneg ((k : ℝ) * h - j * h))
    rw [ha j]
    linarith) hk (by simp [ha k])

/-- With constant upper ends, the upper envelope at a node is the constant. -/
theorem upperEnv_node_const {c : ℝ} (hM : 0 ≤ M) (hb : ∀ j : ℕ, b j = c) {k : ℕ} (hk : k ≤ n) :
    upperEnv n h M b (k * h) = c :=
  upperEnv_eq_of (fun j _ => by
    have := mul_nonneg hM (abs_nonneg ((k : ℝ) * h - j * h))
    rw [hb j]
    linarith) hk (by simp [hb k])

theorem grid_two : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num

theorem grid_four : ((4 : ℕ) : ℝ) * (1 / 4) = 1 := by norm_num

/-! ## A distant measurement -/

/-- Nodes 0, 1, 2 at 0, 1/2, 1 with `[-1, 1]`, `[-1, 1]`, `[0, 0]`. -/
noncomputable def distantA : ℕ → ℝ := fun i => if i = 2 then 0 else -1
noncomputable def distantB : ℕ → ℝ := fun i => if i = 2 then 0 else 1

/-- The same with `[-10, 10]` at node 2. -/
noncomputable def looseA : ℕ → ℝ := fun i => if i = 2 then -10 else -1
noncomputable def looseB : ℕ → ℝ := fun i => if i = 2 then 10 else 1

theorem distant_compatible : PairCompatible 2 (1 / 2) 1 distantA distantB := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> norm_num [distantA, distantB]

theorem distant_L0 : lowerEnv 2 (1 / 2) 1 distantA ((0 : ℕ) * (1 / 2)) = -1 :=
  lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [distantA]) (by norm_num)
    (by norm_num [distantA])

theorem distant_L1 : lowerEnv 2 (1 / 2) 1 distantA ((1 : ℕ) * (1 / 2)) = -1 / 2 :=
  lowerEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num [distantA]) (by norm_num)
    (by norm_num [distantA])

theorem distant_U0 : upperEnv 2 (1 / 2) 1 distantB ((0 : ℕ) * (1 / 2)) = 1 :=
  upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [distantB]) (by norm_num)
    (by norm_num [distantB])

theorem distant_U1 : upperEnv 2 (1 / 2) 1 distantB ((1 : ℕ) * (1 / 2)) = 1 / 2 :=
  upperEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num [distantB]) (by norm_num)
    (by norm_num [distantB])

/-- With `[0, 0]` at node 2, cell 0 has the range `[-1, 1]`, and with `[-10, 10]` there it has
`[-5/4, 5/4]`.  The two-point range of the raw lower ends of the cell's own nodes gives `-5/4`.
Node 2 is next to the cell's right node, and an envelope from each node's neighbors, computed
outside Lean, gives the same values here, so `two_sided_distant` separates that fault. -/
theorem distant_tightens :
    PairCompatible 2 (1 / 2) 1 distantA distantB ∧
      lowerEnv 2 (1 / 2) 1 distantA 0 = -1 ∧ lowerEnv 2 (1 / 2) 1 distantA (1 / 2) = -1 / 2 ∧
      upperEnv 2 (1 / 2) 1 distantB 0 = 1 ∧ upperEnv 2 (1 / 2) 1 distantB (1 / 2) = 1 / 2 ∧
      IsLeast (CellValues 2 (1 / 2) 1 distantA distantB 0) (-1) ∧
      IsGreatest (CellValues 2 (1 / 2) 1 distantA distantB 0) 1 ∧
      IsLeast (CellValues 2 (1 / 2) 1 looseA looseB 0) (-5 / 4) ∧
      IsGreatest (CellValues 2 (1 / 2) 1 looseA looseB 0) (5 / 4) ∧
      lowerEnd (-1) (-1) (1 / 2) 1 = -5 / 4 := by
  obtain ⟨hd1, hd2⟩ := cell_sharp_of grid_two zero_le_one distant_compatible (i := 0)
    (by norm_num) distant_L0 distant_L1 distant_U0 distant_U1
  have hc : PairCompatible 2 (1 / 2) 1 looseA looseB := by
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> norm_num [looseA, looseB]
  obtain ⟨hl1, hl2⟩ := cell_sharp_of grid_two zero_le_one hc (i := 0) (by norm_num)
    (L0 := -1) (L1 := -1) (U0 := 1) (U1 := 1)
    (lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [looseA]) (by norm_num)
      (by norm_num [looseA]))
    (lowerEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num [looseA]) (by norm_num)
      (by norm_num [looseA]))
    (upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [looseB]) (by norm_num)
      (by norm_num [looseB]))
    (upperEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num [looseB]) (by norm_num)
      (by norm_num [looseB]))
  refine ⟨distant_compatible, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num [lowerEnd]⟩
  · simpa using distant_L0
  · simpa using distant_L1
  · simpa using distant_U0
  · simpa using distant_U1
  · convert hd1 using 1
    norm_num [lowerEnd]
  · convert hd2 using 1
    norm_num [upperEnd]
  · convert hl1 using 1
    norm_num [lowerEnd]
  · convert hl2 using 1
    norm_num [upperEnd]

/-- The same cell through the program on words: -1 is `4294901760`, -1/2 is `4294934528`, 1/2 is
`32768`, and 1 is `65536`.  The lower call's `lo` is `-2^33`, the least value -1, and the upper
call's `hi` is `2^33`, the greatest value 1.  The lower call's `hi`, `-2^32`, is not the greatest
value. -/
theorem distant_words :
    val 4294901760 = -1 ∧ val 4294934528 = -1 / 2 ∧ val 32768 = 1 / 2 ∧ val 65536 = 1 ∧
      lipschitzRange 4294901760 4294934528 32768 65536 =
        (0, 18446744065119617024, 18446744069414584320) ∧
      lipschitzRange 65536 32768 32768 65536 = (0, 4294967296, 8589934592) ∧
      IsLeast (CellValues 2 (1 / 2) 1 distantA distantB 0)
        (((18446744065119617024 : UInt64).toInt64.toInt : ℝ) / 2 ^ 33) ∧
      IsGreatest (CellValues 2 (1 / 2) 1 distantA distantB 0)
        (((8589934592 : UInt64).toInt64.toInt : ℝ) / 2 ^ 33) ∧
      ¬IsGreatest (CellValues 2 (1 / 2) 1 distantA distantB 0)
        (((18446744069414584320 : UInt64).toInt64.toInt : ℝ) / 2 ^ 33) ∧
      (18446744065119617024 : UInt64).toInt64.toInt = -8589934592 ∧
      (8589934592 : UInt64).toInt64.toInt = 8589934592 ∧
      (18446744069414584320 : UInt64).toInt64.toInt = -4294967296 := by
  have v1 : val 4294901760 = -1 := by norm_num [val, raw]
  have v2 : val 4294934528 = -1 / 2 := by norm_num [val, raw]
  have v3 : val 32768 = 1 / 2 := by norm_num [val, raw]
  have v4 : val 65536 = 1 := by norm_num [val, raw]
  have r1 : lipschitzRange 4294901760 4294934528 32768 65536 =
      (0, 18446744065119617024, 18446744069414584320) := by decide
  have r2 : lipschitzRange 65536 32768 32768 65536 = (0, 4294967296, 8589934592) := by decide
  have hlo := lower_result grid_two zero_le_one distant_compatible (i := 0) (by norm_num)
    (l0 := 4294901760) (l1 := 4294934528) (hw := 32768) (mw := 65536)
    ⟨by decide, by decide, by decide, by decide⟩ (v1.trans distant_L0.symm)
    (v2.trans distant_L1.symm) v3 v4
  have hhi := upper_result grid_two zero_le_one distant_compatible (i := 0) (by norm_num)
    (u0 := 65536) (u1 := 32768) (hw := 32768) (mw := 65536)
    ⟨by decide, by decide, by decide, by decide⟩ (v4.trans distant_U0.symm)
    (v3.trans distant_U1.symm) v3 v4
  rw [← lipschitzRange_eq, r1] at hlo
  rw [← lipschitzRange_eq, r2] at hhi
  have w1 : (18446744069414584320 : UInt64).toInt64.toInt = -4294967296 := by decide
  have w2 : (8589934592 : UInt64).toInt64.toInt = 8589934592 := by decide
  refine ⟨v1, v2, v3, v4, r1, r2, hlo, hhi, fun hg => ?_, by decide, w2, w1⟩
  have e := hg.unique hhi
  rw [w1, w2] at e
  norm_num at e

/-- Distant nodes on both sides: `n = 4`, `h = 1/4`, `M = 1`, with `[0, 1]`, `[-4, 4]`, `[-4, 4]`,
`[-4, 4]`, `[-1, 0]`, so that `L k = -k/4`, the term of node 0, and `U k = 1 - k/4`, the term of
node 4.  On cell 2 both ends therefore come from nodes outside the cell.  Computed outside Lean, an
envelope from each node's neighbors gives `[-11/4, 9/4]` on cell 2, and sweeps in one direction give
`[-3/2, 1/2]` and `[-3/4, 7/4]`, which the exact ranges below exclude.  The words of cell 2 are
-1/2, -3/4, 1/2, and 1/4 for the nodal values and 1/4 and 1 for `h` and `M`. -/
noncomputable def wideA : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 4 then -1 else -4
noncomputable def wideB : ℕ → ℝ := fun i => if i = 0 then 1 else if i = 4 then 0 else 4

theorem wide_L {k : ℕ} (hk : k ≤ 4) : lowerEnv 4 (1 / 4) 1 wideA (k * (1 / 4)) = -(k / 4) := by
  refine lowerEnv_eq_of (k := 0) (fun j hj => ?_) (by norm_num) ?_
  · interval_cases k <;> interval_cases j <;> norm_num [wideA]
  · interval_cases k <;> norm_num [wideA]

theorem wide_U {k : ℕ} (hk : k ≤ 4) : upperEnv 4 (1 / 4) 1 wideB (k * (1 / 4)) = 1 - k / 4 := by
  refine upperEnv_eq_of (k := 4) (fun j hj => ?_) le_rfl ?_
  · interval_cases k <;> interval_cases j <;> norm_num [wideB]
  · interval_cases k <;> norm_num [wideB]

theorem two_sided_distant :
    PairCompatible 4 (1 / 4) 1 wideA wideB ∧
      IsLeast (CellValues 4 (1 / 4) 1 wideA wideB 0) (-1 / 4) ∧
      IsGreatest (CellValues 4 (1 / 4) 1 wideA wideB 0) 1 ∧
      IsLeast (CellValues 4 (1 / 4) 1 wideA wideB 1) (-1 / 2) ∧
      IsGreatest (CellValues 4 (1 / 4) 1 wideA wideB 1) (3 / 4) ∧
      IsLeast (CellValues 4 (1 / 4) 1 wideA wideB 2) (-3 / 4) ∧
      IsGreatest (CellValues 4 (1 / 4) 1 wideA wideB 2) (1 / 2) ∧
      IsLeast (CellValues 4 (1 / 4) 1 wideA wideB 3) (-1) ∧
      IsGreatest (CellValues 4 (1 / 4) 1 wideA wideB 3) (1 / 4) ∧
      val 4294934528 = -1 / 2 ∧ val 4294918144 = -3 / 4 ∧ val 32768 = 1 / 2 ∧ val 16384 = 1 / 4 ∧
      val 65536 = 1 ∧ (18446744067267100672 : UInt64).toInt64.toInt = -6442450944 ∧
      (4294967296 : UInt64).toInt64.toInt = 4294967296 ∧
      lipschitzRange 4294934528 4294918144 16384 65536 =
        (0, 18446744067267100672, 18446744069414584320) ∧
      lipschitzRange 32768 16384 16384 65536 = (0, 2147483648, 4294967296) := by
  have hc : PairCompatible 4 (1 / 4) 1 wideA wideB := by
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> norm_num [wideA, wideB]
  have cell : ∀ i : ℕ, i < 4 →
      IsLeast (CellValues 4 (1 / 4) 1 wideA wideB i)
          (lowerEnd (-(i / 4)) (-(((i + 1 : ℕ) : ℝ) / 4)) (1 / 4) 1) ∧
        IsGreatest (CellValues 4 (1 / 4) 1 wideA wideB i)
          (upperEnd (1 - i / 4) (1 - ((i + 1 : ℕ) : ℝ) / 4) (1 / 4) 1) := fun i hi =>
    cell_sharp_of grid_four zero_le_one hc hi (wide_L hi.le) (wide_L hi) (wide_U hi.le)
      (wide_U hi)
  obtain ⟨c0l, c0u⟩ := cell 0 (by norm_num)
  obtain ⟨c1l, c1u⟩ := cell 1 (by norm_num)
  obtain ⟨c2l, c2u⟩ := cell 2 (by norm_num)
  obtain ⟨c3l, c3u⟩ := cell 3 (by norm_num)
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num [val, raw], by norm_num [val, raw],
    by norm_num [val, raw], by norm_num [val, raw], by norm_num [val, raw], by decide, by decide,
    by decide, by decide⟩
  · convert c0l using 1
    norm_num [lowerEnd]
  · convert c0u using 1
    norm_num [upperEnd]
  · convert c1l using 1
    norm_num [lowerEnd]
  · convert c1u using 1
    norm_num [upperEnd]
  · convert c2l using 1
    norm_num [lowerEnd]
  · convert c2u using 1
    norm_num [upperEnd]
  · convert c3l using 1
    norm_num [lowerEnd]
  · convert c3u using 1
    norm_num [upperEnd]

/-! ## Adjacent pairs without a global function -/

/-- `[0, 0]`, `[0, 2]`, `[2, 2]` with `M = 1`. -/
noncomputable def stepA : ℕ → ℝ := fun i => if i = 2 then 2 else 0
noncomputable def stepB : ℕ → ℝ := fun i => if i = 0 then 0 else 2

/-- Each adjacent pair of nodes admits a `1`-Lipschitz function, no function meets all three
measurements, cell 0 has no value, and `lipschitzRange` returns status 0 with inverted ends on the
adjusted pairs of cell 0: `lo = 1` from the lower pair and `hi = 1/2` from the upper pair. -/
theorem adjacent_not_global :
    (∀ i : ℕ, i < 2 → ∃ e : ℝ → ℝ, (∀ x y, |e x - e y| ≤ 1 * |x - y|) ∧
      ∀ k : ℕ, i ≤ k → k ≤ i + 1 → stepA k ≤ e (k * (1 / 2)) ∧ e (k * (1 / 2)) ≤ stepB k) ∧
      ¬Feasible 2 (1 / 2) 1 stepA stepB ∧
      CellValues 2 (1 / 2) 1 stepA stepB 0 = ∅ ∧
      lowerEnv 2 (1 / 2) 1 stepA 0 = 1 ∧ lowerEnv 2 (1 / 2) 1 stepA (1 / 2) = 3 / 2 ∧
      upperEnv 2 (1 / 2) 1 stepB 0 = 0 ∧ upperEnv 2 (1 / 2) 1 stepB (1 / 2) = 1 / 2 ∧
      val 65536 = 1 ∧ val 98304 = 3 / 2 ∧ val 0 = 0 ∧ val 32768 = 1 / 2 ∧
      (8589934592 : UInt64).toInt64.toInt = 8589934592 ∧
      (4294967296 : UInt64).toInt64.toInt = 4294967296 ∧
      lipschitzRange 65536 98304 32768 65536 = (0, 8589934592, 12884901888) ∧
      lipschitzRange 0 32768 32768 65536 = (0, 0, 4294967296) := by
  have hn : ¬PairCompatible 2 (1 / 2) 1 stepA stepB := fun hc => by
    have := hc 2 le_rfl 0 (by norm_num)
    norm_num [stepA, stepB] at this
  refine ⟨fun i hi => ?_, fun hf => hn ((feasible_iff grid_two zero_le_one).mp hf),
    cell_values_empty grid_two hn 0, ?_, ?_, ?_, ?_, by norm_num [val, raw], by norm_num [val, raw],
    by norm_num [val, raw], by norm_num [val, raw], by decide, by decide, by decide, by decide⟩
  · interval_cases i
    · refine ⟨fun _ => 0, fun x y => by simp, fun k hk1 hk2 => ?_⟩
      interval_cases k <;> norm_num [stepA, stepB]
    · refine ⟨fun _ => 2, fun x y => by simp, fun k hk1 hk2 => ?_⟩
      interval_cases k <;> norm_num [stepA, stepB]
  · exact lowerEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num [stepA])
      (by norm_num) (by norm_num [stepA])
  · exact lowerEnv_eq_of (k := 2) (fun j hj => by interval_cases j <;> norm_num [stepA])
      (by norm_num) (by norm_num [stepA])
  · exact upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [stepB])
      (by norm_num) (by norm_num [stepB])
  · exact upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [stepB])
      (by norm_num) (by norm_num [stepB])

/-- `[0, 1]`, `[1, 2]`, `[2, 3]` with `M = 0`. -/
noncomputable def rampA : ℕ → ℝ := fun i => i
noncomputable def rampB : ℕ → ℝ := fun i => i + 1

/-- With `M = 0`, each adjacent pair of intervals meets and no constant lies in all three. -/
theorem adjacent_not_global_slope_zero :
    (∀ i : ℕ, i < 2 → ∃ c : ℝ, ∀ k : ℕ, i ≤ k → k ≤ i + 1 → rampA k ≤ c ∧ c ≤ rampB k) ∧
      ¬Feasible 2 (1 / 2) 0 rampA rampB := by
  refine ⟨fun i hi => ⟨i + 1, fun k hk1 hk2 => ?_⟩, fun hf => ?_⟩
  · interval_cases i <;> interval_cases k <;> norm_num [rampA, rampB]
  · have := (feasible_slope_zero grid_two).mp hf 2 le_rfl 0 (by norm_num)
    norm_num [rampA, rampB] at this

/-! ## `M = 0`, the pairs `i = j`, and a threshold -/

/-- `[0, 2]`, `[1, 3]`, `[0, 2]` with `M = 0`. -/
noncomputable def flatA : ℕ → ℝ := fun i => if i = 1 then 1 else 0
noncomputable def flatB : ℕ → ℝ := fun i => if i = 1 then 3 else 2

/-- With `M = 0`, cell 0 has the range `[1, 2]`, the intersection of the three intervals. -/
theorem slope_zero_cell :
    Feasible 2 (1 / 2) 0 flatA flatB ∧
      IsLeast (CellValues 2 (1 / 2) 0 flatA flatB 0) 1 ∧
      IsGreatest (CellValues 2 (1 / 2) 0 flatA flatB 0) 2 := by
  have hf : Feasible 2 (1 / 2) 0 flatA flatB := by
    refine (feasible_slope_zero grid_two).mpr fun i hi j hj => ?_
    interval_cases i <;> interval_cases j <;> norm_num [flatA, flatB]
  obtain ⟨c1, c2⟩ := cell_sharp_of grid_two le_rfl ((feasible_iff grid_two le_rfl).mp hf)
    (i := 0) (by norm_num) (L0 := 1) (L1 := 1) (U0 := 2) (U1 := 2)
    (lowerEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num [flatA]) (by norm_num)
      (by norm_num [flatA]))
    (lowerEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num [flatA]) (by norm_num)
      (by norm_num [flatA]))
    (upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [flatB]) (by norm_num)
      (by norm_num [flatB]))
    (upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [flatB]) (by norm_num)
      (by norm_num [flatB]))
  refine ⟨hf, ?_, ?_⟩
  · convert c1 using 1
    norm_num [lowerEnd]
  · convert c2 using 1
    norm_num [upperEnd]

/-- No single admissible function attains both ends of cell 0 in `slope_zero_cell`: with `M = 0`
every admissible function is constant on `[0, 1]`.  The lower envelope attains the least value and
the upper envelope the greatest (`envelopes_attain`, `cell_sharp`). -/
theorem slope_zero_no_single_function :
    ¬∃ e, GridAdmissible 2 (1 / 2) 0 flatA flatB e ∧
      (∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), e t = 1) ∧ ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), e t = 2 := by
  rintro ⟨e, he, ⟨t, ht, h1⟩, s, hs, h2⟩
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc le_rfl (by norm_num)
  have := he.2 t (hsub ht) s (hsub hs)
  rw [h1, h2] at this
  norm_num at this

/-- `[1, 0]` at 0 and `[0, 0]` at 1, with `M = 1`. -/
noncomputable def invA : ℕ → ℝ := fun i => if i = 0 then 1 else 0
noncomputable def invB : ℕ → ℝ := fun _ => 0

/-- The data pass every pair `i ≠ j` of the criterion, give ordered cell ends `[0, 1/2]` and status
0 on both adjusted calls, and are not feasible.  The nodal test fails at node 0, where `L 0 = 1`
exceeds `U 0 = 0`. -/
theorem diagonal_needed :
    (∀ i : ℕ, i ≤ 1 → ∀ j : ℕ, j ≤ 1 → i ≠ j →
      invA i ≤ invB j + 1 * |(i : ℝ) * 1 - (j : ℝ) * 1|) ∧
      ¬Feasible 1 1 1 invA invB ∧
      lowerEnv 1 1 1 invA 0 = 1 ∧ lowerEnv 1 1 1 invA 1 = 0 ∧
      upperEnv 1 1 1 invB 0 = 0 ∧ upperEnv 1 1 1 invB 1 = 0 ∧
      lowerEnd 1 0 1 1 = 0 ∧ upperEnd 0 0 1 1 = 1 / 2 ∧
      val 65536 = 1 ∧ val 0 = 0 ∧ (4294967296 : UInt64).toInt64.toInt = 4294967296 ∧
      lipschitzRange 65536 0 65536 65536 = (0, 0, 8589934592) ∧
      lipschitzRange 0 0 65536 65536 = (0, 18446744069414584320, 4294967296) := by
  refine ⟨fun i hi j hj hij => ?_, fun hf => ?_, ?_, ?_, ?_, ?_, by norm_num [lowerEnd],
    by norm_num [upperEnd], by norm_num [val, raw], by norm_num [val, raw], by decide, by decide,
    by decide⟩
  · interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | norm_num [invA, invB]
  · have := (feasible_iff (by norm_num) zero_le_one).mp hf 0 (by norm_num) 0 (by norm_num)
    norm_num [invA, invB] at this
  · exact lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [invA])
      (by norm_num) (by norm_num [invA])
  · exact lowerEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [invA])
      (by norm_num) (by norm_num [invA])
  · exact upperEnv_eq_of (k := 0) (fun j hj => by interval_cases j <;> norm_num [invB])
      (by norm_num) (by norm_num [invB])
  · exact upperEnv_eq_of (k := 1) (fun j hj => by interval_cases j <;> norm_num [invB])
      (by norm_num) (by norm_num [invB])

/-- Point values `-1/2`, `1`, `1` at the nodes 0, 1/2, 1, with `M = 2`.  The step from `-1/2` to
`1` over the first cell exceeds `M h = 1`, so no function meets them. -/
noncomputable def pointA : ℕ → ℝ := fun i => if i = 0 then -1 / 2 else 1

/-- The words of the lower envelope's nodal values `0, 1, 1` for `pointA`. -/
def pointL : ℕ → UInt64 := fun i => if i = 0 then 0 else 65536

/-- The words of the upper envelope's nodal values `-1/2, 1/2, 1` for `pointA`. -/
def pointU : ℕ → UInt64 := fun i => if i = 0 then 4294934528 else if i = 1 then 32768 else 65536

/-- Nonempty intervals that no function meets, whose adjusted words give status 0 and ordered ends
on every cell: the words are the envelopes' nodal values, with `h = 1/2` and `M = 2`, both calls
of each cell return status 0, and the `lo` of the lower call lies at or below the `hi` of the upper
call.  The nodal test fails at nodes 0 and 1. -/
theorem ordered_ends_infeasible :
    (∀ i : ℕ, i ≤ 2 → pointA i ≤ pointA i) ∧ ¬Feasible 2 (1 / 2) 2 pointA pointA ∧
      val 32768 = 1 / 2 ∧ val 131072 = 2 ∧ val 0 = 0 ∧ val 65536 = 1 ∧ val 4294934528 = -1 / 2 ∧
      lipschitzRange 0 65536 32768 131072 = (0, 0, 8589934592) ∧
      lipschitzRange 4294934528 32768 32768 131072 = (0, 18446744069414584320, 4294967296) ∧
      lipschitzRange 65536 65536 32768 131072 = (0, 4294967296, 12884901888) ∧
      lipschitzRange 32768 65536 32768 131072 = (0, 2147483648, 10737418240) ∧
      (4294967296 : UInt64).toInt64.toInt = 4294967296 ∧
      (10737418240 : UInt64).toInt64.toInt = 10737418240 ∧
      (∀ i : ℕ, i ≤ 2 → val (pointL i) = lowerEnv 2 (1 / 2) 2 pointA (i * (1 / 2)) ∧
        val (pointU i) = upperEnv 2 (1 / 2) 2 pointA (i * (1 / 2))) ∧
      ∀ i : ℕ, i < 2 →
        (lipschitzRange (pointL i) (pointL (i + 1)) 32768 131072).1 = 0 ∧
        (lipschitzRange (pointU i) (pointU (i + 1)) 32768 131072).1 = 0 ∧
        ((lipschitzRange (pointL i) (pointL (i + 1)) 32768 131072).2.1.toInt64.toInt : ℝ) /
            2 ^ 33 ≤
          ((lipschitzRange (pointU i) (pointU (i + 1)) 32768 131072).2.2.toInt64.toInt : ℝ) /
            2 ^ 33 := by
  refine ⟨fun i _ => le_rfl, fun hf => ?_, by norm_num [val, raw], by norm_num [val, raw],
    by norm_num [val, raw], by norm_num [val, raw], by norm_num [val, raw], by decide, by decide,
    by decide, by decide, by decide, by decide, fun i hi => ?_, fun i hi => ?_⟩
  · have := (feasible_iff grid_two (by norm_num)).mp hf 1 (by norm_num) 0 (by norm_num)
    norm_num [pointA] at this
  · interval_cases i
    · exact ⟨(lowerEnv_eq_of (k := 1)
          (fun j hj => by interval_cases j <;> norm_num [pointA, pointL, val, raw]) (by norm_num)
          (by norm_num [pointA, pointL, val, raw])).symm,
        (upperEnv_eq_of (k := 0)
          (fun j hj => by interval_cases j <;> norm_num [pointA, pointU, val, raw]) (by norm_num)
          (by norm_num [pointA, pointU, val, raw])).symm⟩
    · exact ⟨(lowerEnv_eq_of (k := 1)
          (fun j hj => by interval_cases j <;> norm_num [pointA, pointL, val, raw]) (by norm_num)
          (by norm_num [pointA, pointL, val, raw])).symm,
        (upperEnv_eq_of (k := 0)
          (fun j hj => by interval_cases j <;> norm_num [pointA, pointU, val, raw]) (by norm_num)
          (by norm_num [pointA, pointU, val, raw])).symm⟩
    · exact ⟨(lowerEnv_eq_of (k := 2)
          (fun j hj => by interval_cases j <;> norm_num [pointA, pointL, val, raw]) (by norm_num)
          (by norm_num [pointA, pointL, val, raw])).symm,
        (upperEnv_eq_of (k := 2)
          (fun j hj => by interval_cases j <;> norm_num [pointA, pointU, val, raw]) (by norm_num)
          (by norm_num [pointA, pointU, val, raw])).symm⟩
  · interval_cases i
    · have hl :
          (lipschitzRange (pointL 0) (pointL (0 + 1)) 32768 131072).2.1.toInt64.toInt = 0 := by
        decide
      have hu : (lipschitzRange (pointU 0) (pointU (0 + 1)) 32768 131072).2.2.toInt64.toInt =
          4294967296 := by decide
      refine ⟨by decide, by decide, ?_⟩
      rw [hl, hu]
      norm_num
    · have hl : (lipschitzRange (pointL 1) (pointL (1 + 1)) 32768 131072).2.1.toInt64.toInt =
          4294967296 := by decide
      have hu : (lipschitzRange (pointU 1) (pointU (1 + 1)) 32768 131072).2.2.toInt64.toInt =
          10737418240 := by decide
      refine ⟨by decide, by decide, ?_⟩
      rw [hl, hu]
      norm_num

/-- `[-1/100, 1/100]` at three nodes. -/
noncomputable def smallA : ℕ → ℝ := fun _ => -1 / 100
noncomputable def smallB : ℕ → ℝ := fun _ => 1 / 100

/-- The criterion against `r = 149/10000`: it holds for `M = 1/100`, with cell ends `∓1/80`, and
fails for `M = 2/100`, with upper ends `3/200`, where some admissible function exceeds `r` on
`[0, 1]`. -/
theorem threshold_example :
    BoundCriterion 2 (1 / 2) (1 / 100) smallA smallB (149 / 10000) ∧
      ¬BoundCriterion 2 (1 / 2) (2 / 100) smallA smallB (149 / 10000) ∧
      ∃ e, GridAdmissible 2 (1 / 2) (2 / 100) smallA smallB e ∧
        ∃ x ∈ Set.Icc (0 : ℝ) 1, 149 / 10000 < |e x| := by
  have hc : ∀ m : ℝ, 0 ≤ m → PairCompatible 2 (1 / 2) m smallA smallB := fun m hm i _ j _ => by
    have := mul_nonneg hm (abs_nonneg ((i : ℝ) * (1 / 2) - j * (1 / 2)))
    simp only [smallA, smallB]
    linarith
  have hm1 : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have hm2 : (0 : ℝ) ≤ 2 / 100 := by norm_num
  have h1 : BoundCriterion 2 (1 / 2) (1 / 100) smallA smallB (149 / 10000) := by
    refine ⟨hc _ hm1, fun i hi => ?_⟩
    have ha : ∀ j : ℕ, smallA j = -1 / 100 := fun _ => rfl
    have hb : ∀ j : ℕ, smallB j = 1 / 100 := fun _ => rfl
    rw [lowerEnv_node_const hm1 ha hi.le, lowerEnv_node_const hm1 ha hi,
      upperEnv_node_const hm1 hb hi.le, upperEnv_node_const hm1 hb hi]
    norm_num [lowerEnd, upperEnd]
  have h2 : ¬BoundCriterion 2 (1 / 2) (2 / 100) smallA smallB (149 / 10000) := by
    rintro ⟨_, hb⟩
    have := (hb 0 (by norm_num)).2
    have hb : ∀ j : ℕ, smallB j = 1 / 100 := fun _ => rfl
    rw [upperEnv_node_const hm2 hb (by norm_num), upperEnv_node_const hm2 hb (by norm_num)] at this
    norm_num [upperEnd] at this
  refine ⟨h1, h2, ?_⟩
  have := mt (bound_iff grid_two hm2 (149 / 10000)).mpr h2
  rw [not_and] at this
  have := this ((feasible_iff grid_two hm2).mpr (hc _ hm2))
  push Not at this
  exact this

/-- The comparisons with `∓149/10000` of a result word's integer `z`, in units of `2^-33`, are the
integer comparisons `z ≤ 127990025` and `-127990025 ≤ z`, since `149/10000 · 2^33` lies between
127990025 and 127990026. -/
theorem threshold_words (z : ℤ) :
    ((z : ℝ) / 2 ^ 33 ≤ 149 / 10000 ↔ z ≤ 127990025) ∧
      (-(149 / 10000) ≤ (z : ℝ) / 2 ^ 33 ↔ -127990025 ≤ z) := by
  have h33 : (2 : ℝ) ^ 33 = 8589934592 := by norm_num
  rw [h33, div_le_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
  constructor
  · constructor
    · intro hz
      have : (z : ℝ) < 127990026 := by linarith
      have : z < 127990026 := by exact_mod_cast this
      omega
    · intro hz
      have : (z : ℝ) ≤ 127990025 := by exact_mod_cast hz
      linarith
  · constructor
    · intro hz
      have : (-127990026 : ℝ) < z := by linarith
      have : -127990026 < z := by exact_mod_cast this
      omega
    · intro hz
      have : (-127990025 : ℝ) ≤ z := by exact_mod_cast hz
      linarith

/-- One cell with exact values `A` and `B` at its ends. -/
noncomputable def endpoints (A B : ℝ) : ℕ → ℝ := fun i => if i = 0 then A else B

/-- One cell with exact values at its ends gives the two-point range `Values`. -/
theorem one_cell_point_data (A B M : ℝ) :
    CellValues 1 1 M (endpoints A B) (endpoints A B) 0 = Values A B 1 M := by
  have key : ∀ e : ℝ → ℝ,
      GridAdmissible 1 1 M (endpoints A B) (endpoints A B) e ↔ Admissible A B 1 M e := by
    intro e
    constructor
    · rintro ⟨hm, hL⟩
      have h0 := hm 0 (by norm_num)
      have h1 := hm 1 le_rfl
      simp only [endpoints] at h0 h1
      norm_num at h0 h1
      exact ⟨le_antisymm h0.2 h0.1, le_antisymm h1.2 h1.1, hL⟩
    · rintro ⟨h0, h1, hL⟩
      refine ⟨fun i hi => ?_, hL⟩
      interval_cases i <;> simp [endpoints, h0, h1]
  have hI : Set.Icc (((0 : ℕ) : ℝ) * 1) (((0 + 1 : ℕ) : ℝ) * 1) = Set.Icc 0 1 := by norm_num
  ext v
  simp only [CellValues, Values, key, hI]

#print axioms distant_tightens
#print axioms distant_words
#print axioms two_sided_distant
#print axioms adjacent_not_global
#print axioms adjacent_not_global_slope_zero
#print axioms slope_zero_cell
#print axioms slope_zero_no_single_function
#print axioms diagonal_needed
#print axioms ordered_ends_infeasible
#print axioms threshold_example
#print axioms threshold_words
#print axioms one_cell_point_data

end Examples.ExactBounds.Grid
