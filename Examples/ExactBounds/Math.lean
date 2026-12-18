module

public import Examples.ExactBounds.Spec
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

/-!
The mathematics of the two specifications over the reals, and the integer tests that decide them
exactly.

`relu_claim_iff` reduces the claim `a x + b ≤ max 0 x ≤ c x + d` on `[l, u]` to the ends and, for
the lower line, the point 0 when `l ≤ 0 ≤ u`: on each side of 0 both slacks are affine, and an
affine function nonpositive at two points is nonpositive between them (`affine_nonpos`).
`reluClaim_iff` restates the reduction in integers, in units of `2^-32`.

For the range, `admissible_bounds` adds the Lipschitz inequalities from 0 and from `h` at a point
`t`, which gives soundness without any premise, `exists_admissible_iff` states compatibility as
`|B - A| ≤ M h`, and `upper_attained` and `lower_attained` give the functions
`min (A + M x) (B + M (h - x))` and `max (A - M x) (B - M (h - x))`, which are `M`-Lipschitz on all
of ℝ and reach the ends at `(B - A + M h) / (2 M)` and `(A - B + M h) / (2 M)`, or at 0 when
`M = 0`.  `range_sharp` joins them, and `width_zero` and `slope_zero` state the degenerate cases.
`values_eq` states that the values fill the interval: both extremal functions take `A` at 0 and are
continuous, so the intermediate value theorem on the segment from 0 to the point of each end gives
every value between `A` and that end.
-/

namespace Examples.ExactBounds

/-! ## ReLU bounds -/

/-- An affine function nonpositive at both ends of an interval is nonpositive inside it. -/
theorem affine_nonpos {p q x k s : ℝ} (hpx : p ≤ x) (hxq : x ≤ q) (hp : k * p + s ≤ 0)
    (hq : k * q + s ≤ 0) : k * x + s ≤ 0 := by
  rcases le_total 0 k with hk | hk
  · nlinarith [mul_le_mul_of_nonneg_left hxq hk]
  · nlinarith [mul_le_mul_of_nonpos_left hpx hk]

/-- The claim on `[l, u]` holds exactly when it holds at the ends and the lower line passes at 0
when `l ≤ 0 ≤ u`. -/
theorem relu_claim_iff {l u a b c d : ℝ} (hlu : l ≤ u) :
    (∀ x, l ≤ x → x ≤ u → a * x + b ≤ max 0 x ∧ max 0 x ≤ c * x + d) ↔
      (a * l + b ≤ max 0 l ∧ a * u + b ≤ max 0 u ∧ (l ≤ 0 → 0 ≤ u → b ≤ 0) ∧
        max 0 l ≤ c * l + d ∧ max 0 u ≤ c * u + d) := by
  constructor
  · intro h
    refine ⟨(h l le_rfl hlu).1, (h u hlu le_rfl).1, fun h0 h1 => ?_, (h l le_rfl hlu).2,
      (h u hlu le_rfl).2⟩
    simpa using (h 0 h0 h1).1
  · rintro ⟨hl, hu, h0, hcl, hcu⟩ x hlx hxu
    have hcl0 : 0 ≤ c * l + d := (le_max_left _ _).trans hcl
    have hcl1 : l ≤ c * l + d := (le_max_right _ _).trans hcl
    have hcu0 : 0 ≤ c * u + d := (le_max_left _ _).trans hcu
    have hcu1 : u ≤ c * u + d := (le_max_right _ _).trans hcu
    rcases le_total x 0 with hx | hx
    · rw [max_eq_left hx]
      refine ⟨?_, ?_⟩
      · rw [max_eq_left (hlx.trans hx)] at hl
        rcases le_total u 0 with hu0 | hu0
        · rw [max_eq_left hu0] at hu
          exact affine_nonpos hlx hxu hl hu
        · have hb := h0 (hlx.trans hx) hu0
          exact affine_nonpos hlx hx hl (by simpa using hb)
      · have := affine_nonpos (k := -c) (s := -d) hlx hxu (by linarith) (by linarith)
        linarith
    · rw [max_eq_right hx]
      refine ⟨?_, ?_⟩
      · rw [max_eq_right (hx.trans hxu)] at hu
        rcases le_total 0 l with hl0 | hl0
        · rw [max_eq_right hl0] at hl
          have := affine_nonpos (k := a - 1) (s := b) hlx hxu (by linarith) (by linarith)
          linarith
        · have hb := h0 hl0 (hx.trans hxu)
          have := affine_nonpos (k := a - 1) (s := b) hx hxu (by linarith) (by linarith)
          linarith
      · have := affine_nonpos (k := 1 - c) (s := -d) hlx hxu (by linarith) (by linarith)
        linarith

/-- The integer tests of the claim, in units of `2^-32`, on the inputs' integers. -/
def ReluTests (L U A B C D : ℤ) : Prop :=
  A * L + 2 ^ 16 * B ≤ 2 ^ 16 * max 0 L ∧ A * U + 2 ^ 16 * B ≤ 2 ^ 16 * max 0 U ∧
    (L ≤ 0 → 0 ≤ U → B ≤ 0) ∧
    2 ^ 16 * max 0 L ≤ C * L + 2 ^ 16 * D ∧ 2 ^ 16 * max 0 U ≤ C * U + 2 ^ 16 * D

theorem scaled_le (P Q : ℤ) : (P : ℝ) / 2 ^ 32 ≤ (Q : ℝ) / 2 ^ 32 ↔ P ≤ Q := by
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Int.cast_le

theorem val_le_val (x y : UInt64) : val x ≤ val y ↔ raw x ≤ raw y := by
  unfold val
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Int.cast_le

theorem val_nonneg (x : UInt64) : 0 ≤ val x ↔ 0 ≤ raw x := by
  unfold val
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact_mod_cast h
    · norm_num at h
  · intro h
    exact Or.inl ⟨by exact_mod_cast h, by positivity⟩

theorem val_nonpos (x : UInt64) : val x ≤ 0 ↔ raw x ≤ 0 := by
  unfold val
  rw [div_le_iff₀ (by positivity), zero_mul]
  exact Int.cast_nonpos

theorem max_zero_val (x : UInt64) :
    max 0 (val x) = ((2 ^ 16 * max 0 (raw x) : ℤ) : ℝ) / 2 ^ 32 := by
  rcases le_total 0 (raw x) with h | h
  · rw [max_eq_right ((val_nonneg x).mpr h), max_eq_right h]
    unfold val
    push_cast
    ring
  · rw [max_eq_left ((val_nonpos x).mpr h), max_eq_left h]
    simp

theorem lower_iff (a b x : UInt64) :
    val a * val x + val b ≤ max 0 (val x) ↔
      raw a * raw x + 2 ^ 16 * raw b ≤ 2 ^ 16 * max 0 (raw x) := by
  have e : val a * val x + val b = ((raw a * raw x + 2 ^ 16 * raw b : ℤ) : ℝ) / 2 ^ 32 := by
    unfold val
    push_cast
    ring
  rw [e, max_zero_val, scaled_le]

theorem upper_iff (c d x : UInt64) :
    max 0 (val x) ≤ val c * val x + val d ↔
      2 ^ 16 * max 0 (raw x) ≤ raw c * raw x + 2 ^ 16 * raw d := by
  have e : val c * val x + val d = ((raw c * raw x + 2 ^ 16 * raw d : ℤ) : ℝ) / 2 ^ 32 := by
    unfold val
    push_cast
    ring
  rw [e, max_zero_val, scaled_le]

/-- For `l ≤ u`, the claim holds exactly when the integer tests pass. -/
theorem reluClaim_iff {l u a b c d : UInt64} (hlu : val l ≤ val u) :
    ReluClaim l u a b c d ↔ ReluTests (raw l) (raw u) (raw a) (raw b) (raw c) (raw d) := by
  unfold ReluClaim ReluTests
  rw [relu_claim_iff hlu, lower_iff, lower_iff, upper_iff, upper_iff, val_nonpos, val_nonneg,
    val_nonpos]

/-- The status of `reluBounds` partitions the inputs: 3 exactly for malformed input, 0 exactly for
well-formed input whose claim holds, and 2 exactly for well-formed input whose claim fails. -/
theorem reluStatus_spec (l u a b c d : UInt64) :
    (reluStatus l u a b c d = 3 ↔ ¬ReluWellFormed l u a b c d) ∧
    (reluStatus l u a b c d = 0 ↔ ReluWellFormed l u a b c d ∧ ReluClaim l u a b c d) ∧
    (reluStatus l u a b c d = 2 ↔ ReluWellFormed l u a b c d ∧ ¬ReluClaim l u a b c d) := by
  unfold reluStatus
  by_cases hw : ReluWellFormed l u a b c d <;> by_cases hc : ReluClaim l u a b c d <;>
    simp [hw, hc]

/-! ## The range of a Lipschitz function -/

/-- Soundness: every admissible function lies between the ends at every point of `[0, h]`. -/
theorem admissible_bounds {A B h M : ℝ} {f : ℝ → ℝ} (hf : Admissible A B h M f) {t : ℝ}
    (ht : t ∈ Set.Icc 0 h) : lowerEnd A B h M ≤ f t ∧ f t ≤ upperEnd A B h M := by
  obtain ⟨h0, hh, hL⟩ := hf
  have hh0 : (0 : ℝ) ≤ h := ht.1.trans ht.2
  have e1 := hL t ht 0 ⟨le_rfl, hh0⟩
  have e2 := hL t ht h ⟨hh0, le_rfl⟩
  rw [h0, sub_zero, abs_of_nonneg ht.1] at e1
  rw [hh, abs_of_nonpos (by linarith [ht.2] : t - h ≤ 0)] at e2
  obtain ⟨e1a, e1b⟩ := abs_le.mp e1
  obtain ⟨e2a, e2b⟩ := abs_le.mp e2
  unfold lowerEnd upperEnd
  constructor <;> linarith

/-- A function that is `M`-Lipschitz on all of ℝ with the two values is admissible. -/
theorem admissible_of_global {A B h M : ℝ} {f : ℝ → ℝ} (h0 : f 0 = A) (hh : f h = B)
    (hL : ∀ x y, |f x - f y| ≤ M * |x - y|) : Admissible A B h M f :=
  ⟨h0, hh, fun x _ y _ => hL x y⟩

/-- The upper end is attained, by a function that is `M`-Lipschitz on all of ℝ. -/
theorem upper_attained {A B h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hc : |B - A| ≤ M * h) :
    ∃ f, Admissible A B h M f ∧ (∀ x y, |f x - f y| ≤ M * |x - y|) ∧
      ∃ t ∈ Set.Icc 0 h, f t = upperEnd A B h M := by
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  let f : ℝ → ℝ := fun x => min (A + M * x) (B + M * (h - x))
  have hL : ∀ x y, |f x - f y| ≤ M * |x - y| := by
    intro x y
    refine (abs_min_sub_min_le_max _ _ _ _).trans (le_of_eq ?_)
    rw [show A + M * x - (A + M * y) = M * (x - y) by ring,
      show B + M * (h - x) - (B + M * (h - y)) = M * (y - x) by ring, abs_mul, abs_mul,
      abs_sub_comm y x, abs_of_nonneg hM, max_self]
  have h0 : f 0 = A := by
    simp only [f, mul_zero, add_zero, sub_zero]
    exact min_eq_left (by linarith)
  have hh' : f h = B := by
    simp only [f, sub_self, mul_zero, add_zero]
    exact min_eq_right (by linarith)
  refine ⟨f, admissible_of_global h0 hh' hL, hL, ?_⟩
  rcases hM.eq_or_lt with hM0 | hMp
  · subst hM0
    refine ⟨0, ⟨le_rfl, hh⟩, ?_⟩
    rw [h0]
    unfold upperEnd
    linarith
  · refine ⟨(B - A + M * h) / (2 * M), ⟨?_, ?_⟩, ?_⟩
    · apply div_nonneg <;> linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
    · have ht : M * ((B - A + M * h) / (2 * M)) = (B - A + M * h) / 2 := by
        field_simp
      simp only [f]
      rw [mul_sub, ht]
      unfold upperEnd
      rw [show A + (B - A + M * h) / 2 = (A + B + M * h) / 2 by ring,
        show B + (M * h - (B - A + M * h) / 2) = (A + B + M * h) / 2 by ring, min_self]

/-- The lower end is attained, by a function that is `M`-Lipschitz on all of ℝ. -/
theorem lower_attained {A B h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hc : |B - A| ≤ M * h) :
    ∃ f, Admissible A B h M f ∧ (∀ x y, |f x - f y| ≤ M * |x - y|) ∧
      ∃ t ∈ Set.Icc 0 h, f t = lowerEnd A B h M := by
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  let f : ℝ → ℝ := fun x => max (A - M * x) (B - M * (h - x))
  have hL : ∀ x y, |f x - f y| ≤ M * |x - y| := by
    intro x y
    refine (abs_max_sub_max_le_max _ _ _ _).trans (le_of_eq ?_)
    rw [show A - M * x - (A - M * y) = M * (y - x) by ring,
      show B - M * (h - x) - (B - M * (h - y)) = M * (x - y) by ring, abs_mul, abs_mul,
      abs_sub_comm y x, abs_of_nonneg hM, max_self]
  have h0 : f 0 = A := by
    simp only [f, mul_zero, sub_zero]
    exact max_eq_left (by linarith)
  have hh' : f h = B := by
    simp only [f, sub_self, mul_zero, sub_zero]
    exact max_eq_right (by linarith)
  refine ⟨f, admissible_of_global h0 hh' hL, hL, ?_⟩
  rcases hM.eq_or_lt with hM0 | hMp
  · subst hM0
    refine ⟨0, ⟨le_rfl, hh⟩, ?_⟩
    rw [h0]
    unfold lowerEnd
    linarith
  · refine ⟨(A - B + M * h) / (2 * M), ⟨?_, ?_⟩, ?_⟩
    · apply div_nonneg <;> linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
    · have ht : M * ((A - B + M * h) / (2 * M)) = (A - B + M * h) / 2 := by
        field_simp
      simp only [f]
      rw [mul_sub, ht]
      unfold lowerEnd
      rw [show A - (A - B + M * h) / 2 = (A + B - M * h) / 2 by ring,
        show B - (M * h - (A - B + M * h) / 2) = (A + B - M * h) / 2 by ring, max_self]

/-- Existence: for `h ≥ 0` and `M ≥ 0`, an admissible function exists exactly when
`|B - A| ≤ M h`. -/
theorem exists_admissible_iff {A B h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) :
    (∃ f, Admissible A B h M f) ↔ |B - A| ≤ M * h := by
  constructor
  · rintro ⟨f, h0, hh', hL⟩
    have := hL h ⟨hh, le_rfl⟩ 0 ⟨le_rfl, hh⟩
    rwa [hh', h0, sub_zero, abs_of_nonneg hh] at this
  · intro hc
    obtain ⟨f, hf, _⟩ := upper_attained hh hM hc
    exact ⟨f, hf⟩

/-- The range is sharp: the lower end is the least value and the upper end the greatest value of
the admissible functions on `[0, h]`. -/
theorem range_sharp {A B h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hc : |B - A| ≤ M * h) :
    IsLeast (Values A B h M) (lowerEnd A B h M) ∧
      IsGreatest (Values A B h M) (upperEnd A B h M) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf, _, t, ht, hv⟩ := lower_attained hh hM hc
    exact ⟨f, hf, t, ht, hv⟩
  · rintro v ⟨f, hf, t, ht, rfl⟩
    exact (admissible_bounds hf ht).1
  · obtain ⟨f, hf, _, t, ht, hv⟩ := upper_attained hh hM hc
    exact ⟨f, hf, t, ht, hv⟩
  · rintro v ⟨f, hf, t, ht, rfl⟩
    exact (admissible_bounds hf ht).2

/-- A function with `|f x - f y| ≤ M |x - y|` on all of ℝ, for `M ≥ 0`, is continuous. -/
theorem continuous_of_abs_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ x y, |f x - f y| ≤ M * |x - y|) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM]
    exact hL x y).continuous

/-- For `h ≥ 0`, `M ≥ 0`, and `|B - A| ≤ M h`, the set of values at the points of `[0, h]` of the
admissible functions is the closed interval from `lowerEnd` to `upperEnd`. -/
theorem values_eq {A B h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hc : |B - A| ≤ M * h) :
    Values A B h M = Set.Icc (lowerEnd A B h M) (upperEnd A B h M) := by
  apply Set.Subset.antisymm
  · rintro v ⟨f, hf, t, ht, rfl⟩
    exact admissible_bounds hf ht
  · rintro v ⟨hv1, hv2⟩
    rcases le_total A v with hAv | hvA
    · obtain ⟨f, hf, hL, t, ht, hft⟩ := upper_attained hh hM hc
      have hv : v ∈ Set.Icc (f 0) (f t) := by
        rw [hf.1, hft]
        exact ⟨hAv, hv2⟩
      obtain ⟨s, hs, hfs⟩ :=
        intermediate_value_Icc ht.1 (continuous_of_abs_le hM hL).continuousOn hv
      exact ⟨f, hf, s, ⟨hs.1, hs.2.trans ht.2⟩, hfs⟩
    · obtain ⟨f, hf, hL, t, ht, hft⟩ := lower_attained hh hM hc
      have hv : v ∈ Set.Icc (f t) (f 0) := by
        rw [hf.1, hft]
        exact ⟨hv1, hvA⟩
      obtain ⟨s, hs, hfs⟩ :=
        intermediate_value_Icc' ht.1 (continuous_of_abs_le hM hL).continuousOn hv
      exact ⟨f, hf, s, ⟨hs.1, hs.2.trans ht.2⟩, hfs⟩

/-- The constant function `A` is admissible for `B = A`, `h ≥ 0`, and `M ≥ 0`. -/
theorem admissible_const {A h M : ℝ} (hM : 0 ≤ M) : Admissible A A h M fun _ => A :=
  ⟨rfl, rfl, fun x _ y _ => by simpa using mul_nonneg hM (abs_nonneg (x - y))⟩

/-- Width zero: with `h = 0`, the measurements are compatible exactly when `A = B`, and then
the only value is `A`. -/
theorem width_zero {A B M : ℝ} (hM : 0 ≤ M) :
    ((∃ f, Admissible A B 0 M f) ↔ A = B) ∧ (A = B → Values A B 0 M = {A}) := by
  refine ⟨?_, ?_⟩
  · rw [exists_admissible_iff le_rfl hM, mul_zero, abs_nonpos_iff, sub_eq_zero, eq_comm]
  · intro hAB
    rw [← hAB]
    ext v
    constructor
    · rintro ⟨f, ⟨h0, _, _⟩, t, ht, rfl⟩
      rw [le_antisymm ht.2 ht.1, h0]
      rfl
    · intro hv
      rw [Set.mem_singleton_iff.mp hv]
      exact ⟨fun _ => A, admissible_const hM, 0, ⟨le_rfl, le_rfl⟩, rfl⟩

/-- Slope zero: with `M = 0` and `h ≥ 0`, the measurements are compatible exactly when `A = B`,
and then the only value is `A`. -/
theorem slope_zero {A B h : ℝ} (hh : 0 ≤ h) :
    ((∃ f, Admissible A B h 0 f) ↔ A = B) ∧ (A = B → Values A B h 0 = {A}) := by
  refine ⟨?_, ?_⟩
  · rw [exists_admissible_iff hh le_rfl, zero_mul, abs_nonpos_iff, sub_eq_zero, eq_comm]
  · intro hAB
    rw [← hAB]
    ext v
    constructor
    · rintro ⟨f, ⟨h0, _, hL⟩, t, ht, rfl⟩
      have := hL t ht 0 ⟨le_rfl, hh⟩
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero, h0] at this
      exact this
    · intro hv
      rw [Set.mem_singleton_iff.mp hv]
      exact ⟨fun _ => A, admissible_const le_rfl, 0, ⟨le_rfl, hh⟩, rfl⟩

/-! ## The range on input words -/

theorem raw_bounds (w : UInt64) : -2 ^ 31 ≤ raw w ∧ raw w < 2 ^ 31 := by
  unfold raw
  have := Nat.mod_lt w.toNat (show 2 ^ 32 > 0 by decide)
  split_ifs <;> omega

/-- The lower numerator over `2^33` is the real lower end. -/
theorem lowerNum_div (a b h m : UInt64) :
    (lowerNum a b h m : ℝ) / 2 ^ 33 = lowerEnd (val a) (val b) (val h) (val m) := by
  unfold lowerNum lowerEnd val
  push_cast
  ring

/-- The upper numerator over `2^33` is the real upper end. -/
theorem upperNum_div (a b h m : UInt64) :
    (upperNum a b h m : ℝ) / 2 ^ 33 = upperEnd (val a) (val b) (val h) (val m) := by
  unfold upperNum upperEnd val
  push_cast
  ring

theorem product_bounds (x y : UInt64) :
    -2 ^ 62 ≤ raw x * raw y ∧ raw x * raw y ≤ 2 ^ 62 := by
  obtain ⟨hx1, hx2⟩ := raw_bounds x
  obtain ⟨hy1, hy2⟩ := raw_bounds y
  constructor <;>
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ raw x + 2 ^ 31)
        (by linarith : (0 : ℤ) ≤ 2 ^ 31 - raw y),
      mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ 31 - raw x)
        (by linarith : (0 : ℤ) ≤ raw y + 2 ^ 31),
      mul_nonneg (by linarith : (0 : ℤ) ≤ raw x + 2 ^ 31)
        (by linarith : (0 : ℤ) ≤ raw y + 2 ^ 31),
      mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ 31 - raw x)
        (by linarith : (0 : ℤ) ≤ 2 ^ 31 - raw y)]

theorem lowerNum_bounds (a b h m : UInt64) :
    -2 ^ 63 ≤ lowerNum a b h m ∧ lowerNum a b h m < 2 ^ 63 := by
  have := product_bounds m h
  have := raw_bounds a
  have := raw_bounds b
  unfold lowerNum
  omega

theorem upperNum_bounds (a b h m : UInt64) :
    -2 ^ 63 ≤ upperNum a b h m ∧ upperNum a b h m < 2 ^ 63 := by
  have := product_bounds m h
  have := raw_bounds a
  have := raw_bounds b
  unfold upperNum
  omega

/-- The word of `Int64.ofInt n` read back as an `Int64` has the integer `n`, for `n` in range. -/
theorem word_toInt {n : ℤ} (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) :
    (Int64.ofInt n).toUInt64.toInt64.toInt = n := by
  rw [Int64.toInt64_toUInt64]
  exact Int64.toInt_ofInt_of_le h1 h2

/-- `|B - A| ≤ M h` on the real values is `|B - A| 2^16 ≤ M H` on the integers. -/
theorem abs_val_iff (a b h m : UInt64) :
    |val b - val a| ≤ val m * val h ↔ |raw b - raw a| * 2 ^ 16 ≤ raw m * raw h := by
  have e1 : |val b - val a| = ((|raw b - raw a| * 2 ^ 16 : ℤ) : ℝ) / 2 ^ 32 := by
    unfold val
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 16)]
    push_cast
    ring
  have e2 : val m * val h = ((raw m * raw h : ℤ) : ℝ) / 2 ^ 32 := by
    unfold val
    push_cast
    ring
  rw [e1, e2, scaled_le]

/-- Compatibility of well-formed measurements is `|B - A| ≤ M h` on their real values. -/
theorem compatible_iff {a b h m : UInt64} (hw : RangeWellFormed a b h m) :
    Compatible a b h m ↔ |val b - val a| ≤ val m * val h :=
  exists_admissible_iff hw.2.2.2.2.1 hw.2.2.2.2.2

/-- The result of `lipschitzRange` partitions the inputs by status, with 3 taking precedence,
gives zero ends on failure, and on success gives the words of the signed numerators of the real
ends, which are the least and the greatest values of the admissible functions on `[0, h]`. -/
theorem rangeResult_spec (a b h m : UInt64) :
    ((rangeResult a b h m).1 = 3 ↔ ¬RangeWellFormed a b h m) ∧
    ((rangeResult a b h m).1 = 2 ↔ RangeWellFormed a b h m ∧ ¬Compatible a b h m) ∧
    ((rangeResult a b h m).1 = 0 ↔ RangeWellFormed a b h m ∧ Compatible a b h m) ∧
    ((rangeResult a b h m).1 ≠ 0 →
      (rangeResult a b h m).2.1 = 0 ∧ (rangeResult a b h m).2.2 = 0) ∧
    ((rangeResult a b h m).1 = 0 →
      (rangeResult a b h m).2.1.toInt64.toInt = lowerNum a b h m ∧
      (rangeResult a b h m).2.2.toInt64.toInt = upperNum a b h m ∧
      ((rangeResult a b h m).2.1.toInt64.toInt : ℝ) / 2 ^ 33 =
        lowerEnd (val a) (val b) (val h) (val m) ∧
      ((rangeResult a b h m).2.2.toInt64.toInt : ℝ) / 2 ^ 33 =
        upperEnd (val a) (val b) (val h) (val m) ∧
      IsLeast (Values (val a) (val b) (val h) (val m)) (lowerEnd (val a) (val b) (val h) (val m)) ∧
      IsGreatest (Values (val a) (val b) (val h) (val m))
        (upperEnd (val a) (val b) (val h) (val m))) := by
  unfold rangeResult
  by_cases hw : RangeWellFormed a b h m
  · by_cases hc : Compatible a b h m
    · simp only [hw, hc, ite_true, not_true_eq_false, and_false, and_true, true_and,
        ne_eq, false_implies, iff_false]
      refine ⟨by decide, by decide, fun _ => ?_⟩
      have hl := word_toInt (lowerNum_bounds a b h m).1 (lowerNum_bounds a b h m).2
      have hu := word_toInt (upperNum_bounds a b h m).1 (upperNum_bounds a b h m).2
      refine ⟨hl, hu, by rw [hl, lowerNum_div], by rw [hu, upperNum_div], ?_⟩
      exact range_sharp hw.2.2.2.2.1 hw.2.2.2.2.2 ((compatible_iff hw).mp hc)
    · simp [hw, hc]
  · simp [hw]

#print axioms relu_claim_iff
#print axioms reluClaim_iff
#print axioms reluStatus_spec
#print axioms admissible_bounds
#print axioms exists_admissible_iff
#print axioms upper_attained
#print axioms lower_attained
#print axioms range_sharp
#print axioms values_eq
#print axioms width_zero
#print axioms slope_zero
#print axioms lowerNum_div
#print axioms upperNum_div
#print axioms rangeResult_spec

end Examples.ExactBounds
