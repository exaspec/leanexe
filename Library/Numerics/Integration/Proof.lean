module

public import Library.Numerics.Integration.Program
public import Library.Numerics.Integration.Spec
public import Library.Numerics.LinearAlgebra.Interval.Contraction.Proof
public import Library.Numerics.Polynomial.HornerProof
public import LeanExe.ProofKit.F64UpperWord

@[expose] public section

/-!
Soundness of the panel integrator.  `validNodes_iff` and `validMesh_iff` equate the program's checks
with `ValidNodes` and `ValidMesh`.  `cellWidth_contains` encloses each cell's width, the point 0 for
a cell of length 0.  On valid input whose widths are accepted, `integratePanels` is the quadrature
contractions' `weightedSum` of the arrays of the widths' ends and the cells' intervals with the
remainder 0 (`integratePanels_eq`), so `weightedSum_sound` applied to the widths and to the
numbers `yᵢ` of `integral_panels` gives `integratePanels_sound`, and `weightedSum_ends` with
`prodLow_le` gives the bracket of `[panelLow, panelHigh]`.
-/

namespace Library.Numerics.Integration

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Contraction
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

/-! ### The checks -/

theorem float_le_of {x y : Float} (hx : Finite x.toBits) (hy : Finite y.toBits) :
    decide (x ≤ y) = true ↔ value x.toBits ≤ value y.toBits := by
  rw [decide_eq_true_iff, le_iff_value hx hy]

theorem validNodes_iff {xs : Array Float} {a b : Float} (h : xs.size < 2 ^ 64) :
    validNodes xs a b = true ↔ ValidNodes xs a b := by
  unfold validNodes ValidNodes
  simp only
  rcases Nat.eq_zero_or_pos xs.size with h0 | h0
  · have hz : (xs.size.toUInt64 == 0) = true := by rw [h0]; rfl
    rw [ite_eq_left hz]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hp
    omega
  · rw [ite_eq_right (by rw [Library.Numerics.Polynomial.size_ne_zero h h0]; decide)]
    simp only [Bool.and_eq_true, UInt64.toNat_zero]
    rw [LeanExe.Dialect.loop_and_iff, Library.Numerics.Polynomial.toNat_sub_one h h0]
    have hk : ∀ k, k < xs.size - 1 → (UInt64.ofNat k).toNat = k ∧ (UInt64.ofNat k + 1).toNat = k + 1 :=
      fun k hk => ⟨ofNat_toNat (by omega), by
        rw [UInt64.toNat_add, ofNat_toNat (by omega)]; simp; omega⟩
    constructor
    · rintro ⟨⟨⟨⟨⟨fa, fb⟩, f0⟩, e0⟩, e1⟩, hl⟩
      rw [finite_iff] at fa fb f0
      have fall : ∀ i < xs.size, Finite xs[i]!.toBits := fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact f0
        · have := hl (i - 1) (by omega)
          rw [(hk _ (by omega)).2, show i - 1 + 1 = i by omega, Bool.and_eq_true] at this
          exact (finite_iff _).mp this.1
      refine ⟨h0, fa, fb, fall, (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ f0 fa).mp e0,
        (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ (fall _ (by omega)) fb).mp e1,
        fun i hi => ?_⟩
      have := hl i (by omega)
      rw [(hk i (by omega)).1, (hk i (by omega)).2, Bool.and_eq_true] at this
      exact (float_le_of (fall i (by omega)) (fall (i + 1) hi)).mp this.2
    · rintro ⟨-, fa, fb, fall, e0, e1, hl⟩
      refine ⟨⟨⟨⟨⟨(finite_iff _).mpr fa, (finite_iff _).mpr fb⟩, (finite_iff _).mpr (fall 0 h0)⟩,
        (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ (fall 0 h0) fa).mpr e0⟩,
        (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ (fall _ (by omega)) fb).mpr e1⟩,
        fun k hk' => ?_⟩
      rw [(hk k hk').1, (hk k hk').2, Bool.and_eq_true]
      exact ⟨(finite_iff _).mpr (fall (k + 1) (by omega)),
        (float_le_of (fall k (by omega)) (fall (k + 1) (by omega))).mpr (hl k (by omega))⟩

theorem validMesh_iff {xs flo fhi : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64) :
    validMesh xs flo fhi a b = true ↔ ValidMesh xs flo fhi a b := by
  unfold validMesh ValidMesh
  simp only
  by_cases hs : (xs.size.toUInt64 == flo.size.toUInt64 + 1 && fhi.size.toUInt64 == flo.size.toUInt64) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, validNodes_iff h1, LeanExe.Dialect.loop_and_iff,
      toNat_toUInt64 h2]
    simp only [Bool.and_eq_true] at hs
    obtain ⟨e1, e2⟩ := hs
    have hfh : fhi.size = flo.size := size_eq_of_toUInt64 h3 h2 e2
    have hmod : xs.size = (flo.size + 1) % 2 ^ 64 := by
      have := congrArg UInt64.toNat (beq_iff_eq.mp e1)
      rw [toNat_toUInt64 h1, UInt64.toNat_add, toNat_toUInt64 h2] at this
      simpa using this
    constructor
    · rintro ⟨hN, hF⟩
      have hxs : xs.size = flo.size + 1 := by
        have h0 := hN.1
        rcases Nat.lt_or_ge (flo.size + 1) (2 ^ 64) with hl | hl
        · rw [hmod, Nat.mod_eq_of_lt hl]
        · have : flo.size + 1 = 2 ^ 64 := by omega
          rw [hmod, this, Nat.mod_self] at h0
          omega
      refine ⟨hxs, hfh, hN, fun i hi => ?_⟩
      have := hF i hi
      rw [ofNat_toNat (hi.trans h2)] at this
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨f1, f2⟩, l⟩ := this
      rw [finite_iff] at f1 f2
      exact ⟨f1, f2, (float_le_of f1 f2).mp l⟩
    · rintro ⟨-, -, hN, hF⟩
      refine ⟨hN, fun k hk => ?_⟩
      rw [ofNat_toNat (hk.trans h2)]
      obtain ⟨f1, f2, l⟩ := hF k hk
      simp only [Bool.and_eq_true]
      exact ⟨⟨(finite_iff _).mpr f1, (finite_iff _).mpr f2⟩, (float_le_of f1 f2).mpr l⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hxs hfh _ _
    apply hs
    simp only [Bool.and_eq_true]
    refine ⟨?_, by rw [hfh]; simp⟩
    rw [hxs]
    simp

/-! ### The widths -/

/-- An accepted width interval of a cell with finite ends contains the cell's width. -/
theorem cellWidth_contains {x y : Float} (hx : Finite x.toBits) (hy : Finite y.toBits)
    (h : (cellWidth x y).status = 0) :
    Contains (cellWidth x y) (value y.toBits - value x.toBits) := by
  unfold cellWidth at h ⊢
  by_cases he : (x == y) = true
  · rw [ite_eq_left he] at h ⊢
    have ev := (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ hx hy).mp he
    rw [ev, sub_self]
    exact ⟨rfl, zero_lit_value.1, zero_lit_value.1, zero_lit_value.2.le, zero_lit_value.2.ge⟩
  · rw [ite_eq_right he] at h ⊢
    obtain ⟨-, -, hs⟩ := sub_sound h
    exact hs _ _ ⟨rfl, hy, hy, le_rfl, le_rfl⟩ ⟨rfl, hx, hx, le_rfl, le_rfl⟩

theorem widthsOk_iff {xs : Array Float} {n : UInt64} :
    widthsOk xs n = true ↔
      ∀ k < n.toNat, (cellWidth xs[k]! xs[k + 1]!).status = 0 := by
  unfold widthsOk
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have h1 : (UInt64.ofNat k).toNat = k := ofNat_toNat (by have := n.toNat_lt; simp at this; omega)
  have h2 : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, h1]; have := n.toNat_lt; simp at this ⊢; omega
  rw [h1, h2, beq_iff_eq]

/-! ### The result -/

theorem ofNat_succ_toNat {k : ℕ} (hk : k + 1 < 2 ^ 64) : (UInt64.ofNat k + 1).toNat = k + 1 := by
  rw [UInt64.toNat_add, ofNat_toNat (by omega)]
  simp
  omega

/-- The array of the lower ends of the widths' intervals of the first `n` cells. -/
abbrev widthLo (xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (cellWidth xs[i.toNat]! xs[(i + 1).toNat]!).lo

/-- The array of the upper ends of the widths' intervals of the first `n` cells. -/
abbrev widthHi (xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (cellWidth xs[i.toNat]! xs[(i + 1).toNat]!).hi

theorem widthLo_get {xs : Array Float} {n : UInt64} {j : ℕ} (hj : j < n.toNat) :
    (widthLo xs n)[j]! = (cellWidth xs[j]! xs[j + 1]!).lo := by
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [widthLo, LeanExe.Dialect.build_get hj, ofNat_toNat (by omega), ofNat_succ_toNat (by omega)]

theorem widthHi_get {xs : Array Float} {n : UInt64} {j : ℕ} (hj : j < n.toNat) :
    (widthHi xs n)[j]! = (cellWidth xs[j]! xs[j + 1]!).hi := by
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [widthHi, LeanExe.Dialect.build_get hj, ofNat_toNat (by omega), ofNat_succ_toNat (by omega)]

/-- On valid input with accepted widths, the arrays of the widths' ends and the cells' intervals
are valid input of `weightedSum` with the remainder 0, and each width lies between its ends. -/
theorem widths_valid {xs flo fhi : Array Float} {a b : Float} (h2 : flo.size < 2 ^ 64)
    (hV : ValidMesh xs flo fhi a b)
    (hw : ∀ k < flo.size, (cellWidth xs[k]! xs[k + 1]!).status = 0) :
    ValidSum (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64) flo fhi 0.0 ∧
      ∀ j < flo.size, value (widthLo xs flo.size.toUInt64)[j]!.toBits ≤ width xs j ∧
        width xs j ≤ value (widthHi xs flo.size.toUInt64)[j]!.toBits := by
  obtain ⟨hxs, hfh, hN, hF⟩ := hV
  have hsz : (widthLo xs flo.size.toUInt64).size = flo.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  have hsz' : (widthHi xs flo.size.toUInt64).size = flo.size := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  have hc : ∀ j < flo.size, Contains (cellWidth xs[j]! xs[j + 1]!) (width xs j) := fun j hj =>
    cellWidth_contains (hN.2.2.2.1 j (by omega)) (hN.2.2.2.1 (j + 1) (by omega)) (hw j hj)
  have hget : ∀ j < flo.size, (widthLo xs flo.size.toUInt64)[j]! = (cellWidth xs[j]! xs[j + 1]!).lo ∧
      (widthHi xs flo.size.toUInt64)[j]! = (cellWidth xs[j]! xs[j + 1]!).hi := fun j hj =>
    ⟨widthLo_get (by rw [toNat_toUInt64 h2]; exact hj),
      widthHi_get (by rw [toNat_toUInt64 h2]; exact hj)⟩
  refine ⟨⟨by rw [hsz, hsz'], by rw [hsz], by rw [hsz, hfh], zero_lit_value.1,
    zero_lit_value.2.ge, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [hsz] at hj
    obtain ⟨e1, e2⟩ := hget j hj
    obtain ⟨-, f1, f2, l1, l2⟩ := hc j hj
    obtain ⟨f3, f4, l3⟩ := hF j hj
    rw [e1, e2]
    exact ⟨f1, f2, f3, f4, l1.trans l2, l3⟩
  · obtain ⟨e1, e2⟩ := hget j hj
    obtain ⟨-, -, -, l1, l2⟩ := hc j hj
    rw [e1, e2]
    exact ⟨l1, l2⟩

theorem integratePanels_eq (xs flo fhi : Array Float) (a b : Float) :
    integratePanels xs flo fhi a b =
      if validMesh xs flo fhi a b then
        if widthsOk xs flo.size.toUInt64 then
          weightedSum (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64) flo fhi 0.0
        else ⟨1, 0.0, 0.0⟩
      else ⟨3, 0.0, 0.0⟩ := rfl

/-- On valid input with accepted widths, `integratePanels` is the weighted sum of the widths and
the cells' intervals, and that weighted sum's input is valid. -/
theorem integratePanels_of_valid {xs flo fhi : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64) (hv : validMesh xs flo fhi a b = true)
    (hw : widthsOk xs flo.size.toUInt64 = true) :
    integratePanels xs flo fhi a b =
        weightedSum (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64) flo fhi 0.0 ∧
      validSum (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64) flo fhi 0.0 =
        true := by
  have hV := (validMesh_iff h1 h2 h3).mp hv
  have hw' := widthsOk_iff.mp hw
  rw [toNat_toUInt64 h2] at hw'
  obtain ⟨hVS, -⟩ := widths_valid h2 hV hw'
  have hs : (widthLo xs flo.size.toUInt64).size < 2 ^ 64 := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
  have hs' : (widthHi xs flo.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
  exact ⟨by rw [integratePanels_eq, ite_eq_left hv, ite_eq_left hw],
    (validSum_iff hs hs' h2 h3).mpr hVS⟩

/-- The status of `integratePanels` is 0, 1, or 3, and it is 3 exactly when the input check fails,
for arrays of fewer than `2^64` elements. -/
theorem integratePanels_status {xs flo fhi : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64) :
    let res := integratePanels xs flo fhi a b
    (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
      (res.status = 3 ↔ ¬ValidMesh xs flo fhi a b) := by
  dsimp only
  rw [← validMesh_iff h1 h2 h3]
  cases hv : validMesh xs flo fhi a b
  · rw [integratePanels_eq, hv]
    simp
  · cases hw : widthsOk xs flo.size.toUInt64
    · rw [integratePanels_eq, hv, hw]
      simp
    · obtain ⟨e, hvs⟩ := integratePanels_of_valid h1 h2 h3 hv hw
      rw [e]
      have hs := weightedSum_status (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64)
        flo fhi 0.0
      simp only [not_true_eq_false, iff_false]
      rcases hs.1 with h | h | h
      · exact ⟨.inl h, by rw [h]; decide⟩
      · exact ⟨.inr (.inl h), by rw [h]; decide⟩
      · exact absurd (hs.2.mp h) (by rw [hvs]; decide)

/-- An accepted result comes from valid input whose widths are accepted, and is the weighted sum. -/
theorem integratePanels_accepted {xs flo fhi : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h : (integratePanels xs flo fhi a b).status = 0) :
    validMesh xs flo fhi a b = true ∧ widthsOk xs flo.size.toUInt64 = true ∧
      integratePanels xs flo fhi a b =
        weightedSum (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64) flo fhi 0.0 := by
  cases hv : validMesh xs flo fhi a b
  · rw [integratePanels_eq, hv] at h; simp at h
  · cases hw : widthsOk xs flo.size.toUInt64
    · rw [integratePanels_eq, hv, hw] at h; simp at h
    · exact ⟨rfl, rfl, (integratePanels_of_valid h1 h2 h3 hv hw).1⟩

/-- **Soundness.**  An accepted result comes from valid input and contains the integral over
`[a, b]` of every `f` that is integrable there and lies in `[flo[i], fhi[i]]` on each cell of
positive length. -/
theorem integratePanels_sound {xs flo fhi : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h : (integratePanels xs flo fhi a b).status = 0) :
    ValidMesh xs flo fhi a b ∧
      ∀ f : ℝ → ℝ, IntervalIntegrable f volume (value a.toBits) (value b.toBits) →
        CellBounds f xs flo fhi →
          Contains (integratePanels xs flo fhi a b)
            (∫ t in (value a.toBits)..(value b.toBits), f t) := by
  obtain ⟨hv, hw, e⟩ := integratePanels_accepted h1 h2 h3 h
  have hV := (validMesh_iff h1 h2 h3).mp hv
  refine ⟨hV, fun f hf hcb => ?_⟩
  have hw' := widthsOk_iff.mp hw
  rw [toNat_toUInt64 h2] at hw'
  obtain ⟨-, hwb⟩ := widths_valid h2 hV hw'
  rw [e] at h ⊢
  have hs : (widthLo xs flo.size.toUInt64).size = flo.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  have hs' : (widthHi xs flo.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
  obtain ⟨-, hc⟩ := weightedSum_sound (by rw [hs]; exact h2) hs' h2 h3 h
  obtain ⟨y, hy, hI⟩ := integral_panels hV hf hcb
  have hj : ∀ j : Fin (widthLo xs flo.size.toUInt64).size, j.val < flo.size := fun j =>
    lt_of_lt_of_eq j.isLt hs
  refine hc (fun j => width xs j.val) (⟨fun j => (hwb j.val (hj j)).1,
    fun j => (hwb j.val (hj j)).2⟩) (fun j => y j.val)
    ⟨fun j => (hy j.val (hj j)).1, fun j => (hy j.val (hj j)).2⟩ _ ?_
  have hdot : (fun j : Fin (widthLo xs flo.size.toUInt64).size => width xs j.val) ⬝ᵥ
      (fun j => y j.val) = ∑ i ∈ Finset.range flo.size, width xs i * y i := by
    simp only [dotProduct]
    rw [Fin.sum_univ_eq_sum_range (fun i => width xs i * y i), hs]
  rw [hdot, ← hI, sub_self, abs_zero, zero_lit_value.2]

/-- **The bracket.**  The ends of an accepted result lie at or beyond `panelLow` and `panelHigh`,
and they are finite and ordered. -/
theorem integratePanels_ends {xs flo fhi : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h : (integratePanels xs flo fhi a b).status = 0) :
    let res := integratePanels xs flo fhi a b
    Finite res.lo.toBits ∧ Finite res.hi.toBits ∧ value res.lo.toBits ≤ value res.hi.toBits ∧
      value res.lo.toBits ≤ panelLow xs flo ∧ panelHigh xs flo fhi ≤ value res.hi.toBits := by
  dsimp only
  obtain ⟨hv, hw, e⟩ := integratePanels_accepted h1 h2 h3 h
  have hV := (validMesh_iff h1 h2 h3).mp hv
  have hw' := widthsOk_iff.mp hw
  rw [toNat_toUInt64 h2] at hw'
  obtain ⟨⟨-, -, -, -, -, hall⟩, hwb⟩ := widths_valid h2 hV hw'
  have hs : (widthLo xs flo.size.toUInt64).size = flo.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  have hs' : (widthHi xs flo.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
  rw [e] at h ⊢
  obtain ⟨f1, f2, o, l, u⟩ := weightedSum_ends (by rw [hs]; exact h2) hs' h2 h3 h
  set W1 := widthLo xs flo.size.toUInt64
  set W2 := widthHi xs flo.size.toUInt64
  have eL : sumLow (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) _
  have eU : sumHigh (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) _
  rw [zero_lit_value.2, sub_zero, eL] at l
  rw [zero_lit_value.2, add_zero, eU] at u
  refine ⟨f1, f2, o, l.trans ?_, le_trans ?_ u⟩
  · refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact prodLow_le (hwb j hj').1 (hwb j hj').2 le_rfl (hall j (by rw [hs]; exact hj')).2.2.2.2.2
  · refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact le_prodHigh (hwb j hj').1 (hwb j hj').2 (hall j (by rw [hs]; exact hj')).2.2.2.2.2 le_rfl

end Library.Numerics.Integration
