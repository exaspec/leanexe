module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Spec
public import Library.Numerics.LinearAlgebra.Interval.Proof

@[expose] public section

/-!
Soundness of the interval affine maps.  A row of the program, `rowDot` on the weights from
`i n`, equals the loop `dotLoop` of the interval dot product on the row's own array
`row W n i` (`rowDot_eq`), so the theorems of the interval family apply to each row unchanged.
`validMatVec_iff` and `validAffine_iff` equate the program's checks with `ValidMatVec` and
`ValidAffine`, and `collect_spec` states the status and the ends of the result that `collect`
assembles from the rows.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Affine

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

/-! ### Rows as arrays -/

/-- The `n` elements of `xs` from `off`, as an array. -/
def rowArr (xs : Array Float) (off n : ℕ) : Array Float :=
  Array.ofFn fun j : Fin n => xs[off + j.val]!

theorem rowArr_size (xs : Array Float) (off n : ℕ) : (rowArr xs off n).size = n := by
  simp [rowArr]

theorem rowArr_get (xs : Array Float) (off : ℕ) {n j : ℕ} (h : j < n) :
    (rowArr xs off n)[j]! = xs[off + j]! := by
  simp [rowArr, h]

theorem rowArr_self {xs : Array Float} {n : ℕ} (h : xs.size = n) : rowArr xs 0 n = xs := by
  refine Array.ext (by rw [rowArr_size, h]) fun j h1 h2 => ?_
  have := rowArr_get xs 0 (show j < n by rwa [rowArr_size] at h1)
  rw [zero_add, getElem!_pos xs j h2, getElem!_pos _ j h1] at this
  exact this

theorem rowArr_extract {xs : Array Float} {off n : ℕ} (h : off + n ≤ xs.size) :
    rowArr xs off n = xs.extract off (off + n) := by
  refine Array.ext (by simp [rowArr_size]; omega) fun j h1 h2 => ?_
  have hj : j < n := by rwa [rowArr_size] at h1
  have := rowArr_get xs off hj
  rw [getElem!_pos _ j h1] at this
  rw [this, Array.getElem_extract, getElem!_pos]

/-- Row `i` of a matrix of `n` columns stored by rows. -/
def row (W : Array Float) (n i : ℕ) : Array Float := rowArr W (i * n) n

/-- **A row of the program is the loop of the interval dot product on the row.** -/
theorem rowDot_eq (W lo hi : Array Float) (off zoff n : UInt64)
    (h1 : off.toNat + n.toNat < 2 ^ 64) (h2 : zoff.toNat + n.toNat < 2 ^ 64) :
    rowDot W lo hi off zoff n = dotLoop (rowArr W off.toNat n.toNat)
      (rowArr lo zoff.toNat n.toNat) (rowArr hi zoff.toNat n.toNat) := by
  unfold rowDot dotLoop
  rw [rowArr_size, show n.toNat.toUInt64 = n by simp]
  apply LeanExe.Dialect.loop_congr
  intro k hk s
  have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have e1 : (off + UInt64.ofNat k).toNat = off.toNat + k := by
    rw [UInt64.toNat_add, hk']; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (zoff + UInt64.ofNat k).toNat = zoff.toNat + k := by
    rw [UInt64.toNat_add, hk']; exact Nat.mod_eq_of_lt (by omega)
  simp only [e1, e2, hk', rowArr_get _ _ hk]

theorem offset_toNat {i n : ℕ} (hi : i < 2 ^ 32) (hn : n < 2 ^ 32) :
    (UInt64.ofNat i * UInt64.ofNat n).toNat = i * n := by
  rw [UInt64.toNat_mul, ofNat_toNat (by omega), ofNat_toNat (by omega)]
  exact Nat.mod_eq_of_lt (by nlinarith)

/-- Row `i < m` of the program on a box of `n` intervals is the loop on `row W n i`. -/
theorem rowDot_row {W lo hi : Array Float} {m n i : ℕ} (hm : m < 2 ^ 32) (hn : n < 2 ^ 32)
    (hix : i < m) (hl : lo.size = n) (hh : hi.size = n) :
    rowDot W lo hi (UInt64.ofNat i * UInt64.ofNat n) 0 (UInt64.ofNat n) =
      dotLoop (row W n i) lo hi := by
  have hn' : (UInt64.ofNat n).toNat = n := ofNat_toNat (by omega)
  have ho := offset_toNat (lt_trans hix hm) hn
  rw [rowDot_eq _ _ _ _ _ _ (by rw [ho, hn']; nlinarith) (by simp [hn']; omega), ho, hn',
    show (0 : UInt64).toNat = 0 from rfl, rowArr_self hl, rowArr_self hh]
  rfl

theorem row_size (W : Array Float) (n i : ℕ) : (row W n i).size = n := rowArr_size _ _ _

/-- The values of row `i` are row `i` of the matrix. -/
theorem vec_row {W : Array Float} {m n i : ℕ} (hi : i < m) :
    vec n (row W n i) = mat m n W ⟨i, hi⟩ := by
  funext j
  simp only [vec, row, mat, rowArr_get W (i * n) j.isLt]

/-! ### The checks -/

theorem allFinite_iff {xs : Array Float} (h : xs.size < 2 ^ 64) :
    allFinite xs = true ↔ ∀ k < xs.size, Finite xs[k]!.toBits := by
  unfold allFinite
  rw [LeanExe.Dialect.loop_and_iff, toNat_toUInt64 h]
  refine ⟨fun H k hk => ?_, fun H k hk => ?_⟩
  · have := H k hk
    rwa [ofNat_toNat (hk.trans h), finite_iff] at this
  · rw [ofNat_toNat (hk.trans h), finite_iff]
    exact H k hk

theorem validBox_iff {lo hi : Array Float} {n : UInt64} (hl : lo.size < 2 ^ 64)
    (hh : hi.size < 2 ^ 64) :
    validBox lo hi n = true ↔ lo.size = n.toNat ∧ hi.size = n.toNat ∧
      ∀ j < n.toNat, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧
        value lo[j]!.toBits ≤ value hi[j]!.toBits := by
  unfold validBox
  have hsz : ∀ a : ℕ, a < 2 ^ 64 → ((a.toUInt64 == n) = true ↔ a = n.toNat) := by
    intro a ha
    rw [beq_iff_eq]
    constructor
    · intro e; rw [← e, toNat_toUInt64 ha]
    · intro e; rw [e]; simp
  by_cases hs : (lo.size.toUInt64 == n && hi.size.toUInt64 == n) = true
  · rw [ite_eq_left hs, LeanExe.Dialect.loop_and_iff]
    simp only [Bool.and_eq_true] at hs
    have e1 := (hsz _ hl).mp hs.1
    have e2 := (hsz _ hh).mp hs.2
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    refine ⟨fun H => ⟨e1, e2, fun j hj => ?_⟩, fun ⟨_, _, H⟩ k hk => ?_⟩
    · have := H j hj
      rw [ofNat_toNat (hj.trans hn)] at this
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨fl, fh⟩, hle⟩ := this
      rw [finite_iff] at fl fh
      exact ⟨fl, fh, (le_iff_value fl fh).mp (of_decide_eq_true hle)⟩
    · rw [ofNat_toNat (hk.trans hn)]
      obtain ⟨fl, fh, hle⟩ := H k hk
      simp only [Bool.and_eq_true]
      exact ⟨⟨(finite_iff _).mpr fl, (finite_iff _).mpr fh⟩,
        decide_eq_true ((le_iff_value fl fh).mpr hle)⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro e1 e2 _
    apply hs
    simp only [Bool.and_eq_true]
    exact ⟨(hsz _ hl).mpr e1, (hsz _ hh).mpr e2⟩

theorem validMatVec_iff {W lo hi : Array Float} {m n : UInt64} (hw : W.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) :
    validMatVec W lo hi m n = true ↔ ValidMatVec W lo hi m.toNat n.toNat := by
  unfold validMatVec ValidMatVec
  by_cases hs : (m < 4294967296 && n < 4294967296 && W.size.toUInt64 == m * n) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, allFinite_iff hw, validBox_iff hl hh]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    obtain ⟨⟨hm, hn⟩, he⟩ := hs
    have hm' : m.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hm
    have hn' : n.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hn
    have hmn : (m * n).toNat = m.toNat * n.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)
    have hW : W.size = m.toNat * n.toNat := by
      rw [← hmn, ← he, toNat_toUInt64 hw]
    rw [hW]
    constructor
    · rintro ⟨hf, hl', hh', hb⟩
      exact ⟨hm', hn', rfl, hl', hh', hf, hb⟩
    · rintro ⟨-, -, -, hl', hh', hf, hb⟩
      exact ⟨hf, hl', hh', hb⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hm, hn, hW, -⟩
    apply hs
    have hmn : (m * n).toNat = m.toNat * n.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨by simpa [UInt64.lt_iff_toNat_lt] using hm, by simpa [UInt64.lt_iff_toNat_lt] using hn⟩,
      ?_⟩
    apply UInt64.toNat_inj.mp
    rw [toNat_toUInt64 hw, hmn, hW]

theorem validAffine_iff {W b lo hi : Array Float} {m n : UInt64} (hw : W.size < 2 ^ 64)
    (hb : b.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) :
    validAffine W b lo hi m n = true ↔ ValidAffine W b lo hi m.toNat n.toNat := by
  unfold validAffine ValidAffine
  have hsz : (b.size.toUInt64 == m) = true ↔ b.size = m.toNat := by
    rw [beq_iff_eq]
    constructor
    · intro e; rw [← e, toNat_toUInt64 hb]
    · intro e; rw [e]; simp
  by_cases hs : (b.size.toUInt64 == m) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, validMatVec_iff hw hl hh, allFinite_iff hb]
    have e := hsz.mp hs
    rw [e]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, rfl, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨-, e, -⟩
    exact hs (hsz.mpr e)

/-! ### The assembly of the rows -/

/-- `collect` accepts exactly when every row is accepted, and then returns the rows' ends in two
arrays of length `m`; otherwise it returns status 1 with empty arrays. -/
theorem collect_spec (rows : Array Interval) (m : UInt64) :
    ((collect rows m).status = 0 ↔ ∀ i < m.toNat, rows[i]!.status = 0) ∧
      ((collect rows m).status = 0 ∨ (collect rows m).status = 1) ∧
      ((collect rows m).status = 0 → (collect rows m).lo.size = m.toNat ∧
        (collect rows m).hi.size = m.toNat ∧
        ∀ i < m.toNat, (collect rows m).lo[i]! = rows[i]!.lo ∧ (collect rows m).hi[i]! = rows[i]!.hi) ∧
      ((collect rows m).status ≠ 0 → (collect rows m).lo = #[] ∧ (collect rows m).hi = #[]) := by
  have hloop : (LeanExe.loop m true fun i ok => ok && rows[i.toNat]!.status == 0) = true ↔
      ∀ i < m.toNat, rows[i]!.status = 0 := by
    rw [LeanExe.Dialect.loop_and_iff]
    refine forall₂_congr fun i hi => ?_
    rw [ofNat_toNat (hi.trans m.toNat_lt), beq_iff_eq]
  unfold collect
  by_cases h : (LeanExe.loop m true fun i ok => ok && rows[i.toNat]!.status == 0) = true
  · rw [ite_eq_left h]
    refine ⟨⟨fun _ => hloop.mp h, fun _ => rfl⟩, Or.inl rfl, fun _ => ⟨?_, ?_, fun i hi => ?_⟩,
      fun h0 => absurd rfl h0⟩
    · exact LeanExe.Dialect.build_size _ _
    · exact LeanExe.Dialect.build_size _ _
    · constructor <;> simp [LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
  · rw [ite_eq_right h]
    exact ⟨⟨fun h0 => absurd h0 (by decide), fun H => absurd (hloop.mpr H) h⟩, Or.inr rfl,
      fun h0 => absurd h0 (by decide), fun _ => ⟨rfl, rfl⟩⟩

/-- The rows of `intervalMatVec`. -/
def matRows (W lo hi : Array Float) (m n : UInt64) : Array Interval :=
  LeanExe.build m fun i => rowDot W lo hi (i * n) 0 n

/-- The rows of `intervalAffine`. -/
def affRows (W b lo hi : Array Float) (m n : UInt64) : Array Interval :=
  LeanExe.build m fun i => add (rowDot W lo hi (i * n) 0 n) (point b[i.toNat]!)

theorem intervalMatVec_eq (W lo hi : Array Float) (m n : UInt64) :
    intervalMatVec W lo hi m n =
      if validMatVec W lo hi m n then collect (matRows W lo hi m n) m else ⟨3, #[], #[]⟩ := rfl

theorem intervalAffine_eq (W b lo hi : Array Float) (m n : UInt64) :
    intervalAffine W b lo hi m n =
      if validAffine W b lo hi m n then collect (affRows W b lo hi m n) m else ⟨3, #[], #[]⟩ := rfl

/-- Row `i < m` of `matRows` for valid input is the loop of the interval dot product on row `i`. -/
theorem matRows_get {W lo hi : Array Float} {m n : UInt64} (hv : ValidMatVec W lo hi m.toNat n.toNat)
    {i : ℕ} (hix : i < m.toNat) : (matRows W lo hi m n)[i]! = dotLoop (row W n.toNat i) lo hi := by
  obtain ⟨hm, hn, -, hl, hh, -⟩ := hv
  rw [matRows, LeanExe.Dialect.build_get hix, ← rowDot_row hm hn hix hl hh, UInt64.ofNat_toNat]

theorem affRows_get {W b lo hi : Array Float} {m n : UInt64}
    (hv : ValidAffine W b lo hi m.toNat n.toNat) {i : ℕ} (hix : i < m.toNat) :
    (affRows W b lo hi m n)[i]! = add (dotLoop (row W n.toNat i) lo hi) (point b[i]!) := by
  obtain ⟨⟨hm, hn, -, hl, hh, -⟩, -⟩ := hv
  rw [affRows, LeanExe.Dialect.build_get hix, ← rowDot_row hm hn hix hl hh, UInt64.ofNat_toNat,
    ofNat_toNat (hix.trans m.toNat_lt)]

/-! ### Statuses -/

theorem intervalMatVec_status (W lo hi : Array Float) (m n : UInt64) :
    ((intervalMatVec W lo hi m n).status = 0 ∨ (intervalMatVec W lo hi m n).status = 1 ∨
        (intervalMatVec W lo hi m n).status = 3) ∧
      ((intervalMatVec W lo hi m n).status = 3 ↔ validMatVec W lo hi m n = false) ∧
      ((intervalMatVec W lo hi m n).status ≠ 0 →
        (intervalMatVec W lo hi m n).lo = #[] ∧ (intervalMatVec W lo hi m n).hi = #[]) := by
  rw [intervalMatVec_eq]
  cases hv : validMatVec W lo hi m n
  · simp
  · obtain ⟨-, h01, -, hne⟩ := collect_spec (matRows W lo hi m n) m
    simp only [ite_true, Bool.true_eq_false, iff_false]
    refine ⟨?_, ?_, hne⟩ <;> rcases h01 with h | h <;> simp [h]

theorem intervalAffine_status (W b lo hi : Array Float) (m n : UInt64) :
    ((intervalAffine W b lo hi m n).status = 0 ∨ (intervalAffine W b lo hi m n).status = 1 ∨
        (intervalAffine W b lo hi m n).status = 3) ∧
      ((intervalAffine W b lo hi m n).status = 3 ↔ validAffine W b lo hi m n = false) ∧
      ((intervalAffine W b lo hi m n).status ≠ 0 →
        (intervalAffine W b lo hi m n).lo = #[] ∧ (intervalAffine W b lo hi m n).hi = #[]) := by
  rw [intervalAffine_eq]
  cases hv : validAffine W b lo hi m n
  · simp
  · obtain ⟨-, h01, -, hne⟩ := collect_spec (affRows W b lo hi m n) m
    simp only [ite_true, Bool.true_eq_false, iff_false]
    refine ⟨?_, ?_, hne⟩ <;> rcases h01 with h | h <;> simp [h]

/-! ### Soundness -/

/-- An accepted row contains `(W z)ᵢ` for every `z` of the box. -/
theorem row_contains {W lo hi : Array Float} {m n i : ℕ} (hix : i < m) (hn : n < 2 ^ 64)
    (hs : (dotLoop (row W n i) lo hi).status = 0) {z : Fin n → ℝ}
    (hz : z ∈ Set.Icc (vec n lo) (vec n hi)) :
    Contains (dotLoop (row W n i) lo hi) ((mat m n W *ᵥ z) ⟨i, hix⟩) := by
  have hc := loop_sound (row W n i) lo hi (by rw [row_size]; exact hn) hs
    (fun j => if h : j < n then z ⟨j, h⟩ else 0) fun j hj => by
      rw [row_size] at hj
      simp only [hj, dite_true]
      exact ⟨hz.1 ⟨j, hj⟩, hz.2 ⟨j, hj⟩⟩
  rw [row_size, ← dot_eq_range, vec_row hix] at hc
  exact hc

/-- The lower ends of a valid box are a point of the box. -/
theorem vec_le_box {W lo hi : Array Float} {m n : ℕ} (hV : ValidMatVec W lo hi m n) :
    vec n lo ∈ Set.Icc (vec n lo) (vec n hi) :=
  ⟨le_refl _, fun j => (hV.2.2.2.2.2.2 j.val j.isLt).2.2⟩

/-- The output arrays of an accepted result hold the rows' ends. -/
theorem out_get {rows : Array Interval} {m : UInt64} (h : (collect rows m).status = 0) {i : ℕ}
    (hix : i < m.toNat) :
    (collect rows m).lo[i]! = rows[i]!.lo ∧ (collect rows m).hi[i]! = rows[i]!.hi :=
  ((collect_spec rows m).2.2.1 h).2.2 i hix

/-- **Soundness of the matrix-vector map.**  An accepted result comes from valid input, has
output arrays of `m` finite ends, and contains every coordinate of `W z` for every `z` of the box,
all at once. -/
theorem intervalMatVec_sound {W lo hi : Array Float} {m n : UInt64} (hw : W.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (h : (intervalMatVec W lo hi m n).status = 0) :
    let r := intervalMatVec W lo hi m n
    ValidMatVec W lo hi m.toNat n.toNat ∧ r.lo.size = m.toNat ∧ r.hi.size = m.toNat ∧
      (∀ i < m.toNat, Finite r.lo[i]!.toBits ∧ Finite r.hi[i]!.toBits) ∧
      ∀ z ∈ Set.Icc (vec n.toNat lo) (vec n.toNat hi),
        mat m.toNat n.toNat W *ᵥ z ∈ Set.Icc (vec m.toNat r.lo) (vec m.toNat r.hi) := by
  intro r
  by_cases hv : validMatVec W lo hi m n = true
  · have hV := (validMatVec_iff hw hl hh).mp hv
    have hr : r = collect (matRows W lo hi m n) m := by
      show intervalMatVec W lo hi m n = _
      rw [intervalMatVec_eq, ite_eq_left hv]
    have h' : (collect (matRows W lo hi m n) m).status = 0 := by rw [← hr]; exact h
    rw [hr]
    obtain ⟨hacc, -, hshape, -⟩ := collect_spec (matRows W lo hi m n) m
    have hrows := hacc.mp h'
    obtain ⟨s1, s2, -⟩ := hshape h'
    have hrow : ∀ i (hix : i < m.toNat), (dotLoop (row W n.toNat i) lo hi).status = 0 := by
      intro i hix
      rw [← matRows_get hV hix]
      exact hrows i hix
    refine ⟨hV, s1, s2, fun i hix => ?_, fun z hz => ⟨fun i => ?_, fun i => ?_⟩⟩
    · obtain ⟨e1, e2⟩ := out_get h' hix
      have hc := row_contains hix n.toNat_lt (hrow i hix) (vec_le_box hV)
      rw [e1, e2, matRows_get hV hix]
      exact ⟨hc.2.1, hc.2.2.1⟩
    · obtain ⟨e1, -⟩ := out_get h' i.isLt
      have hc := row_contains i.isLt n.toNat_lt (hrow i i.isLt) hz
      show value (collect (matRows W lo hi m n) m).lo[i.val]!.toBits ≤ _
      rw [e1, matRows_get hV i.isLt]
      exact hc.2.2.2.1
    · obtain ⟨-, e2⟩ := out_get h' i.isLt
      have hc := row_contains i.isLt n.toNat_lt (hrow i i.isLt) hz
      show _ ≤ value (collect (matRows W lo hi m n) m).hi[i.val]!.toBits
      rw [e2, matRows_get hV i.isLt]
      exact hc.2.2.2.2
  · have h3 := (intervalMatVec_status W lo hi m n).2.1.mpr (by simpa using hv)
    rw [h] at h3
    exact absurd h3 (by decide)

/-- An accepted row of the affine map contains `(W z)ᵢ + bᵢ` for every `z` of the box. -/
theorem affRow_contains {W b lo hi : Array Float} {m n i : ℕ} (hix : i < m) (hn : n < 2 ^ 64)
    (hs : (add (dotLoop (row W n i) lo hi) (point b[i]!)).status = 0) {z : Fin n → ℝ}
    (hz : z ∈ Set.Icc (vec n lo) (vec n hi)) :
    Contains (add (dotLoop (row W n i) lo hi) (point b[i]!))
      ((mat m n W *ᵥ z + vec m b) ⟨i, hix⟩) := by
  obtain ⟨s1, s2, hadd⟩ := add_sound hs
  obtain ⟨-, hp⟩ := point_sound s2
  exact hadd _ _ (row_contains hix hn s1 hz) hp

/-- **Soundness of the affine map.**  An accepted result comes from valid input, has output
arrays of `m` finite ends, and contains every coordinate of `W z + b` for every `z` of the box,
all at once. -/
theorem intervalAffine_sound {W b lo hi : Array Float} {m n : UInt64} (hw : W.size < 2 ^ 64)
    (hb : b.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (h : (intervalAffine W b lo hi m n).status = 0) :
    let r := intervalAffine W b lo hi m n
    ValidAffine W b lo hi m.toNat n.toNat ∧ r.lo.size = m.toNat ∧ r.hi.size = m.toNat ∧
      (∀ i < m.toNat, Finite r.lo[i]!.toBits ∧ Finite r.hi[i]!.toBits) ∧
      ∀ z ∈ Set.Icc (vec n.toNat lo) (vec n.toNat hi),
        mat m.toNat n.toNat W *ᵥ z + vec m.toNat b ∈ Set.Icc (vec m.toNat r.lo) (vec m.toNat r.hi) := by
  intro r
  by_cases hv : validAffine W b lo hi m n = true
  · have hV := (validAffine_iff hw hb hl hh).mp hv
    have hr : r = collect (affRows W b lo hi m n) m := by
      show intervalAffine W b lo hi m n = _
      rw [intervalAffine_eq, ite_eq_left hv]
    have h' : (collect (affRows W b lo hi m n) m).status = 0 := by rw [← hr]; exact h
    rw [hr]
    obtain ⟨hacc, -, hshape, -⟩ := collect_spec (affRows W b lo hi m n) m
    have hrows := hacc.mp h'
    obtain ⟨s1, s2, -⟩ := hshape h'
    have hrow : ∀ i (hix : i < m.toNat),
        (add (dotLoop (row W n.toNat i) lo hi) (point b[i]!)).status = 0 := by
      intro i hix
      rw [← affRows_get hV hix]
      exact hrows i hix
    refine ⟨hV, s1, s2, fun i hix => ?_, fun z hz => ⟨fun i => ?_, fun i => ?_⟩⟩
    · obtain ⟨e1, e2⟩ := out_get h' hix
      have hc := affRow_contains hix n.toNat_lt (hrow i hix) (vec_le_box hV.1)
      rw [e1, e2, affRows_get hV hix]
      exact ⟨hc.2.1, hc.2.2.1⟩
    · obtain ⟨e1, -⟩ := out_get h' i.isLt
      have hc := affRow_contains i.isLt n.toNat_lt (hrow i i.isLt) hz
      show value (collect (affRows W b lo hi m n) m).lo[i.val]!.toBits ≤ _
      rw [e1, affRows_get hV i.isLt]
      exact hc.2.2.2.1
    · obtain ⟨-, e2⟩ := out_get h' i.isLt
      have hc := affRow_contains i.isLt n.toNat_lt (hrow i i.isLt) hz
      show _ ≤ value (collect (affRows W b lo hi m n) m).hi[i.val]!.toBits
      rw [e2, affRows_get hV i.isLt]
      exact hc.2.2.2.2
  · have h3 := (intervalAffine_status W b lo hi m n).2.1.mpr (by simpa using hv)
    rw [h] at h3
    exact absurd h3 (by decide)

/-- **Derivatives.**  If `z` has derivative `z'` at `x` with `z'` in the box `[dl, du]`, an
accepted result of `intervalMatVec` on that box contains every coordinate of the derivative of
`t ↦ W z(t) + b` at `x`, for any bias `b`. -/
theorem intervalMatVec_deriv {W dl du : Array Float} {m n : UInt64} (hw : W.size < 2 ^ 64)
    (hl : dl.size < 2 ^ 64) (hh : du.size < 2 ^ 64)
    (h : (intervalMatVec W dl du m n).status = 0) (b : Fin m.toNat → ℝ)
    {z : ℝ → Fin n.toNat → ℝ} {z' : Fin n.toNat → ℝ} {x : ℝ} (hd : HasDerivAt z z' x)
    (hz : z' ∈ Set.Icc (vec n.toNat dl) (vec n.toNat du)) :
    deriv (fun t => mat m.toNat n.toNat W *ᵥ z t + b) x ∈
      Set.Icc (vec m.toNat (intervalMatVec W dl du m n).lo)
        (vec m.toNat (intervalMatVec W dl du m n).hi) := by
  rw [(hasDerivAt_affine _ b hd).deriv]
  exact (intervalMatVec_sound hw hl hh h).2.2.2.2 z' hz

/-! ### The rows as interval dot products -/

/-- On valid input, the program's row `i` is the interval dot product on the weights `W[i n]` to
`W[i n + n - 1]`. -/
theorem intervalDot_row {W lo hi : Array Float} {m n i : ℕ} (hV : ValidMatVec W lo hi m n)
    (hix : i < m) : intervalDot (W.extract (i * n) (i * n + n)) lo hi = dotLoop (row W n i) lo hi := by
  obtain ⟨hm, hn, hW, hl, hh, hfW, hbox⟩ := hV
  have hle : i * n + n ≤ W.size := by rw [hW]; nlinarith
  rw [← rowArr_extract hle]
  show intervalDot (row W n i) lo hi = _
  have hsz : (row W n i).size = n := row_size W n i
  have hv : validDot (row W n i) lo hi = true := by
    rw [validDot_iff (by omega) (by omega) (by omega)]
    refine ⟨by rw [hl, hsz], by rw [hh, hsz], fun j hj => ?_⟩
    rw [hsz] at hj
    rw [row, rowArr_get W _ hj]
    exact ⟨hfW _ (by nlinarith), hbox j hj⟩
  rw [intervalDot_eq, ite_eq_left hv]

/-- **The rows of `intervalMatVec`.**  On valid input, the result is accepted exactly when every
row's interval dot product `intervalDot (W.extract (i n) (i n + n)) lo hi` is accepted, and then
holds their ends.  The compiled export computes `intervalMatVec` by
`compiled.intervalMatVec.trapFree`, so this fixes the export's rows as well. -/
theorem intervalMatVec_rows {W lo hi : Array Float} {m n : UInt64}
    (hV : ValidMatVec W lo hi m.toNat n.toNat) :
    let r := intervalMatVec W lo hi m n
    let d := fun i => intervalDot (W.extract (i * n.toNat) (i * n.toNat + n.toNat)) lo hi
    (r.status = 0 ↔ ∀ i < m.toNat, (d i).status = 0) ∧
      (r.status = 0 → ∀ i < m.toNat, r.lo[i]! = (d i).lo ∧ r.hi[i]! = (d i).hi) := by
  intro r d
  have hV' := hV
  obtain ⟨hm32, hn32, hW, hL, hH, -⟩ := hV'
  have hv := (validMatVec_iff (W := W) (lo := lo) (hi := hi) (m := m) (n := n)
    (by rw [hW]; nlinarith) (by omega) (by omega)).mpr hV
  have hr : r = collect (matRows W lo hi m n) m := by
    show intervalMatVec W lo hi m n = _
    rw [intervalMatVec_eq, ite_eq_left hv]
  have hd : ∀ i < m.toNat, (matRows W lo hi m n)[i]! = d i := fun i hix => by
    rw [matRows_get hV hix, ← intervalDot_row hV hix]
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec (matRows W lo hi m n) m
  rw [hr]
  refine ⟨hacc.trans (forall₂_congr fun i hix => by rw [hd i hix]), fun h i hix => ?_⟩
  rw [← hd i hix]
  exact (hshape h).2.2 i hix

/-- **The rows of `intervalAffine`.**  On valid input, the result is accepted exactly when every
row's interval dot product plus the bias, `add (intervalDot …) (point b[i])`, is accepted, and
then holds their ends.  The compiled export computes `intervalAffine` by
`compiled.intervalAffine.trapFree`, so this fixes the export's rows as well. -/
theorem intervalAffine_rows {W b lo hi : Array Float} {m n : UInt64}
    (hV : ValidAffine W b lo hi m.toNat n.toNat) :
    let r := intervalAffine W b lo hi m n
    let d := fun i =>
      add (intervalDot (W.extract (i * n.toNat) (i * n.toNat + n.toNat)) lo hi) (point b[i]!)
    (r.status = 0 ↔ ∀ i < m.toNat, (d i).status = 0) ∧
      (r.status = 0 → ∀ i < m.toNat, r.lo[i]! = (d i).lo ∧ r.hi[i]! = (d i).hi) := by
  intro r d
  have hV' := hV
  obtain ⟨⟨hm32, hn32, hW, hL, hH, -⟩, hB, -⟩ := hV'
  have hv := (validAffine_iff (W := W) (b := b) (lo := lo) (hi := hi) (m := m) (n := n)
    (by rw [hW]; nlinarith) (by omega) (by omega) (by omega)).mpr hV
  have hr : r = collect (affRows W b lo hi m n) m := by
    show intervalAffine W b lo hi m n = _
    rw [intervalAffine_eq, ite_eq_left hv]
  have hd : ∀ i < m.toNat, (affRows W b lo hi m n)[i]! = d i := fun i hix => by
    rw [affRows_get hV hix, ← intervalDot_row hV.1 hix]
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec (affRows W b lo hi m n) m
  rw [hr]
  refine ⟨hacc.trans (forall₂_congr fun i hix => by rw [hd i hix]), fun h i hix => ?_⟩
  rw [← hd i hix]
  exact (hshape h).2.2 i hix

/-- **Higher derivatives.**  For `k ≥ 1`, if the derivatives of `z` of orders below `k - 1` are
differentiable near `x`, the derivative of order `k - 1` is differentiable at `x`, and `z⁽ᵏ⁾(x)`
lies in the box `[dl, du]`, an accepted result of `intervalMatVec` on that box contains every
coordinate of the `k`-th derivative of `t ↦ W z(t) + b` at `x`, for any bias `b`. -/
theorem intervalMatVec_iteratedDeriv {W dl du : Array Float} {m n : UInt64}
    (hw : W.size < 2 ^ 64) (hl : dl.size < 2 ^ 64) (hh : du.size < 2 ^ 64)
    (h : (intervalMatVec W dl du m n).status = 0) (b : Fin m.toNat → ℝ)
    {z : ℝ → Fin n.toNat → ℝ} {x : ℝ} {k : ℕ} (hk : 0 < k)
    (hz : ∀ j < k - 1, ∀ᶠ t in nhds x, DifferentiableAt ℝ (iteratedDeriv j z) t)
    (hx : DifferentiableAt ℝ (iteratedDeriv (k - 1) z) x)
    (hd : iteratedDeriv k z x ∈ Set.Icc (vec n.toNat dl) (vec n.toNat du)) :
    iteratedDeriv k (fun t => mat m.toNat n.toNat W *ᵥ z t + b) x ∈
      Set.Icc (vec m.toNat (intervalMatVec W dl du m n).lo)
        (vec m.toNat (intervalMatVec W dl du m n).hi) := by
  rw [iteratedDeriv_affine_near _ b hk hz hx]
  exact (intervalMatVec_sound hw hl hh h).2.2.2.2 (iteratedDeriv k z x) hd

end Library.Numerics.LinearAlgebra.Interval.Affine
