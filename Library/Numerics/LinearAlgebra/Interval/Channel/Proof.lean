module

public import Library.Numerics.LinearAlgebra.Interval.Channel.Program
public import Library.Numerics.LinearAlgebra.Interval.Channel.Spec
public import Library.Numerics.LinearAlgebra.Interval.Affine.Batch

@[expose] public section

/-!
Soundness, distance, and acceptance of the channel contractions.  The loop `colDot` on row `i` of
`W` and column `k` of the input equals the loop `dotLoop` of the interval dot product on the
arrays `row W n i`, `colArr lo k s n`, and `colArr hi k s n` (`colDot_eq`), whose values are the
specification's `col s k n lo` and `col s k n hi` (`vec_col`), so the row lemmas of the interval
affine maps apply to each output unchanged.  Output `e` of the program is row `e / s` on column
`e mod s`, and for `e = i s + k` with `k < s` these are `i` and `k` (`chan_index`).
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### Columns as arrays -/

/-- Column `k` of `s` columns of `n` elements stored with the channel first: element `j` is
`xs[j s + k]`. -/
def colArr (xs : Array Float) (k s n : ℕ) : Array Float :=
  Array.ofFn fun j : Fin n => xs[j.val * s + k]!

theorem colArr_size (xs : Array Float) (k s n : ℕ) : (colArr xs k s n).size = n := by
  simp [colArr]

theorem colArr_get (xs : Array Float) (k s : ℕ) {n j : ℕ} (h : j < n) :
    (colArr xs k s n)[j]! = xs[j * s + k]! := by
  simp [colArr, h]

theorem vec_col (xs : Array Float) (k s n : ℕ) : vec n (colArr xs k s n) = col s k n xs := by
  funext j
  simp only [vec, col, colArr_get xs k s j.isLt]

/-- **An output of the program is the loop of the interval dot product on a row and a column.** -/
theorem colDot_eq (W lo hi : Array Float) (off k s n : UInt64)
    (h1 : off.toNat + n.toNat < 2 ^ 64) (h2 : n.toNat * s.toNat + k.toNat < 2 ^ 64) :
    colDot W lo hi off k s n = dotLoop (rowArr W off.toNat n.toNat)
      (colArr lo k.toNat s.toNat n.toNat) (colArr hi k.toNat s.toNat n.toNat) := by
  unfold colDot dotLoop
  rw [rowArr_size, show n.toNat.toUInt64 = n by simp]
  apply LeanExe.Dialect.loop_congr
  intro j hj acc
  have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
  have e1 : (off + UInt64.ofNat j).toNat = off.toNat + j := by
    rw [UInt64.toNat_add, hj']; exact Nat.mod_eq_of_lt (by omega)
  have hle : j * s.toNat ≤ n.toNat * s.toNat := Nat.mul_le_mul_right _ hj.le
  have e2 : (UInt64.ofNat j * s + k).toNat = j * s.toNat + k.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, hj', Nat.mod_eq_of_lt (by omega : j * s.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [e1, e2, hj', rowArr_get _ _ hj, colArr_get _ _ _ hj]

/-! ### The check -/

theorem validChannel_iff {W lo hi : Array Float} {m n s : UInt64} (hw : W.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) :
    validChannel W lo hi m n s = true ↔ ValidChannel W lo hi m.toNat n.toNat s.toNat := by
  unfold validChannel ValidChannel
  have hsz : ∀ (a : ℕ) (v : UInt64), a < 2 ^ 64 → ((a.toUInt64 == v) = true ↔ a = v.toNat) := by
    intro a v ha
    rw [beq_iff_eq]
    constructor
    · intro e; rw [← e, toNat_toUInt64 ha]
    · intro e; rw [e]; simp
  have mul32 : ∀ a c : UInt64, a < 4294967296 → c < 4294967296 →
      (a * c).toNat = a.toNat * c.toNat := by
    intro a c ha hc
    have ha' : a.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using ha
    have hc' : c.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hc
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)
  have lt32 : ∀ a : UInt64, a < 4294967296 ↔ a.toNat < 2 ^ 32 := fun a => by
    simp [UInt64.lt_iff_toNat_lt]
  by_cases hs : (m < 4294967296 && n < 4294967296 && s < 4294967296 &&
      W.size.toUInt64 == m * n) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, allFinite_iff hw, validBox_iff hl hh]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hm, hn⟩, hs'⟩, hW⟩ := hs
    have hW' := (hsz _ _ hw).mp hW
    rw [mul32 m n hm hn] at hW'
    rw [mul32 s n hs' hn, hW']
    constructor
    · rintro ⟨hfW, hl', hh', hbox⟩
      exact ⟨(lt32 m).mp hm, (lt32 n).mp hn, (lt32 s).mp hs', rfl, hl', hh', hfW, hbox⟩
    · rintro ⟨-, -, -, -, hl', hh', hfW, hbox⟩
      exact ⟨hfW, hl', hh', hbox⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hm, hn, hs', hW, -⟩
    apply hs
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hm' := (lt32 m).mpr hm
    have hn' := (lt32 n).mpr hn
    refine ⟨⟨⟨hm', hn'⟩, (lt32 s).mpr hs'⟩, ?_⟩
    rw [hsz _ _ hw, mul32 m n hm' hn']
    exact hW

/-! ### The outputs -/

/-- The outputs of `channelMatVec`. -/
def chanRows (W lo hi : Array Float) (m n s : UInt64) : Array Interval :=
  LeanExe.build (m * s) fun e => colDot W lo hi (e / s * n) (e % s) s n

/-- The outputs of `channelAffine`. -/
def chanAffRows (W b lo hi : Array Float) (m n s : UInt64) : Array Interval :=
  LeanExe.build (m * s) fun e =>
    add (colDot W lo hi (e / s * n) (e % s) s n) (point b[(e / s).toNat]!)

theorem channelMatVec_eq (W lo hi : Array Float) (m n s : UInt64) :
    channelMatVec W lo hi m n s =
      if validChannel W lo hi m n s then collect (chanRows W lo hi m n s) (m * s)
      else ⟨3, #[], #[]⟩ := rfl

theorem channelAffine_eq (W b lo hi : Array Float) (m n s : UInt64) :
    channelAffine W b lo hi m n s =
      if validBatch W b lo hi m n s then collect (chanAffRows W b lo hi m n s) (m * s)
      else ⟨3, #[], #[]⟩ := rfl

theorem chan_count {m s : UInt64} (hm : m.toNat < 2 ^ 32) (hs : s.toNat < 2 ^ 32) :
    (m * s).toNat = m.toNat * s.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)

/-- Output `i s + k` reads row `i` from `i n` and column `k`. -/
theorem chan_index {m n s : UInt64} (hm : m.toNat < 2 ^ 32) (hn : n.toNat < 2 ^ 32)
    (hs : s.toNat < 2 ^ 32) {i k : ℕ} (hix : i < m.toNat) (hk : k < s.toNat) :
    (UInt64.ofNat (i * s.toNat + k) / s * n).toNat = i * n.toNat ∧
      (UInt64.ofNat (i * s.toNat + k) % s).toNat = k ∧
      (UInt64.ofNat (i * s.toNat + k) / s).toNat = i := by
  have hlt : i * s.toNat + k < 2 ^ 64 := by nlinarith
  have hmod : (UInt64.ofNat (i * s.toNat + k) % s).toNat = k := by
    rw [UInt64.toNat_mod, ofNat_toNat hlt, Nat.mul_add_mod_of_lt hk]
  have hdiv : (UInt64.ofNat (i * s.toNat + k) / s).toNat = i := by
    rw [UInt64.toNat_div, ofNat_toNat hlt, Nat.mul_comm,
      Nat.mul_add_div (by omega : 0 < s.toNat), Nat.div_eq_of_lt hk, add_zero]
  refine ⟨?_, hmod, hdiv⟩
  rw [UInt64.toNat_mul, hdiv]; exact Nat.mod_eq_of_lt (by nlinarith)

/-- Output `i s + k` of `channelMatVec` is row `i` on column `k`. -/
theorem chanRows_get {W lo hi : Array Float} {m n s : UInt64} (hm : m.toNat < 2 ^ 32)
    (hn : n.toNat < 2 ^ 32) (hs : s.toNat < 2 ^ 32) {i k : ℕ} (hix : i < m.toNat)
    (hk : k < s.toNat) :
    (chanRows W lo hi m n s)[i * s.toNat + k]! =
      dotLoop (row W n.toNat i) (colArr lo k s.toNat n.toNat) (colArr hi k s.toNat n.toNat) := by
  have he : i * s.toNat + k < (m * s).toNat := by rw [chan_count hm hs]; nlinarith
  obtain ⟨hoff, hmod, -⟩ := chan_index hm hn hs hix hk
  rw [chanRows, LeanExe.Dialect.build_get he,
    colDot_eq _ _ _ _ _ _ _ (by rw [hoff]; nlinarith) (by rw [hmod]; nlinarith), hoff, hmod]
  rfl

/-- Output `i s + k` of `channelAffine` is row `i` on column `k` plus `b[i]`. -/
theorem chanAffRows_get {W b lo hi : Array Float} {m n s : UInt64} (hm : m.toNat < 2 ^ 32)
    (hn : n.toNat < 2 ^ 32) (hs : s.toNat < 2 ^ 32) {i k : ℕ} (hix : i < m.toNat)
    (hk : k < s.toNat) :
    (chanAffRows W b lo hi m n s)[i * s.toNat + k]! =
      add (dotLoop (row W n.toNat i) (colArr lo k s.toNat n.toNat) (colArr hi k s.toNat n.toNat))
        (point b[i]!) := by
  have he : i * s.toNat + k < (m * s).toNat := by rw [chan_count hm hs]; nlinarith
  obtain ⟨hoff, hmod, hdiv⟩ := chan_index hm hn hs hix hk
  rw [chanAffRows, LeanExe.Dialect.build_get he,
    colDot_eq _ _ _ _ _ _ _ (by rw [hoff]; nlinarith) (by rw [hmod]; nlinarith), hoff, hmod, hdiv]
  rfl

/-! ### Statuses -/

theorem channelMatVec_status (W lo hi : Array Float) (m n s : UInt64) :
    ((channelMatVec W lo hi m n s).status = 0 ∨ (channelMatVec W lo hi m n s).status = 1 ∨
        (channelMatVec W lo hi m n s).status = 3) ∧
      ((channelMatVec W lo hi m n s).status = 3 ↔ validChannel W lo hi m n s = false) ∧
      ((channelMatVec W lo hi m n s).status ≠ 0 →
        (channelMatVec W lo hi m n s).lo = #[] ∧ (channelMatVec W lo hi m n s).hi = #[]) := by
  rw [channelMatVec_eq]
  cases hv : validChannel W lo hi m n s
  · simp
  · obtain ⟨-, h01, -, hne⟩ := collect_spec (chanRows W lo hi m n s) (m * s)
    simp only [ite_true, Bool.true_eq_false, iff_false]
    refine ⟨?_, ?_, hne⟩ <;> rcases h01 with h | h <;> simp [h]

theorem channelAffine_status (W b lo hi : Array Float) (m n s : UInt64) :
    ((channelAffine W b lo hi m n s).status = 0 ∨ (channelAffine W b lo hi m n s).status = 1 ∨
        (channelAffine W b lo hi m n s).status = 3) ∧
      ((channelAffine W b lo hi m n s).status = 3 ↔ validBatch W b lo hi m n s = false) ∧
      ((channelAffine W b lo hi m n s).status ≠ 0 →
        (channelAffine W b lo hi m n s).lo = #[] ∧ (channelAffine W b lo hi m n s).hi = #[]) := by
  rw [channelAffine_eq]
  cases hv : validBatch W b lo hi m n s
  · simp
  · obtain ⟨-, h01, -, hne⟩ := collect_spec (chanAffRows W b lo hi m n s) (m * s)
    simp only [ite_true, Bool.true_eq_false, iff_false]
    refine ⟨?_, ?_, hne⟩ <;> rcases h01 with h | h <;> simp [h]

/-! ### The facts of one column -/

/-- Column `k < s` of a valid input is an ordered box of finite elements. -/
theorem col_facts {lo hi : Array Float} {n s : ℕ}
    (hbox : ∀ e < s * n, Finite lo[e]!.toBits ∧ Finite hi[e]!.toBits ∧
      value lo[e]!.toBits ≤ value hi[e]!.toBits) {k : ℕ} (hk : k < s) :
    vec n (colArr lo k s n) ≤ vec n (colArr hi k s n) ∧
      ∀ j < n, Finite (colArr lo k s n)[j]!.toBits ∧ Finite (colArr hi k s n)[j]!.toBits := by
  have hj : ∀ j < n, j * s + k < s * n := fun j hj => by nlinarith
  refine ⟨fun j => ?_, fun j hjn => ?_⟩
  · simp only [vec, colArr_get _ _ _ j.isLt]
    exact (hbox _ (hj j j.isLt)).2.2
  · rw [colArr_get _ _ _ hjn, colArr_get _ _ _ hjn]
    exact ⟨(hbox _ (hj j hjn)).1, (hbox _ (hj j hjn)).2.1⟩

/-- An output index below `m s` is `i s + k` with `i < m` and `k < s`. -/
theorem out_split {m s e : ℕ} (he : e < m * s) :
    e / s < m ∧ e % s < s ∧ e = e / s * s + e % s := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at he; omega
  exact ⟨(Nat.div_lt_iff_lt_mul hs0).mpr he, Nat.mod_lt _ hs0, (Nat.div_add_mod' e s).symm⟩

/-- A column of a valid input of `s n` elements with `lo` below `2^29` elements has fewer than
`2^29` elements. -/
theorem col_len {n s k : ℕ} {lo : Array Float} (hL : lo.size = s * n) (hl : lo.size < 2 ^ 29)
    (hk : k < s) : n < 2 ^ 29 := by
  have : n ≤ s * n := Nat.le_mul_of_pos_left n (by omega)
  omega

/-! ### Soundness and distance -/

/-- **Soundness of `channelMatVec`.**  An accepted result comes from valid input, has output
arrays of `m s` finite ends, and for every column `k` contains every coordinate of `W z` for every
`z` of column `k`'s box, at outputs `i s + k`; each end lies within `n (Sₖᵢ 2^-49 + 2^-1071)` of
the exact end, for `lo` of fewer than `2^29` elements. -/
theorem channelMatVec_sound {W lo hi : Array Float} {m n s : UInt64}
    (hw : W.size < 2 ^ 64) (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 64)
    (h : (channelMatVec W lo hi m n s).status = 0) :
    let r := channelMatVec W lo hi m n s
    let M := mat m.toNat n.toNat W
    ValidChannel W lo hi m.toNat n.toNat s.toNat ∧ r.lo.size = m.toNat * s.toNat ∧
      r.hi.size = m.toNat * s.toNat ∧
      (∀ e < m.toNat * s.toNat, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits) ∧
      ∀ k < s.toNat,
        (∀ z ∈ Set.Icc (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi),
          M *ᵥ z ∈ Set.Icc (col s.toNat k m.toNat r.lo) (col s.toNat k m.toNat r.hi)) ∧
        ∀ i : Fin m.toNat,
          |col s.toNat k m.toNat r.lo i -
              affLower M 0 (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) i| ≤
            n.toNat * (magnitude (M i) (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) /
              2 ^ 49 + 1 / 2 ^ 1071) ∧
          |col s.toNat k m.toNat r.hi i -
              affUpper M 0 (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) i| ≤
            n.toNat * (magnitude (M i) (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) /
              2 ^ 49 + 1 / 2 ^ 1071) := by
  intro r M
  have hv : validChannel W lo hi m n s = true := by
    by_contra hv
    have h3 := (channelMatVec_status W lo hi m n s).2.1.mpr (by simpa using hv)
    rw [h] at h3
    exact absurd h3 (by decide)
  have hV := (validChannel_iff hw (hl.trans (by norm_num)) hh).mp hv
  have hV' := hV
  obtain ⟨hm32, hn32, hs32, -, hL, -, -, hbox⟩ := hV'
  have hr : r = collect (chanRows W lo hi m n s) (m * s) := by
    show channelMatVec W lo hi m n s = _
    rw [channelMatVec_eq, ite_eq_left hv]
  have h' : (collect (chanRows W lo hi m n s) (m * s)).status = 0 := by rw [← hr]; exact h
  have hcount := chan_count hm32 hs32
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec (chanRows W lo hi m n s) (m * s)
  have hrows := hacc.mp h'
  obtain ⟨s1, s2, -⟩ := hshape h'
  rw [hcount] at s1 s2 hrows
  have hidx : ∀ i < m.toNat, ∀ k < s.toNat, i * s.toNat + k < m.toNat * s.toNat :=
    fun i hix k hk => by nlinarith
  have hrow : ∀ i (hix : i < m.toNat) k (hk : k < s.toNat),
      (dotLoop (row W n.toNat i) (colArr lo k s.toNat n.toNat)
        (colArr hi k s.toNat n.toNat)).status = 0 := by
    intro i hix k hk
    rw [← chanRows_get hm32 hn32 hs32 hix hk]
    exact hrows _ (hidx i hix k hk)
  have hout : ∀ i (hix : i < m.toNat) k (hk : k < s.toNat),
      r.lo[i * s.toNat + k]! = (dotLoop (row W n.toNat i) (colArr lo k s.toNat n.toNat)
        (colArr hi k s.toNat n.toNat)).lo ∧
      r.hi[i * s.toNat + k]! = (dotLoop (row W n.toNat i) (colArr lo k s.toNat n.toNat)
        (colArr hi k s.toNat n.toNat)).hi := by
    intro i hix k hk
    rw [hr, ← chanRows_get hm32 hn32 hs32 hix hk]
    exact out_get h' (by rw [hcount]; exact hidx i hix k hk)
  refine ⟨hV, by rw [hr]; exact s1, by rw [hr]; exact s2, fun e he => ?_, fun k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨hix, hk, he'⟩ := out_split he
    obtain ⟨o1, o2⟩ := hout _ hix _ hk
    obtain ⟨hle, -⟩ := col_facts hbox hk
    have hc := row_contains (m := m.toNat) hix n.toNat_lt (hrow _ hix _ hk)
      (z := vec n.toNat (colArr lo (e % s.toNat) s.toNat n.toNat)) ⟨le_refl _, hle⟩
    rw [he', o1, o2]
    exact ⟨hc.2.1, hc.2.2.1⟩
  · intro z hz
    rw [← vec_col, ← vec_col] at hz
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hc := row_contains (m := m.toNat) i.isLt n.toNat_lt (hrow i i.isLt k hk) hz
      show value r.lo[i.val * s.toNat + k]!.toBits ≤ _
      rw [(hout i i.isLt k hk).1]
      exact hc.2.2.2.1
    · have hc := row_contains (m := m.toNat) i.isLt n.toNat_lt (hrow i i.isLt k hk) hz
      show _ ≤ value r.hi[i.val * s.toNat + k]!.toBits
      rw [(hout i i.isLt k hk).2]
      exact hc.2.2.2.2
  · intro i
    obtain ⟨dl, dh⟩ := row_near (col_len hL hl hk).le (hrow i i.isLt k hk)
    obtain ⟨E1, E2, E3⟩ := row_ends (W := W) (lo := colArr lo k s.toNat n.toNat)
      (hi := colArr hi k s.toNat n.toNat) (n := n.toNat) i
    rw [vec_col, vec_col] at E1 E2 E3
    rw [affLower_apply, affUpper_apply, E1, E2, E3, Pi.zero_apply, add_zero, add_zero]
    simp only [col, (hout i i.isLt k hk).1, (hout i i.isLt k hk).2]
    exact ⟨dl, dh⟩

/-- **Soundness of `channelAffine`.**  An accepted result comes from valid input, has output
arrays of `m s` finite ends, and for every column `k` contains every coordinate of `W z + b` for
every `z` of column `k`'s box, at outputs `i s + k`; each end lies within
`(n + 1) ((Sₖᵢ + |bᵢ|) 2^-49 + 2^-1071)` of the exact end, for `lo` of fewer than `2^29`
elements. -/
theorem channelAffine_sound {W b lo hi : Array Float} {m n s : UInt64}
    (hw : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64) (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 64)
    (h : (channelAffine W b lo hi m n s).status = 0) :
    let r := channelAffine W b lo hi m n s
    let M := mat m.toNat n.toNat W
    let c := vec m.toNat b
    ValidBatch W b lo hi m.toNat n.toNat s.toNat ∧ r.lo.size = m.toNat * s.toNat ∧
      r.hi.size = m.toNat * s.toNat ∧
      (∀ e < m.toNat * s.toNat, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits) ∧
      ∀ k < s.toNat,
        (∀ z ∈ Set.Icc (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi),
          M *ᵥ z + c ∈ Set.Icc (col s.toNat k m.toNat r.lo) (col s.toNat k m.toNat r.hi)) ∧
        ∀ i : Fin m.toNat,
          |col s.toNat k m.toNat r.lo i -
              affLower M c (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) i| ≤
            (n.toNat + 1) *
              ((magnitude (M i) (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) + |c i|) /
                2 ^ 49 + 1 / 2 ^ 1071) ∧
          |col s.toNat k m.toNat r.hi i -
              affUpper M c (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) i| ≤
            (n.toNat + 1) *
              ((magnitude (M i) (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) + |c i|) /
                2 ^ 49 + 1 / 2 ^ 1071) := by
  intro r M c
  have hv : validBatch W b lo hi m n s = true := by
    by_contra hv
    have h3 := (channelAffine_status W b lo hi m n s).2.1.mpr (by simpa using hv)
    rw [h] at h3
    exact absurd h3 (by decide)
  have hV := (validBatch_iff hw hb (hl.trans (by norm_num)) hh).mp hv
  have hV' := hV
  obtain ⟨hm32, hn32, hs32, -, -, hL, -, -, -, hbox⟩ := hV'
  have hr : r = collect (chanAffRows W b lo hi m n s) (m * s) := by
    show channelAffine W b lo hi m n s = _
    rw [channelAffine_eq, ite_eq_left hv]
  have h' : (collect (chanAffRows W b lo hi m n s) (m * s)).status = 0 := by rw [← hr]; exact h
  have hcount := chan_count hm32 hs32
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec (chanAffRows W b lo hi m n s) (m * s)
  have hrows := hacc.mp h'
  obtain ⟨s1, s2, -⟩ := hshape h'
  rw [hcount] at s1 s2 hrows
  have hidx : ∀ i < m.toNat, ∀ k < s.toNat, i * s.toNat + k < m.toNat * s.toNat :=
    fun i hix k hk => by nlinarith
  have hrow : ∀ i (hix : i < m.toNat) k (hk : k < s.toNat),
      (add (dotLoop (row W n.toNat i) (colArr lo k s.toNat n.toNat)
        (colArr hi k s.toNat n.toNat)) (point b[i]!)).status = 0 := by
    intro i hix k hk
    rw [← chanAffRows_get hm32 hn32 hs32 hix hk]
    exact hrows _ (hidx i hix k hk)
  have hout : ∀ i (hix : i < m.toNat) k (hk : k < s.toNat),
      r.lo[i * s.toNat + k]! = (add (dotLoop (row W n.toNat i) (colArr lo k s.toNat n.toNat)
        (colArr hi k s.toNat n.toNat)) (point b[i]!)).lo ∧
      r.hi[i * s.toNat + k]! = (add (dotLoop (row W n.toNat i) (colArr lo k s.toNat n.toNat)
        (colArr hi k s.toNat n.toNat)) (point b[i]!)).hi := by
    intro i hix k hk
    rw [hr, ← chanAffRows_get hm32 hn32 hs32 hix hk]
    exact out_get h' (by rw [hcount]; exact hidx i hix k hk)
  refine ⟨hV, by rw [hr]; exact s1, by rw [hr]; exact s2, fun e he => ?_, fun k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨hix, hk, he'⟩ := out_split he
    obtain ⟨o1, o2⟩ := hout _ hix _ hk
    obtain ⟨hle, -⟩ := col_facts hbox hk
    have hc := affRow_contains (m := m.toNat) hix n.toNat_lt (hrow _ hix _ hk)
      (z := vec n.toNat (colArr lo (e % s.toNat) s.toNat n.toNat)) ⟨le_refl _, hle⟩
    rw [he', o1, o2]
    exact ⟨hc.2.1, hc.2.2.1⟩
  · intro z hz
    rw [← vec_col, ← vec_col] at hz
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hc := affRow_contains (m := m.toNat) i.isLt n.toNat_lt (hrow i i.isLt k hk) hz
      show value r.lo[i.val * s.toNat + k]!.toBits ≤ _
      rw [(hout i i.isLt k hk).1]
      exact hc.2.2.2.1
    · have hc := affRow_contains (m := m.toNat) i.isLt n.toNat_lt (hrow i i.isLt k hk) hz
      show _ ≤ value r.hi[i.val * s.toNat + k]!.toBits
      rw [(hout i i.isLt k hk).2]
      exact hc.2.2.2.2
  · intro i
    obtain ⟨dl, dh⟩ := affRow_near (col_len hL hl hk) (hrow i i.isLt k hk)
    obtain ⟨E1, E2, E3⟩ := row_ends (W := W) (lo := colArr lo k s.toNat n.toNat)
      (hi := colArr hi k s.toNat n.toNat) (n := n.toNat) i
    rw [vec_col, vec_col] at E1 E2 E3
    rw [affLower_apply, affUpper_apply, E1, E2, E3]
    simp only [col, c, vec, (hout i i.isLt k hk).1, (hout i i.isLt k hk).2]
    exact ⟨dl, dh⟩

/-! ### Acceptance -/

/-- **Acceptance of `channelMatVec`.**  Valid input with `lo` of fewer than `2^29` elements whose
rows all have magnitude `Sₖᵢ ≤ 2^898` on every column `k` is accepted. -/
theorem channelMatVec_accepts {W lo hi : Array Float} {m n s : UInt64}
    (hl29 : lo.size < 2 ^ 29) (hV : ValidChannel W lo hi m.toNat n.toNat s.toNat)
    (hm : ∀ k < s.toNat, ∀ i : Fin m.toNat,
      magnitude (mat m.toNat n.toNat W i) (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) ≤
        2 ^ 898) :
    (channelMatVec W lo hi m n s).status = 0 := by
  have hV' := hV
  obtain ⟨hm32, hn32, hs32, hW, hL, hH, hfW, hbox⟩ := hV'
  have hw : W.size < 2 ^ 64 := by rw [hW]; nlinarith
  have hv : validChannel W lo hi m n s = true :=
    (validChannel_iff hw (by omega) (by rw [hH, ← hL]; omega)).mpr hV
  rw [channelMatVec_eq, ite_eq_left hv]
  refine (collect_spec _ (m * s)).1.mpr fun e he => ?_
  rw [chan_count hm32 hs32] at he
  obtain ⟨hix, hk, he'⟩ := out_split he
  rw [he', chanRows_get hm32 hn32 hs32 hix hk]
  have hf : ∀ j < n.toNat, Finite (row W n.toNat (e / s.toNat))[j]!.toBits ∧
      Finite (colArr lo (e % s.toNat) s.toNat n.toNat)[j]!.toBits ∧
      Finite (colArr hi (e % s.toNat) s.toNat n.toNat)[j]!.toBits := fun j hj => by
    obtain ⟨-, hfin⟩ := col_facts hbox hk
    rw [row, rowArr_get W _ hj]
    exact ⟨hfW _ (by nlinarith), hfin j hj⟩
  have := hm _ hk ⟨_, hix⟩
  have E := (row_ends (W := W) (lo := colArr lo (e % s.toNat) s.toNat n.toNat)
    (hi := colArr hi (e % s.toNat) s.toNat n.toNat) (n := n.toNat) ⟨_, hix⟩).2.2
  rw [vec_col, vec_col] at E
  rw [E] at this
  exact (row_accepts (col_len hL hl29 hk).le hf this).1

/-- **Acceptance of `channelAffine`.**  Valid input with `lo` of fewer than `2^29` elements whose
rows all have `Sₖᵢ + |bᵢ| ≤ 2^898` on every column `k` is accepted. -/
theorem channelAffine_accepts {W b lo hi : Array Float} {m n s : UInt64}
    (hl29 : lo.size < 2 ^ 29) (hV : ValidBatch W b lo hi m.toNat n.toNat s.toNat)
    (hm : ∀ k < s.toNat, ∀ i : Fin m.toNat,
      magnitude (mat m.toNat n.toNat W i) (col s.toNat k n.toNat lo) (col s.toNat k n.toNat hi) +
        |vec m.toNat b i| ≤ 2 ^ 898) :
    (channelAffine W b lo hi m n s).status = 0 := by
  have hV' := hV
  obtain ⟨hm32, hn32, hs32, hW, hB, hL, hH, hfW, hfb, hbox⟩ := hV'
  have hw : W.size < 2 ^ 64 := by rw [hW]; nlinarith
  have hv : validBatch W b lo hi m n s = true :=
    (validBatch_iff hw (by omega) (by omega) (by rw [hH, ← hL]; omega)).mpr hV
  rw [channelAffine_eq, ite_eq_left hv]
  refine (collect_spec _ (m * s)).1.mpr fun e he => ?_
  rw [chan_count hm32 hs32] at he
  obtain ⟨hix, hk, he'⟩ := out_split he
  rw [he', chanAffRows_get hm32 hn32 hs32 hix hk]
  have hf : ∀ j < n.toNat, Finite (row W n.toNat (e / s.toNat))[j]!.toBits ∧
      Finite (colArr lo (e % s.toNat) s.toNat n.toNat)[j]!.toBits ∧
      Finite (colArr hi (e % s.toNat) s.toNat n.toNat)[j]!.toBits := fun j hj => by
    obtain ⟨-, hfin⟩ := col_facts hbox hk
    rw [row, rowArr_get W _ hj]
    exact ⟨hfW _ (by nlinarith), hfin j hj⟩
  have := hm _ hk ⟨_, hix⟩
  have E := (row_ends (W := W) (lo := colArr lo (e % s.toNat) s.toNat n.toNat)
    (hi := colArr hi (e % s.toNat) s.toNat n.toNat) (n := n.toNat) ⟨_, hix⟩).2.2
  rw [vec_col, vec_col] at E
  rw [E] at this
  exact affRow_accepts (col_len hL hl29 hk) hf (hfb _ hix) this

/-! ### The outputs as interval dot products -/

/-- On valid input, output `i s + k` uses the interval dot product on row `i` of `W` and column
`k` of the input. -/
theorem intervalDot_col {W lo hi : Array Float} {m n s : ℕ}
    (hn : n < 2 ^ 32) (hW : W.size = m * n) (hfW : ∀ k < m * n, Finite W[k]!.toBits)
    (hbox : ∀ e < s * n, Finite lo[e]!.toBits ∧ Finite hi[e]!.toBits ∧
      value lo[e]!.toBits ≤ value hi[e]!.toBits) {i k : ℕ} (hix : i < m) (hk : k < s) :
    intervalDot (W.extract (i * n) (i * n + n)) (colArr lo k s n) (colArr hi k s n) =
      dotLoop (row W n i) (colArr lo k s n) (colArr hi k s n) := by
  have hle : i * n + n ≤ W.size := by rw [hW]; nlinarith
  rw [← rowArr_extract hle]
  show intervalDot (row W n i) _ _ = _
  have hsz : (row W n i).size = n := row_size W n i
  have hv : validDot (row W n i) (colArr lo k s n) (colArr hi k s n) = true := by
    rw [validDot_iff (by omega) (by rw [colArr_size]; omega) (by rw [colArr_size]; omega)]
    refine ⟨by rw [colArr_size, hsz], by rw [colArr_size, hsz], fun j hj => ?_⟩
    rw [hsz] at hj
    obtain ⟨-, hfin⟩ := col_facts hbox hk
    have hj' : j * s + k < s * n := by nlinarith
    rw [row, rowArr_get W _ hj, colArr_get lo _ _ hj, colArr_get hi _ _ hj]
    exact ⟨hfW _ (by nlinarith), hbox _ hj'⟩
  rw [intervalDot_eq, ite_eq_left hv]

/-- **The outputs of `channelMatVec`.**  On valid input, the result is accepted exactly when, for
every row `i` and column `k`, the interval dot product of row `i` with column `k`'s intervals
is accepted, and then output `i s + k` holds its ends.  The compiled export computes
`channelMatVec` by `compiled.channelMatVec.trapFree`, so this fixes the export's outputs as
well. -/
theorem channelMatVec_rows {W lo hi : Array Float} {m n s : UInt64}
    (hV : ValidChannel W lo hi m.toNat n.toNat s.toNat) :
    let r := channelMatVec W lo hi m n s
    let d := fun i k => intervalDot (W.extract (i * n.toNat) (i * n.toNat + n.toNat))
      (colArr lo k s.toNat n.toNat) (colArr hi k s.toNat n.toNat)
    (r.status = 0 ↔ ∀ i < m.toNat, ∀ k < s.toNat, (d i k).status = 0) ∧
      (r.status = 0 → ∀ i < m.toNat, ∀ k < s.toNat,
        r.lo[i * s.toNat + k]! = (d i k).lo ∧ r.hi[i * s.toNat + k]! = (d i k).hi) := by
  intro r d
  have hV' := hV
  obtain ⟨hm32, hn32, hs32, hW, hL, hH, hfW, hbox⟩ := hV'
  have hv := (validChannel_iff (W := W) (lo := lo) (hi := hi) (m := m) (n := n) (s := s)
    (by rw [hW]; nlinarith) (by rw [hL]; nlinarith) (by rw [hH]; nlinarith)).mpr hV
  have hr : r = collect (chanRows W lo hi m n s) (m * s) := by
    show channelMatVec W lo hi m n s = _
    rw [channelMatVec_eq, ite_eq_left hv]
  have hcount := chan_count hm32 hs32
  have hd : ∀ i < m.toNat, ∀ k < s.toNat, (chanRows W lo hi m n s)[i * s.toNat + k]! = d i k :=
    fun i hix k hk => by
      rw [chanRows_get hm32 hn32 hs32 hix hk, ← intervalDot_col hn32 hW hfW hbox hix hk]
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec (chanRows W lo hi m n s) (m * s)
  rw [hr, hcount] at *
  refine ⟨hacc.trans ⟨fun H i hix k hk => ?_, fun H e he => ?_⟩, fun h i hix k hk => ?_⟩
  · rw [← hd i hix k hk]; exact H _ (by nlinarith)
  · obtain ⟨hix, hk, he'⟩ := out_split he
    rw [he', hd _ hix _ hk]
    exact H _ hix _ hk
  · rw [← hd i hix k hk]
    exact (hshape h).2.2 _ (by nlinarith)

/-- **The outputs of `channelAffine`.**  On valid input, the result is accepted exactly when, for
every row `i` and column `k`, the interval dot product of row `i` with column `k`'s intervals
plus the bias, `add (intervalDot …) (point b[i])`, is accepted, and then output `i s + k` holds
its ends.  The compiled export computes `channelAffine` by `compiled.channelAffine.trapFree`, so
this fixes the export's outputs as well. -/
theorem channelAffine_rows {W b lo hi : Array Float} {m n s : UInt64}
    (hV : ValidBatch W b lo hi m.toNat n.toNat s.toNat) :
    let r := channelAffine W b lo hi m n s
    let d := fun i k => add (intervalDot (W.extract (i * n.toNat) (i * n.toNat + n.toNat))
      (colArr lo k s.toNat n.toNat) (colArr hi k s.toNat n.toNat)) (point b[i]!)
    (r.status = 0 ↔ ∀ i < m.toNat, ∀ k < s.toNat, (d i k).status = 0) ∧
      (r.status = 0 → ∀ i < m.toNat, ∀ k < s.toNat,
        r.lo[i * s.toNat + k]! = (d i k).lo ∧ r.hi[i * s.toNat + k]! = (d i k).hi) := by
  intro r d
  have hV' := hV
  obtain ⟨hm32, hn32, hs32, hW, hB, hL, hH, hfW, -, hbox⟩ := hV'
  have hv := (validBatch_iff (W := W) (b := b) (lo := lo) (hi := hi) (m := m) (n := n) (s := s)
    (by rw [hW]; nlinarith) (by omega) (by rw [hL]; nlinarith) (by rw [hH]; nlinarith)).mpr hV
  have hr : r = collect (chanAffRows W b lo hi m n s) (m * s) := by
    show channelAffine W b lo hi m n s = _
    rw [channelAffine_eq, ite_eq_left hv]
  have hcount := chan_count hm32 hs32
  have hd : ∀ i < m.toNat, ∀ k < s.toNat,
      (chanAffRows W b lo hi m n s)[i * s.toNat + k]! = d i k := fun i hix k hk => by
    rw [chanAffRows_get hm32 hn32 hs32 hix hk, ← intervalDot_col hn32 hW hfW hbox hix hk]
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec (chanAffRows W b lo hi m n s) (m * s)
  rw [hr, hcount] at *
  refine ⟨hacc.trans ⟨fun H i hix k hk => ?_, fun H e he => ?_⟩, fun h i hix k hk => ?_⟩
  · rw [← hd i hix k hk]; exact H _ (by nlinarith)
  · obtain ⟨hix, hk, he'⟩ := out_split he
    rw [he', hd _ hix _ hk]
    exact H _ hix _ hk
  · rw [← hd i hix k hk]
    exact (hshape h).2.2 _ (by nlinarith)

end Library.Numerics.LinearAlgebra.Interval.Channel
