module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Accept

@[expose] public section

/-!
The batched affine map.  Output `k m + i` of `intervalAffineBatch` is row `i` of the affine map on
input `k`, whose box is the slice of `lo` and `hi` from `k n` (`batchRows_get`), so the row lemmas
of the affine map apply with the box `rowArr lo (k n) n` and `rowArr hi (k n) n`, whose values are
the slices of the specification (`vec_slice`).
-/

namespace Library.Numerics.LinearAlgebra.Interval.Affine

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

theorem vec_slice (xs : Array Float) (n k : ℕ) : vec n (rowArr xs (k * n) n) = slice n k xs := by
  funext j
  simp only [vec, slice, rowArr_get xs (k * n) j.isLt]

/-! ### The check -/

theorem validBatch_iff {W b lo hi : Array Float} {m n s : UInt64} (hw : W.size < 2 ^ 64)
    (hb : b.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) :
    validBatch W b lo hi m n s = true ↔ ValidBatch W b lo hi m.toNat n.toNat s.toNat := by
  unfold validBatch ValidBatch
  have hsz : ∀ (a : ℕ) (v : UInt64), a < 2 ^ 64 → ((a.toUInt64 == v) = true ↔ a = v.toNat) := by
    intro a v ha
    rw [beq_iff_eq]
    constructor
    · intro e; rw [← e, toNat_toUInt64 ha]
    · intro e; rw [e]; simp
  have mul32 : ∀ a c : UInt64, a < 4294967296 → c < 4294967296 → (a * c).toNat = a.toNat * c.toNat := by
    intro a c ha hc
    have ha' : a.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using ha
    have hc' : c.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hc
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)
  have lt32 : ∀ a : UInt64, a < 4294967296 ↔ a.toNat < 2 ^ 32 := fun a => by
    simp [UInt64.lt_iff_toNat_lt]
  by_cases hs : (m < 4294967296 && n < 4294967296 && s < 4294967296 && W.size.toUInt64 == m * n &&
      b.size.toUInt64 == m) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, Bool.and_eq_true, allFinite_iff hw, allFinite_iff hb,
      validBox_iff hl hh]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨hm, hn⟩, hs'⟩, hW⟩, hB⟩ := hs
    have hW' := (hsz _ _ hw).mp hW
    have hB' := (hsz _ _ hb).mp hB
    rw [mul32 m n hm hn] at hW'
    rw [mul32 s n hs' hn, hW', hB']
    constructor
    · rintro ⟨⟨hfW, hfb⟩, hl', hh', hbox⟩
      exact ⟨(lt32 m).mp hm, (lt32 n).mp hn, (lt32 s).mp hs', rfl, rfl, hl', hh', hfW, hfb, hbox⟩
    · rintro ⟨-, -, -, -, -, hl', hh', hfW, hfb, hbox⟩
      exact ⟨⟨hfW, hfb⟩, hl', hh', hbox⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hm, hn, hs', hW, hB, -⟩
    apply hs
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hm' := (lt32 m).mpr hm
    have hn' := (lt32 n).mpr hn
    refine ⟨⟨⟨⟨hm', hn'⟩, (lt32 s).mpr hs'⟩, ?_⟩, (hsz _ _ hb).mpr hB⟩
    rw [hsz _ _ hw, mul32 m n hm' hn']
    exact hW

/-! ### The rows -/

/-- The rows of `intervalAffineBatch`. -/
def batchRows (W b lo hi : Array Float) (m n s : UInt64) : Array Interval :=
  LeanExe.build (s * m) fun e =>
    add (rowDot W lo hi (e % m * n) (e / m * n) n) (point b[(e % m).toNat]!)

theorem intervalAffineBatch_eq (W b lo hi : Array Float) (m n s : UInt64) :
    intervalAffineBatch W b lo hi m n s =
      if validBatch W b lo hi m n s then collect (batchRows W b lo hi m n s) (s * m)
      else ⟨3, #[], #[]⟩ := rfl

theorem batch_count {m s : UInt64} (hm : m.toNat < 2 ^ 32) (hs : s.toNat < 2 ^ 32) :
    (s * m).toNat = s.toNat * m.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)

/-- Output `k m + i` of the batch is row `i` of the affine map on input `k`. -/
theorem batchRows_get {W b lo hi : Array Float} {m n s : UInt64}
    (hV : ValidBatch W b lo hi m.toNat n.toNat s.toNat) {k i : ℕ} (hk : k < s.toNat)
    (hix : i < m.toNat) :
    (batchRows W b lo hi m n s)[k * m.toNat + i]! =
      add (dotLoop (row W n.toNat i) (rowArr lo (k * n.toNat) n.toNat)
        (rowArr hi (k * n.toNat) n.toNat)) (point b[i]!) := by
  obtain ⟨hm, hn, hs, -⟩ := hV
  have he : k * m.toNat + i < (s * m).toNat := by
    rw [batch_count hm hs]; nlinarith
  have hlt : k * m.toNat + i < 2 ^ 64 := he.trans (s * m).toNat_lt
  rw [batchRows, LeanExe.Dialect.build_get he]
  have hmod : (UInt64.ofNat (k * m.toNat + i) % m).toNat = i := by
    rw [UInt64.toNat_mod, ofNat_toNat hlt, Nat.mul_add_mod_of_lt hix]
  have hdiv : (UInt64.ofNat (k * m.toNat + i) / m).toNat = k := by
    rw [UInt64.toNat_div, ofNat_toNat hlt, Nat.mul_comm,
      Nat.mul_add_div (by omega : 0 < m.toNat), Nat.div_eq_of_lt hix, add_zero]
  have hoff : (UInt64.ofNat (k * m.toNat + i) % m * n).toNat = i * n.toNat := by
    rw [UInt64.toNat_mul, hmod]; exact Nat.mod_eq_of_lt (by nlinarith)
  have hzoff : (UInt64.ofNat (k * m.toNat + i) / m * n).toNat = k * n.toNat := by
    rw [UInt64.toNat_mul, hdiv]; exact Nat.mod_eq_of_lt (by nlinarith)
  rw [rowDot_eq _ _ _ _ _ _ (by rw [hoff]; nlinarith) (by rw [hzoff]; nlinarith), hoff, hzoff, hmod]
  rfl

/-! ### Statuses -/

theorem intervalAffineBatch_status (W b lo hi : Array Float) (m n s : UInt64) :
    ((intervalAffineBatch W b lo hi m n s).status = 0 ∨
        (intervalAffineBatch W b lo hi m n s).status = 1 ∨
        (intervalAffineBatch W b lo hi m n s).status = 3) ∧
      ((intervalAffineBatch W b lo hi m n s).status = 3 ↔ validBatch W b lo hi m n s = false) ∧
      ((intervalAffineBatch W b lo hi m n s).status ≠ 0 →
        (intervalAffineBatch W b lo hi m n s).lo = #[] ∧
          (intervalAffineBatch W b lo hi m n s).hi = #[]) := by
  rw [intervalAffineBatch_eq]
  cases hv : validBatch W b lo hi m n s
  · simp
  · obtain ⟨-, h01, -, hne⟩ := collect_spec (batchRows W b lo hi m n s) (s * m)
    simp only [ite_true, Bool.true_eq_false, iff_false]
    refine ⟨?_, ?_, hne⟩ <;> rcases h01 with h | h <;> simp [h]

/-! ### The facts of one input -/

theorem slice_facts {W b lo hi : Array Float} {m n s : ℕ} (hV : ValidBatch W b lo hi m n s)
    {k : ℕ} (hk : k < s) :
    vec n (rowArr lo (k * n) n) ≤ vec n (rowArr hi (k * n) n) ∧
      ∀ j < n, Finite (rowArr lo (k * n) n)[j]!.toBits ∧ Finite (rowArr hi (k * n) n)[j]!.toBits := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hbox⟩ := hV
  have hj : ∀ j < n, k * n + j < s * n := fun j hj => by nlinarith
  refine ⟨fun j => ?_, fun j hjn => ?_⟩
  · simp only [vec, rowArr_get _ _ j.isLt]
    exact (hbox _ (hj j j.isLt)).2.2
  · rw [rowArr_get _ _ hjn, rowArr_get _ _ hjn]
    exact ⟨(hbox _ (hj j hjn)).1, (hbox _ (hj j hjn)).2.1⟩

/-! ### Soundness, distance, and acceptance -/

/-- **Soundness of the batched map.**  An accepted result comes from valid input, has output arrays
of `s m` finite ends, and for every input `k` contains every coordinate of `W z + b` for every `z`
of input `k`'s box, at outputs `k m` to `k m + m - 1`; each end lies within
`(n + 1) ((Sₖᵢ + |bᵢ|) 2^-49 + 2^-1071)` of the exact end, for `lo` of fewer than `2^29`
elements. -/
theorem intervalAffineBatch_sound {W b lo hi : Array Float} {m n s : UInt64}
    (hw : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64) (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 64)
    (h : (intervalAffineBatch W b lo hi m n s).status = 0) :
    let r := intervalAffineBatch W b lo hi m n s
    let M := mat m.toNat n.toNat W
    let c := vec m.toNat b
    ValidBatch W b lo hi m.toNat n.toNat s.toNat ∧ r.lo.size = s.toNat * m.toNat ∧
      r.hi.size = s.toNat * m.toNat ∧
      (∀ e < s.toNat * m.toNat, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits) ∧
      ∀ k < s.toNat,
        (∀ z ∈ Set.Icc (slice n.toNat k lo) (slice n.toNat k hi),
          M *ᵥ z + c ∈ Set.Icc (slice m.toNat k r.lo) (slice m.toNat k r.hi)) ∧
        ∀ i : Fin m.toNat,
          |slice m.toNat k r.lo i - affLower M c (slice n.toNat k lo) (slice n.toNat k hi) i| ≤
            (n.toNat + 1) * ((magnitude (M i) (slice n.toNat k lo) (slice n.toNat k hi) + |c i|) /
              2 ^ 49 + 1 / 2 ^ 1071) ∧
          |slice m.toNat k r.hi i - affUpper M c (slice n.toNat k lo) (slice n.toNat k hi) i| ≤
            (n.toNat + 1) * ((magnitude (M i) (slice n.toNat k lo) (slice n.toNat k hi) + |c i|) /
              2 ^ 49 + 1 / 2 ^ 1071) := by
  intro r M c
  have hv : validBatch W b lo hi m n s = true := by
    by_contra hv
    have h3 := (intervalAffineBatch_status W b lo hi m n s).2.1.mpr (by simpa using hv)
    rw [h] at h3
    exact absurd h3 (by decide)
  have hV := (validBatch_iff hw hb (hl.trans (by norm_num)) hh).mp hv
  have hcol : ∀ k < s.toNat, n.toNat < 2 ^ 29 := fun k hk => by
    have e : lo.size = s.toNat * n.toNat := hV.2.2.2.2.2.1
    have : n.toNat ≤ s.toNat * n.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hr : r = collect (batchRows W b lo hi m n s) (s * m) := by
    show intervalAffineBatch W b lo hi m n s = _
    rw [intervalAffineBatch_eq, ite_eq_left hv]
  have h' : (collect (batchRows W b lo hi m n s) (s * m)).status = 0 := by rw [← hr]; exact h
  have hcount := batch_count hV.1 hV.2.2.1
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec (batchRows W b lo hi m n s) (s * m)
  have hrows := hacc.mp h'
  obtain ⟨s1, s2, -⟩ := hshape h'
  rw [hcount] at s1 s2 hrows
  have hidx : ∀ k < s.toNat, ∀ i < m.toNat, k * m.toNat + i < s.toNat * m.toNat :=
    fun k hk i hix => by nlinarith
  have hrow : ∀ k (hk : k < s.toNat) i (hix : i < m.toNat),
      (add (dotLoop (row W n.toNat i) (rowArr lo (k * n.toNat) n.toNat)
        (rowArr hi (k * n.toNat) n.toNat)) (point b[i]!)).status = 0 := by
    intro k hk i hix
    rw [← batchRows_get hV hk hix]
    exact hrows _ (hidx k hk i hix)
  have hout : ∀ k (hk : k < s.toNat) i (hix : i < m.toNat),
      r.lo[k * m.toNat + i]! = (add (dotLoop (row W n.toNat i) (rowArr lo (k * n.toNat) n.toNat)
        (rowArr hi (k * n.toNat) n.toNat)) (point b[i]!)).lo ∧
      r.hi[k * m.toNat + i]! = (add (dotLoop (row W n.toNat i) (rowArr lo (k * n.toNat) n.toNat)
        (rowArr hi (k * n.toNat) n.toNat)) (point b[i]!)).hi := by
    intro k hk i hix
    rw [hr, ← batchRows_get hV hk hix]
    exact out_get h' (by rw [hcount]; exact hidx k hk i hix)
  refine ⟨hV, by rw [hr]; exact s1, by rw [hr]; exact s2, fun e he => ?_, fun k hk => ⟨?_, ?_⟩⟩
  · have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at he; omega
    have hk : e / m.toNat < s.toNat := (Nat.div_lt_iff_lt_mul hm0).mpr he
    have hix : e % m.toNat < m.toNat := Nat.mod_lt _ hm0
    have he' : e = e / m.toNat * m.toNat + e % m.toNat := (Nat.div_add_mod' e m.toNat).symm
    obtain ⟨o1, o2⟩ := hout _ hk _ hix
    obtain ⟨hle, -⟩ := slice_facts hV hk
    have hc := affRow_contains (m := m.toNat) hix (n.toNat_lt) (hrow _ hk _ hix)
      (z := vec n.toNat (rowArr lo (e / m.toNat * n.toNat) n.toNat)) ⟨le_refl _, hle⟩
    rw [he', o1, o2]
    exact ⟨hc.2.1, hc.2.2.1⟩
  · intro z hz
    rw [← vec_slice, ← vec_slice] at hz
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hc := affRow_contains (m := m.toNat) i.isLt n.toNat_lt (hrow k hk i i.isLt) hz
      show value r.lo[k * m.toNat + i.val]!.toBits ≤ _
      rw [(hout k hk i i.isLt).1]
      exact hc.2.2.2.1
    · have hc := affRow_contains (m := m.toNat) i.isLt n.toNat_lt (hrow k hk i i.isLt) hz
      show _ ≤ value r.hi[k * m.toNat + i.val]!.toBits
      rw [(hout k hk i i.isLt).2]
      exact hc.2.2.2.2
  · intro i
    obtain ⟨dl, dh⟩ := affRow_near (hcol k hk) (hrow k hk i i.isLt)
    obtain ⟨E1, E2, E3⟩ := row_ends (W := W) (lo := rowArr lo (k * n.toNat) n.toNat)
      (hi := rowArr hi (k * n.toNat) n.toNat) (n := n.toNat) i
    rw [vec_slice, vec_slice] at E1 E2 E3
    rw [affLower_apply, affUpper_apply, E1, E2, E3]
    simp only [slice, c, vec, (hout k hk i i.isLt).1, (hout k hk i i.isLt).2]
    exact ⟨dl, dh⟩

/-- **Acceptance of the batched map.**  Valid input with `lo` of fewer than `2^29` elements whose
rows all have `Sₖᵢ + |bᵢ| ≤ 2^898` on every input `k` is accepted. -/
theorem intervalAffineBatch_accepts {W b lo hi : Array Float} {m n s : UInt64}
    (hl29 : lo.size < 2 ^ 29) (hV : ValidBatch W b lo hi m.toNat n.toNat s.toNat)
    (hm : ∀ k < s.toNat, ∀ i : Fin m.toNat,
      magnitude (mat m.toNat n.toNat W i) (slice n.toNat k lo) (slice n.toNat k hi) +
        |vec m.toNat b i| ≤ 2 ^ 898) :
    (intervalAffineBatch W b lo hi m n s).status = 0 := by
  have hV' := hV
  obtain ⟨hm32, hn32, hs32, hW, hB, hL, hH, hfW, hfb, hbox⟩ := hV'
  have hw : W.size < 2 ^ 64 := by rw [hW]; nlinarith
  have hl : lo.size < 2 ^ 64 := by rw [hL]; nlinarith
  have hh : hi.size < 2 ^ 64 := by rw [hH]; nlinarith
  have hv : validBatch W b lo hi m n s = true :=
    (validBatch_iff hw (by omega) hl hh).mpr hV
  have hcount := batch_count hm32 hs32
  rw [intervalAffineBatch_eq, ite_eq_left hv]
  refine (collect_spec _ (s * m)).1.mpr fun e he => ?_
  rw [hcount] at he
  have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at he; omega
  have hk : e / m.toNat < s.toNat := (Nat.div_lt_iff_lt_mul hm0).mpr he
  have hix : e % m.toNat < m.toNat := Nat.mod_lt _ hm0
  have hn : n.toNat < 2 ^ 29 := by
    have hs0 : 0 < s.toNat := lt_of_le_of_lt (Nat.zero_le _) hk
    have : n.toNat ≤ s.toNat * n.toNat := Nat.le_mul_of_pos_left n.toNat hs0
    omega
  rw [(Nat.div_add_mod' e m.toNat).symm, batchRows_get hV hk hix]
  have hf : ∀ j < n.toNat, Finite (row W n.toNat (e % m.toNat))[j]!.toBits ∧
      Finite (rowArr lo (e / m.toNat * n.toNat) n.toNat)[j]!.toBits ∧
      Finite (rowArr hi (e / m.toNat * n.toNat) n.toNat)[j]!.toBits := fun j hj => by
    obtain ⟨-, hfin⟩ := slice_facts hV hk
    rw [row, rowArr_get W _ hj]
    exact ⟨hfW _ (by nlinarith), hfin j hj⟩
  have := hm _ hk ⟨_, hix⟩
  have E := (row_ends (W := W) (lo := rowArr lo (e / m.toNat * n.toNat) n.toNat)
    (hi := rowArr hi (e / m.toNat * n.toNat) n.toNat) (n := n.toNat) ⟨_, hix⟩).2.2
  rw [vec_slice, vec_slice] at E
  rw [E] at this
  exact affRow_accepts hn hf (hfb _ hix) this

/-! ### The rows as interval dot products -/

/-- On valid input, output `k m + i` of the batch uses the interval dot product on row `i` of `W`
and input `k`'s intervals. -/
theorem intervalDot_batch_row {W b lo hi : Array Float} {m n s : ℕ}
    (hV : ValidBatch W b lo hi m n s) {k i : ℕ} (hk : k < s) (hix : i < m) :
    intervalDot (W.extract (i * n) (i * n + n)) (lo.extract (k * n) (k * n + n))
        (hi.extract (k * n) (k * n + n)) =
      dotLoop (row W n i) (rowArr lo (k * n) n) (rowArr hi (k * n) n) := by
  have hV' := hV
  obtain ⟨hm, hn, hs, hW, -, hL, hH, hfW, -, hbox⟩ := hV'
  have hle : i * n + n ≤ W.size := by rw [hW]; nlinarith
  have hlel : k * n + n ≤ lo.size := by rw [hL]; nlinarith
  have hleh : k * n + n ≤ hi.size := by rw [hH]; nlinarith
  rw [← rowArr_extract hle, ← rowArr_extract hlel, ← rowArr_extract hleh]
  show intervalDot (row W n i) _ _ = _
  have hsz : (row W n i).size = n := row_size W n i
  have hv : validDot (row W n i) (rowArr lo (k * n) n) (rowArr hi (k * n) n) = true := by
    rw [validDot_iff (by omega) (by rw [rowArr_size]; omega) (by rw [rowArr_size]; omega)]
    refine ⟨by rw [rowArr_size, hsz], by rw [rowArr_size, hsz], fun j hj => ?_⟩
    rw [hsz] at hj
    rw [row, rowArr_get W _ hj, rowArr_get lo _ hj, rowArr_get hi _ hj]
    exact ⟨hfW _ (by nlinarith), hbox _ (by nlinarith)⟩
  rw [intervalDot_eq, ite_eq_left hv]

/-- **The rows of `intervalAffineBatch`.**  On valid input, the result is accepted exactly when, for
every input `k` and row `i`, the interval dot product of row `i` with input `k`'s intervals
plus the bias, `add (intervalDot …) (point b[i])`, is accepted, and then output `k m + i` holds its
ends.  The compiled export computes `intervalAffineBatch` by `compiled.intervalAffineBatch.trapFree`,
so this fixes the export's outputs as well. -/
theorem intervalAffineBatch_rows {W b lo hi : Array Float} {m n s : UInt64}
    (hV : ValidBatch W b lo hi m.toNat n.toNat s.toNat) :
    let r := intervalAffineBatch W b lo hi m n s
    let d := fun k i => add (intervalDot (W.extract (i * n.toNat) (i * n.toNat + n.toNat))
      (lo.extract (k * n.toNat) (k * n.toNat + n.toNat))
      (hi.extract (k * n.toNat) (k * n.toNat + n.toNat))) (point b[i]!)
    (r.status = 0 ↔ ∀ k < s.toNat, ∀ i < m.toNat, (d k i).status = 0) ∧
      (r.status = 0 → ∀ k < s.toNat, ∀ i < m.toNat,
        r.lo[k * m.toNat + i]! = (d k i).lo ∧ r.hi[k * m.toNat + i]! = (d k i).hi) := by
  intro r d
  have hV' := hV
  obtain ⟨hm32, hn32, hs32, hW, hB, hL, hH, -⟩ := hV'
  have hv := (validBatch_iff (W := W) (b := b) (lo := lo) (hi := hi) (m := m) (n := n) (s := s)
    (by rw [hW]; nlinarith) (by omega) (by rw [hL]; nlinarith) (by rw [hH]; nlinarith)).mpr hV
  have hr : r = collect (batchRows W b lo hi m n s) (s * m) := by
    show intervalAffineBatch W b lo hi m n s = _
    rw [intervalAffineBatch_eq, ite_eq_left hv]
  have hcount := batch_count hV.1 hV.2.2.1
  have hd : ∀ k < s.toNat, ∀ i < m.toNat, (batchRows W b lo hi m n s)[k * m.toNat + i]! = d k i :=
    fun k hk i hix => by
      rw [batchRows_get hV hk hix, ← intervalDot_batch_row hV hk hix]
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec (batchRows W b lo hi m n s) (s * m)
  rw [hr, hcount] at *
  refine ⟨hacc.trans ⟨fun H k hk i hix => ?_, fun H e he => ?_⟩, fun h k hk i hix => ?_⟩
  · rw [← hd k hk i hix]; exact H _ (by nlinarith)
  · have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at he; omega
    have hk : e / m.toNat < s.toNat := (Nat.div_lt_iff_lt_mul hm0).mpr he
    have hix : e % m.toNat < m.toNat := Nat.mod_lt _ hm0
    rw [(Nat.div_add_mod' e m.toNat).symm, hd _ hk _ hix]
    exact H _ hk _ hix
  · rw [← hd k hk i hix]
    exact (hshape h).2.2 _ (by nlinarith)

end Library.Numerics.LinearAlgebra.Interval.Affine
