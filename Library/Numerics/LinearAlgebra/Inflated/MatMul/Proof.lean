module

public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Program
public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Spec
public import Library.Numerics.LinearAlgebra.Inflated.Accept
public import Library.Numerics.LinearAlgebra.Interval.Affine.Accept

@[expose] public section

/-!
Soundness of the interval matrix product by error inflation.  `selDotCol_eq` and `magBoundCol_eq`
equate the program's loops, which read row `i` of `A` at offset `i k` and column `j` of the box with
stride `p`, with the error-inflated dot product's `selDot` and `magBound` on the arrays
`rowArr A (i k) k` and `colArr lo j p k`, by `LeanExe.Dialect.loop_congr` and exact index
arithmetic below `2^64`.  An entry is then `entryCore` of those arrays (`entry_eq`), whose status
and ends are those of `dotCore` (`entryCore_status`, `entryCore_ends`) and whose magnitude and
error fields are `magBound` and `errBound` (`entryCore_bounds`) of the error-inflated dot product.
`entries_get` locates entry `(i, j)` at index `i p + j`, `collectMat_spec` assembles the four
arrays, and `intervalMatMul_sound` states the inclusion of every entry of `M Z` for every `Z` of
the box.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MatMul

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (rowArr rowArr_get rowArr_size row row_size
  vec_row allFinite allFinite_iff validBox validBox_iff mat)
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### Columns as arrays -/

/-- Column `j` of a matrix of `k` rows and `p` columns stored by rows, as an array. -/
def colArr (xs : Array Float) (j p k : ℕ) : Array Float :=
  Array.ofFn fun t : Fin k => xs[t.val * p + j]!

theorem colArr_size (xs : Array Float) (j p k : ℕ) : (colArr xs j p k).size = k := by
  simp [colArr]

theorem colArr_get (xs : Array Float) {j p k t : ℕ} (h : t < k) :
    (colArr xs j p k)[t]! = xs[t * p + j]! := by
  simp [colArr, h]

/-- The values of column `j` are column `j` of the matrix. -/
theorem vec_col {xs : Array Float} {k p j : ℕ} (hj : j < p) :
    vec k (colArr xs j p k) = (mat k p xs)ᵀ ⟨j, hj⟩ := by
  funext t
  simp only [vec, mat, Matrix.transpose_apply, colArr_get xs t.isLt]

/-! ### Index arithmetic -/

theorem off_toNat {aoff k : UInt64} (h : aoff.toNat + k.toNat < 2 ^ 64) {t : ℕ} (ht : t < k.toNat) :
    (aoff + UInt64.ofNat t).toNat = aoff.toNat + t ∧ (UInt64.ofNat t).toNat = t := by
  have ht' : (UInt64.ofNat t).toNat = t := ofNat_toNat (by omega)
  refine ⟨?_, ht'⟩
  rw [UInt64.toNat_add, ht']
  exact Nat.mod_eq_of_lt (by omega)

theorem stride_toNat {j p k : UInt64} (hkp : k.toNat * p.toNat < 2 ^ 64) (hj : j.toNat < p.toNat)
    {t : ℕ} (ht : t < k.toNat) :
    (UInt64.ofNat t * p + j).toNat = t * p.toNat + j.toNat := by
  have h1 : t * p.toNat + j.toNat < 2 ^ 64 := by
    calc t * p.toNat + j.toNat < t * p.toNat + p.toNat := by omega
      _ = (t + 1) * p.toNat := by ring
      _ ≤ k.toNat * p.toNat := Nat.mul_le_mul_right _ ht
      _ < 2 ^ 64 := hkp
  have hk := k.toNat_lt
  have ht' : (UInt64.ofNat t).toNat = t := ofNat_toNat (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_mul, ht', Nat.mod_eq_of_lt (by omega : t * p.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt h1]

/-! ### An entry as the error-inflated dot product -/

theorem selDotCol_eq (up : Bool) (A lo hi : Array Float) (aoff j p k : UInt64)
    (ha : aoff.toNat + k.toNat < 2 ^ 64) (hj : j.toNat < p.toNat)
    (hkp : k.toNat * p.toNat < 2 ^ 64) :
    selDotCol up A lo hi aoff j p k =
      selDot up (rowArr A aoff.toNat k.toNat) (colArr lo j.toNat p.toNat k.toNat)
        (colArr hi j.toNat p.toNat k.toNat) := by
  unfold selDotCol selDot
  rw [rowArr_size, show k.toNat.toUInt64 = k by simp]
  apply LeanExe.Dialect.loop_congr
  intro t ht s
  obtain ⟨e1, e2⟩ := off_toNat ha ht
  have e3 := stride_toNat hkp hj ht
  simp only [e1, e2, e3, rowArr_get _ _ ht, colArr_get _ ht]

theorem magBoundCol_eq (A lo hi : Array Float) (aoff j p k : UInt64)
    (ha : aoff.toNat + k.toNat < 2 ^ 64) (hj : j.toNat < p.toNat)
    (hkp : k.toNat * p.toNat < 2 ^ 64) :
    magBoundCol A lo hi aoff j p k =
      magBound (rowArr A aoff.toNat k.toNat) (colArr lo j.toNat p.toNat k.toNat)
        (colArr hi j.toNat p.toNat k.toNat) := by
  unfold magBoundCol magBound
  rw [rowArr_size, show k.toNat.toUInt64 = k by simp]
  apply LeanExe.Dialect.loop_congr
  intro t ht s
  obtain ⟨e1, e2⟩ := off_toNat ha ht
  have e3 := stride_toNat hkp hj ht
  simp only [e1, e2, e3, rowArr_get _ _ ht, colArr_get _ ht]

/-- `entry` on whole arrays: the error-inflated dot product's `dotCore` with its magnitude and
error bounds. -/
def entryCore (w lo hi : Array Float) : Entry :=
  let n := w.size.toUInt64
  if n == 0 then ⟨0, 0.0, 0.0, 0.0, 0.0⟩
  else if n < 4503599627370496 then
    let s := magBound w lo hi
    if s.status == 0 && s.value ≤ magLimit then
      let e := budget n s.value
      if e.status == 0 then
        let r := join true (outSub false (selDot false w lo hi) e.value)
          (outAdd true (selDot true w lo hi) e.value)
        ⟨r.status, r.lo, r.hi, s.value, e.value⟩
      else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
    else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

/-- **An entry of the program is the error-inflated dot product of a row and a column.** -/
theorem entry_eq (A lo hi : Array Float) (aoff j p k : UInt64)
    (ha : aoff.toNat + k.toNat < 2 ^ 64) (hj : j.toNat < p.toNat)
    (hkp : k.toNat * p.toNat < 2 ^ 64) :
    entry A lo hi aoff j p k =
      entryCore (rowArr A aoff.toNat k.toNat) (colArr lo j.toNat p.toNat k.toNat)
        (colArr hi j.toNat p.toNat k.toNat) := by
  unfold entry entryCore
  rw [rowArr_size, show k.toNat.toUInt64 = k by simp, selDotCol_eq _ _ _ _ _ _ _ _ ha hj hkp,
    selDotCol_eq _ _ _ _ _ _ _ _ ha hj hkp, magBoundCol_eq _ _ _ _ _ _ _ ha hj hkp]

theorem entryCore_status (w lo hi : Array Float) :
    (entryCore w lo hi).status = (dotCore w lo hi).status := by
  unfold entryCore dotCore
  dsimp only
  split_ifs <;> rfl

theorem entryCore_ends (w lo hi : Array Float) :
    (entryCore w lo hi).lo = (dotCore w lo hi).lo ∧ (entryCore w lo hi).hi = (dotCore w lo hi).hi := by
  unfold entryCore dotCore
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- An accepted entry of `1 ≤ n` terms holds the error-inflated dot product's magnitude bound and
error bound. -/
theorem entryCore_bounds {w lo hi : Array Float} (hw : w.size < 2 ^ 64) (hn : 0 < w.size)
    (h : (entryCore w lo hi).status = 0) :
    (entryCore w lo hi).mag = (magBound w lo hi).value ∧
      (entryCore w lo hi).err = (errBound w lo hi).value := by
  unfold entryCore at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h0
  · exact absurd (size_zero_of hw h0) (by omega)
  · exact ⟨rfl, rfl⟩
  all_goals exact absurd h (by decide)

theorem entryCore_zero {w lo hi : Array Float} (h : w.size = 0) :
    entryCore w lo hi = ⟨0, 0.0, 0.0, 0.0, 0.0⟩ := by
  unfold entryCore
  rw [h]
  rfl

/-- Row `i` and column `j` of valid input are valid input of the dot product. -/
theorem valid_entry {A lo hi : Array Float} {m k p i j : ℕ} (hV : ValidProd A lo hi m k p)
    (hix : i < m) (hj : j < p) : Valid (row A k i) (colArr lo j p k) (colArr hi j p k) := by
  obtain ⟨-, -, -, -, -, -, hfA, hbox⟩ := hV
  refine ⟨by rw [row_size, colArr_size], by rw [row_size, colArr_size], fun t ht => ?_⟩
  rw [row_size] at ht
  have hjt : t * p + j < k * p := by
    calc t * p + j < t * p + p := by omega
      _ = (t + 1) * p := by ring
      _ ≤ k * p := Nat.mul_le_mul_right _ ht
  rw [row, rowArr_get A _ ht, colArr_get lo ht, colArr_get hi ht]
  exact ⟨hfA _ (by nlinarith), hbox _ hjt⟩

/-! ### The entries -/

/-- The entries of `intervalMatMul`. -/
def entries (A lo hi : Array Float) (m k p : UInt64) : Array Entry :=
  LeanExe.build (m * p) fun e => entry A lo hi (e / p * k) (e % p) p k

theorem intervalMatMul_eq (A lo hi : Array Float) (m k p : UInt64) :
    intervalMatMul A lo hi m k p =
      if validProd A lo hi m k p then collectMat (entries A lo hi m k p) (m * p)
      else ⟨3, #[], #[], #[], #[]⟩ :=
  rfl

theorem mul_toNat {a b : UInt64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]
  exact Nat.mod_eq_of_lt (by nlinarith)

/-- Entry `(i, j)` of valid input, at index `i p + j`, is `entryCore` of row `i` and column `j`. -/
theorem entries_get {A lo hi : Array Float} {m k p : UInt64}
    (hV : ValidProd A lo hi m.toNat k.toNat p.toNat) {i j : ℕ} (hix : i < m.toNat)
    (hj : j < p.toNat) :
    (entries A lo hi m k p)[i * p.toNat + j]! =
      entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat) (colArr hi j p.toNat k.toNat) := by
  obtain ⟨hm, hk, hp, -⟩ := hV
  have hmp := mul_toNat hm hp
  have hij : i * p.toNat + j < m.toNat * p.toNat := by
    calc i * p.toNat + j < i * p.toNat + p.toNat := by omega
      _ = (i + 1) * p.toNat := by ring
      _ ≤ m.toNat * p.toNat := Nat.mul_le_mul_right _ hix
  have hE : (UInt64.ofNat (i * p.toNat + j)).toNat = i * p.toNat + j :=
    ofNat_toNat (by nlinarith)
  have hp0 : 0 < p.toNat := by omega
  have hdiv : (UInt64.ofNat (i * p.toNat + j) / p).toNat = i := by
    rw [UInt64.toNat_div, hE, Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hj,
      zero_add]
  have hmod : (UInt64.ofNat (i * p.toNat + j) % p).toNat = j := by
    rw [UInt64.toNat_mod, hE, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hoff : (UInt64.ofNat (i * p.toNat + j) / p * k).toNat = i * k.toNat := by
    rw [UInt64.toNat_mul, hdiv]
    exact Nat.mod_eq_of_lt (by nlinarith)
  rw [entries, LeanExe.Dialect.build_get (by rw [hmp]; exact hij),
    entry_eq _ _ _ _ _ _ _ (by rw [hoff]; nlinarith) (by rw [hmod]; exact hj) (by nlinarith), hoff,
    hmod]
  rfl

/-! ### The assembly -/

/-- `collectMat` accepts exactly when every entry is accepted, and then returns the entries' four
fields in four arrays of length `c`; otherwise it returns status 1 with empty arrays. -/
theorem collectMat_spec (es : Array Entry) (c : UInt64) :
    ((collectMat es c).status = 0 ↔ ∀ e < c.toNat, es[e]!.status = 0) ∧
      ((collectMat es c).status = 0 ∨ (collectMat es c).status = 1) ∧
      ((collectMat es c).status = 0 → (collectMat es c).lo.size = c.toNat ∧
        (collectMat es c).hi.size = c.toNat ∧ (collectMat es c).mag.size = c.toNat ∧
        (collectMat es c).err.size = c.toNat ∧
        ∀ e < c.toNat, (collectMat es c).lo[e]! = es[e]!.lo ∧ (collectMat es c).hi[e]! = es[e]!.hi ∧
          (collectMat es c).mag[e]! = es[e]!.mag ∧ (collectMat es c).err[e]! = es[e]!.err) ∧
      ((collectMat es c).status ≠ 0 → (collectMat es c).lo = #[] ∧ (collectMat es c).hi = #[] ∧
        (collectMat es c).mag = #[] ∧ (collectMat es c).err = #[]) := by
  have hloop : (LeanExe.loop c true fun e ok => ok && es[e.toNat]!.status == 0) = true ↔
      ∀ e < c.toNat, es[e]!.status = 0 := by
    rw [LeanExe.Dialect.loop_and_iff]
    refine forall₂_congr fun e he => ?_
    rw [ofNat_toNat (he.trans c.toNat_lt), beq_iff_eq]
  unfold collectMat
  by_cases h : (LeanExe.loop c true fun e ok => ok && es[e.toNat]!.status == 0) = true
  · rw [ite_eq_left h]
    refine ⟨⟨fun _ => hloop.mp h, fun _ => rfl⟩, Or.inl rfl,
      fun _ => ⟨LeanExe.Dialect.build_size _ _, LeanExe.Dialect.build_size _ _,
        LeanExe.Dialect.build_size _ _, LeanExe.Dialect.build_size _ _, fun e he => ?_⟩,
      fun h0 => absurd rfl h0⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [LeanExe.Dialect.build_get he, ofNat_toNat (he.trans c.toNat_lt)]
  · rw [ite_eq_right h]
    exact ⟨⟨fun h0 => absurd h0 (by decide), fun H => absurd (hloop.mpr H) h⟩, Or.inr rfl,
      fun h0 => absurd h0 (by decide), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ### The input check and the statuses -/

theorem validProd_iff {A lo hi : Array Float} {m k p : UInt64} (hA : A.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) :
    validProd A lo hi m k p = true ↔ ValidProd A lo hi m.toNat k.toNat p.toNat := by
  unfold validProd ValidProd
  by_cases hs : (m < 4294967296 && k < 4294967296 && p < 4294967296 &&
      A.size.toUInt64 == m * k) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, allFinite_iff hA, validBox_iff hl hh]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    obtain ⟨⟨⟨hm, hk⟩, hp⟩, he⟩ := hs
    have hm' : m.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hm
    have hk' : k.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hk
    have hp' : p.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hp
    have hA' : A.size = m.toNat * k.toNat := by
      rw [← mul_toNat hm' hk', ← he, toNat_toUInt64 hA]
    rw [hA', mul_toNat hk' hp']
    constructor
    · rintro ⟨hf, hl', hh', hb⟩
      exact ⟨hm', hk', hp', rfl, hl', hh', hf, hb⟩
    · rintro ⟨-, -, -, -, hl', hh', hf, hb⟩
      exact ⟨hf, hl', hh', hb⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hm, hk, hp, hA', -⟩
    apply hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨by simpa [UInt64.lt_iff_toNat_lt] using hm, by simpa [UInt64.lt_iff_toNat_lt] using hk⟩,
      by simpa [UInt64.lt_iff_toNat_lt] using hp⟩, ?_⟩
    apply UInt64.toNat_inj.mp
    rw [toNat_toUInt64 hA, mul_toNat hm hk, hA']

theorem intervalMatMul_status (A lo hi : Array Float) (m k p : UInt64) :
    ((intervalMatMul A lo hi m k p).status = 0 ∨ (intervalMatMul A lo hi m k p).status = 1 ∨
        (intervalMatMul A lo hi m k p).status = 3) ∧
      ((intervalMatMul A lo hi m k p).status = 3 ↔ validProd A lo hi m k p = false) ∧
      ((intervalMatMul A lo hi m k p).status ≠ 0 →
        (intervalMatMul A lo hi m k p).lo = #[] ∧ (intervalMatMul A lo hi m k p).hi = #[] ∧
        (intervalMatMul A lo hi m k p).mag = #[] ∧ (intervalMatMul A lo hi m k p).err = #[]) := by
  rw [intervalMatMul_eq]
  cases hv : validProd A lo hi m k p
  · simp
  · obtain ⟨-, h01, -, hne⟩ := collectMat_spec (entries A lo hi m k p) (m * p)
    simp only [ite_true, Bool.true_eq_false, iff_false]
    refine ⟨?_, ?_, hne⟩ <;> rcases h01 with h | h <;> simp [h]

/-! ### Soundness -/

/-- An accepted entry has finite ends that contain `(M Z)ᵢⱼ` for every `Z` of the box, and finite
magnitude and error fields. -/
theorem entry_contains {A lo hi : Array Float} {m k p i j : ℕ} (hV : ValidProd A lo hi m k p)
    (hix : i < m) (hj : j < p)
    (hs : (entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0) :
    let x := entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)
    Finite x.lo.toBits ∧ Finite x.hi.toBits ∧ Finite x.mag.toBits ∧ Finite x.err.toBits ∧
      ∀ Z : Matrix (Fin k) (Fin p) ℝ, (∀ t c, mat k p lo t c ≤ Z t c ∧ Z t c ≤ mat k p hi t c) →
        value x.lo.toBits ≤ (mat m k A * Z) ⟨i, hix⟩ ⟨j, hj⟩ ∧
          (mat m k A * Z) ⟨i, hix⟩ ⟨j, hj⟩ ≤ value x.hi.toBits := by
  intro x
  have hVe := valid_entry hV hix hj
  have hk64 : (row A k i).size < 2 ^ 64 := by rw [row_size]; exact lt_trans hV.2.1 (by norm_num)
  have s1 : (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0 := by
    rw [← entryCore_status]; exact hs
  obtain ⟨el, eh⟩ := entryCore_ends (row A k i) (colArr lo j p k) (colArr hi j p k)
  obtain ⟨f1, f2, b1, b2⟩ := dotCore_ends hVe hk64 s1
  have hmf : Finite x.mag.toBits ∧ Finite x.err.toBits := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have := entryCore_zero (w := row A k i) (lo := colArr lo j p k) (hi := colArr hi j p k)
        (by rw [row_size, h0])
      show Finite (entryCore _ _ _).mag.toBits ∧ Finite (entryCore _ _ _).err.toBits
      rw [this]
      exact ⟨zero_lit_value.1, zero_lit_value.1⟩
    · obtain ⟨em, ee⟩ := entryCore_bounds hk64 (by rw [row_size]; exact hpos) hs
      rcases dotCore_cases hk64 s1 with ⟨h0, -⟩ | ⟨-, hn, hms, -, hes, -, -, -⟩
      · rw [row_size] at h0; omega
      obtain ⟨fm, -⟩ := magBound_ge hk64
        (fun t ht => ⟨(hVe.2.2 t ht).2.1, (hVe.2.2 t ht).2.2.1⟩) hms
      have hS0 := magSum_nonneg (row A k i) (colArr lo j p k) (colArr hi j p k) (row A k i).size
      obtain ⟨-, hSm⟩ := magBound_ge hk64
        (fun t ht => ⟨(hVe.2.2 t ht).2.1, (hVe.2.2 t ht).2.2.1⟩) hms
      obtain ⟨fe, -⟩ := budget_ge (by rw [toNat_toUInt64 hk64]; exact hn) (hS0.trans hSm) hes
      show Finite (entryCore _ _ _).mag.toBits ∧ Finite (entryCore _ _ _).err.toBits
      rw [em, ee]
      exact ⟨fm, fe⟩
  refine ⟨by rw [show x.lo = _ from el]; exact f1, by rw [show x.hi = _ from eh]; exact f2,
    hmf.1, hmf.2, fun Z hZ => ?_⟩
  rw [← lowerEnd_eq, row_size, vec_row hix, vec_col hj, vec_col hj] at b1
  rw [← upperEnd_eq, row_size, vec_row hix, vec_col hj, vec_col hj] at b2
  rw [mul_apply_col, show x.lo = _ from el, show x.hi = _ from eh]
  exact ⟨b1.trans (lowerEnd_le (col_mem hZ ⟨j, hj⟩)), (le_upperEnd (col_mem hZ ⟨j, hj⟩)).trans b2⟩

/-- Index `e < m p` is entry `(e / p, e mod p)`. -/
theorem index_split {e m p : ℕ} (he : e < m * p) :
    e / p < m ∧ e % p < p ∧ e = e / p * p + e % p := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by simp [h] at he
  refine ⟨?_, Nat.mod_lt _ hp, (Nat.div_add_mod' e p).symm⟩
  exact (Nat.div_lt_iff_lt_mul hp).mpr he

/-- **Soundness of the interval matrix product by error inflation.**  An accepted result comes
from valid input, has four arrays of `m p` finite words, and contains every entry of `M Z` for every
`Z` of the box, all at once. -/
theorem intervalMatMul_sound {A lo hi : Array Float} {m k p : UInt64} (hA : A.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (h : (intervalMatMul A lo hi m k p).status = 0) :
    let r := intervalMatMul A lo hi m k p
    ValidProd A lo hi m.toNat k.toNat p.toNat ∧ r.lo.size = m.toNat * p.toNat ∧
      r.hi.size = m.toNat * p.toNat ∧ r.mag.size = m.toNat * p.toNat ∧
      r.err.size = m.toNat * p.toNat ∧
      (∀ e < m.toNat * p.toNat, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits ∧
        Finite r.mag[e]!.toBits ∧ Finite r.err[e]!.toBits) ∧
      ∀ Z : Matrix (Fin k.toNat) (Fin p.toNat) ℝ,
        (∀ t c, mat k.toNat p.toNat lo t c ≤ Z t c ∧ Z t c ≤ mat k.toNat p.toNat hi t c) →
        ∀ i j, mat m.toNat p.toNat r.lo i j ≤ (mat m.toNat k.toNat A * Z) i j ∧
          (mat m.toNat k.toNat A * Z) i j ≤ mat m.toNat p.toNat r.hi i j := by
  intro r
  by_cases hv : validProd A lo hi m k p = true
  · have hV := (validProd_iff hA hl hh).mp hv
    have hmp := mul_toNat hV.1 hV.2.2.1
    have hr : r = collectMat (entries A lo hi m k p) (m * p) := by
      show intervalMatMul A lo hi m k p = _
      rw [intervalMatMul_eq, ite_eq_left hv]
    have h' : (collectMat (entries A lo hi m k p) (m * p)).status = 0 := by rw [← hr]; exact h
    rw [hr]
    obtain ⟨hacc, -, hshape, -⟩ := collectMat_spec (entries A lo hi m k p) (m * p)
    have hall := hacc.mp h'
    obtain ⟨s1, s2, s3, s4, hget⟩ := hshape h'
    rw [hmp] at s1 s2 s3 s4 hall hget
    have hent : ∀ i (hix : i < m.toNat) j (hj : j < p.toNat),
        (entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat)
          (colArr hi j p.toNat k.toNat)).status = 0 := fun i hix j hj => by
      rw [← entries_get hV hix hj]
      exact hall _ (by
        calc i * p.toNat + j < i * p.toNat + p.toNat := by omega
          _ = (i + 1) * p.toNat := by ring
          _ ≤ m.toNat * p.toNat := Nat.mul_le_mul_right _ hix)
    refine ⟨hV, s1, s2, s3, s4, fun e he => ?_, fun Z hZ i j => ?_⟩
    · obtain ⟨hix, hj, hee⟩ := index_split he
      obtain ⟨g1, g2, g3, g4⟩ := hget e he
      rw [g1, g2, g3, g4, hee, entries_get hV hix hj]
      obtain ⟨f1, f2, f3, f4, -⟩ := entry_contains hV hix hj (hent _ hix _ hj)
      exact ⟨f1, f2, f3, f4⟩
    · have hidx : i.val * p.toNat + j.val < m.toNat * p.toNat := by
        calc i.val * p.toNat + j.val < i.val * p.toNat + p.toNat := by omega
          _ = (i.val + 1) * p.toNat := by ring
          _ ≤ m.toNat * p.toNat := Nat.mul_le_mul_right _ i.isLt
      obtain ⟨g1, g2, -, -⟩ := hget _ hidx
      obtain ⟨-, -, -, -, hc⟩ := entry_contains hV i.isLt j.isLt (hent _ i.isLt _ j.isLt)
      have := hc Z hZ
      simp only [mat]
      rw [g1, g2, entries_get hV i.isLt j.isLt]
      exact this
  · have h3 := (intervalMatMul_status A lo hi m k p).2.1.mpr (by simpa using hv)
    rw [h] at h3
    exact absurd h3 (by decide)

end Library.Numerics.LinearAlgebra.Inflated.MatMul
