module

public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Program
public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Spec
public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Proof

@[expose] public section

/-!
Soundness of the midpoint-radius product.  `radOf_sound` states that a finite radius of
`[l, u]` about `midOf l u` contains the interval: `|m - μ| + ρ ≤ r` for its midpoint `μ` and radius
`ρ`.  `radCol_eq`, with the error-inflated matrix product's `selDotCol_eq` and `magBoundCol_eq`,
equates the program's loops with loops on the arrays of row `i` and column `j` (`mrEntry_eq`), and
`mrCore_accepted` states for an accepted entry of `1 ≤ k` terms that its midpoint `c` and radius
`R` satisfy `|c - Σₜ m̃Aₜ m̃Bₜ| + Σₜ |m̃Aₜ| r̃Bₜ + r̃Aₜ (|m̃Bₜ| + r̃Bₜ) ≤ R`: the error-inflated dot
product's `errBound_covers` bounds the error of the midpoint sum, `radSum_ge` the outward sum of
the radius terms, and the radius adds them rounded up.  `mrTerm_iso` gives this bound for the
exact midpoints and radii from that for the computed ones, so `entry_mr` gives
`|c - (μA μB)ᵢⱼ| + Γᵢⱼ ≤ R`, and `mr_contains` then places every entry of `X Y` between the ends
(`midRadMul_sound`).
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MidRad

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Inflated
open Library.Numerics.LinearAlgebra.Inflated.MatMul (colArr colArr_size colArr_get vec_col
  off_toNat stride_toNat selDotCol_eq magBoundCol_eq mul_toNat index_split)
open Library.Numerics.LinearAlgebra.Interval.Affine (rowArr rowArr_get rowArr_size row row_size
  vec_row validBox validBox_iff mat)
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### Words -/

theorem infWord_bits : infWord.toBits = 0x7FF0000000000000 := by
  unfold infWord
  rw [LeanExe.ProofKit.F64Bits.toBits_ofBits]
  decide

theorem infWord_not_finite : ¬Finite infWord.toBits := by
  rw [infWord_bits, ← LeanExe.ProofKit.F64Order.finiteBits_iff]
  decide

theorem finite_of_abs_finite {x : Float} (h : Finite x.abs.toBits) : Finite x.toBits := by
  rw [LeanExe.ProofKit.F64Bits.toBits_abs, abs_eq_absBits] at h
  rw [← LeanExe.ProofKit.F64Order.finiteBits_iff] at h ⊢
  simp only [LeanExe.ProofKit.F64Order.finiteBits, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    LeanExe.ProofKit.F64Order.absBits_toNat] at h ⊢
  rwa [show absBits x.toBits = LeanExe.ProofKit.F64Order.absBits x.toBits from rfl,
    LeanExe.ProofKit.F64Order.absBits_toNat, Nat.mod_mod] at h

/-! ### The conversion of an input interval -/

/-- **Sound rounding of the midpoint and radius.**  For finite `l ≤ u`, a finite radius
`r = radOf l u` about the finite midpoint `m = midOf l u` is at least `|m - μ| + ρ`, with
`μ = (l + u) / 2` and `ρ = (u - l) / 2`, so `[l, u]` lies in `[m - r, m + r]`. -/
theorem radOf_sound {l u : Float} (hlu : value l.toBits ≤ value u.toBits)
    (hr : Finite (radOf l u).toBits) :
    Finite (midOf l u).toBits ∧ 0 ≤ value (radOf l u).toBits ∧
      |value (midOf l u).toBits - (value l.toBits + value u.toBits) / 2| +
          (value u.toBits - value l.toBits) / 2 ≤ value (radOf l u).toBits := by
  unfold radOf at hr ⊢
  dsimp only at hr ⊢
  by_cases h : ((outSub true (midOf l u) l).status == 0 &&
      (outSub true u (midOf l u)).status == 0) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨fm, -, sa⟩ := outSub_accepted h.1
    obtain ⟨-, -, sb⟩ := outSub_accepted h.2
    obtain ⟨fa, ba⟩ := upper sa
    obtain ⟨fb, bb⟩ := upper sb
    obtain ⟨-, em⟩ := fmax_value fa fb
    rw [em]
    refine ⟨fm, ?_, ?_⟩
    · have := le_max_left (value (outSub true (midOf l u) l).value.toBits)
        (value (outSub true u (midOf l u)).value.toBits)
      have := le_max_right (value (outSub true (midOf l u) l).value.toBits)
        (value (outSub true u (midOf l u)).value.toBits)
      linarith
    · have h1 := le_max_left (value (outSub true (midOf l u) l).value.toBits)
        (value (outSub true u (midOf l u)).value.toBits)
      have h2 := le_max_right (value (outSub true (midOf l u) l).value.toBits)
        (value (outSub true u (midOf l u)).value.toBits)
      rcases le_total 0 (value (midOf l u).toBits - (value l.toBits + value u.toBits) / 2) with
        hd | hd
      · rw [abs_of_nonneg hd]; linarith
      · rw [abs_of_nonpos hd]; linarith
  · rw [ite_eq_right h] at hr
    exact absurd hr infWord_not_finite

/-! ### The radius terms -/

/-- An accepted radius term has finite operands and is at least `|a| rb + ra (|b| + rb)` for a
radius `ra ≥ 0`. -/
theorem radTerm_ge {a ra b rb : Float} (h : (radTerm a ra b rb).status = 0)
    (hra : Finite ra.toBits → 0 ≤ value ra.toBits) :
    Finite a.toBits ∧ Finite ra.toBits ∧ Finite b.toBits ∧ Finite rb.toBits ∧
      Finite (radTerm a ra b rb).value.toBits ∧
      mrTerm (value a.toBits) (value ra.toBits) (value b.toBits) (value rb.toBits) ≤
        value (radTerm a ra b rb).value.toBits := by
  unfold radTerm at h ⊢
  dsimp only at h ⊢
  by_cases c1 : ((outMul true a.abs rb).status == 0 && (outAdd true b.abs rb).status == 0) = true
  swap
  · rw [ite_eq_right c1] at h; exact absurd h (by decide)
  rw [ite_eq_left c1] at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at c1
  by_cases c2 : ((outMul true ra (outAdd true b.abs rb).value).status == 0) = true
  swap
  · rw [ite_eq_right c2] at h; exact absurd h (by decide)
  rw [ite_eq_left c2] at h ⊢
  simp only [beq_iff_eq] at c2
  obtain ⟨fa, frb, sx⟩ := outMul_accepted c1.1
  obtain ⟨fb, -, sy⟩ := outAdd_accepted c1.2
  obtain ⟨fra, -, sz⟩ := outMul_accepted c2
  obtain ⟨-, -, ss⟩ := outAdd_accepted h
  obtain ⟨-, bx⟩ := upper sx
  obtain ⟨-, by'⟩ := upper sy
  obtain ⟨-, bz⟩ := upper sz
  obtain ⟨fs, bs⟩ := upper ss
  rw [abs_value] at bx by'
  have hra0 := hra fra
  have : value ra.toBits * (|value b.toBits| + value rb.toBits) ≤
      value ra.toBits * value (outAdd true b.abs rb).value.toBits :=
    mul_le_mul_of_nonneg_left by' hra0
  refine ⟨finite_of_abs_finite fa, fra, finite_of_abs_finite fb, frb, fs, ?_⟩
  unfold mrTerm
  linarith

/-- The radius loop on whole arrays: `radCol` on the arrays of a row and a column. -/
def radSum (w rw z rz : Array Float) : Checked :=
  LeanExe.loop w.size.toUInt64 (⟨0, 0.0⟩ : Checked) fun t s =>
    let u := radTerm w[t.toNat]! rw[t.toNat]! z[t.toNat]! rz[t.toNat]!
    if s.status == 0 && u.status == 0 then outAdd true s.value u.value else rejectedChecked

theorem radCol_eq (mA rA mB rB : Array Float) (aoff j p k : UInt64)
    (ha : aoff.toNat + k.toNat < 2 ^ 64) (hj : j.toNat < p.toNat)
    (hkp : k.toNat * p.toNat < 2 ^ 64) :
    radCol mA rA mB rB aoff j p k =
      radSum (rowArr mA aoff.toNat k.toNat) (rowArr rA aoff.toNat k.toNat)
        (colArr mB j.toNat p.toNat k.toNat) (colArr rB j.toNat p.toNat k.toNat) := by
  unfold radCol radSum
  rw [rowArr_size, show k.toNat.toUInt64 = k by simp]
  apply LeanExe.Dialect.loop_congr
  intro t ht s
  obtain ⟨e1, e2⟩ := off_toNat ha ht
  have e3 := stride_toNat hkp hj ht
  simp only [e1, e2, e3, rowArr_get _ _ ht, colArr_get _ ht]

/-- The exact radius `Σ_{t<k} |wₜ| rzₜ + rwₜ (|zₜ| + rzₜ)` of the first `k` terms. -/
noncomputable def radReal (w rw z rz : Array Float) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k, mrTerm (val w t) (val rw t) (val z t) (val rz t)

/-- An accepted state of `radSum` after `k` terms has finite operands so far, and its value is
finite and at least the exact radius of those terms. -/
def RadGe (w rw z rz : Array Float) (k : ℕ) (s : Checked) : Prop :=
  s.status = 0 → Finite s.value.toBits ∧
    (∀ t < k, Finite w[t]!.toBits ∧ Finite rw[t]!.toBits ∧ Finite z[t]!.toBits ∧
      Finite rz[t]!.toBits) ∧ radReal w rw z rz k ≤ value s.value.toBits

/-- **The radius sum.**  An accepted `radSum` has finite operands, and its value is finite and at
least `Σₜ |wₜ| rzₜ + rwₜ (|zₜ| + rzₜ)`, for radii `rwₜ ≥ 0`. -/
theorem radSum_ge {w rw z rz : Array Float} (hw : w.size < 2 ^ 64)
    (hrw : ∀ t < w.size, Finite rw[t]!.toBits → 0 ≤ value rw[t]!.toBits)
    (h : (radSum w rw z rz).status = 0) :
    Finite (radSum w rw z rz).value.toBits ∧
      (∀ t < w.size, Finite w[t]!.toBits ∧ Finite rw[t]!.toBits ∧ Finite z[t]!.toBits ∧
        Finite rz[t]!.toBits) ∧
      radReal w rw z rz w.size ≤ value (radSum w rw z rz).value.toBits := by
  unfold radSum at h ⊢
  have := LeanExe.Dialect.loop_induction (n := w.size.toUInt64) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun t s =>
      let u := radTerm w[t.toNat]! rw[t.toNat]! z[t.toNat]! rz[t.toNat]!
      if s.status == 0 && u.status == 0 then outAdd true s.value u.value else rejectedChecked)
    (RadGe w rw z rz)
    (fun _ => ⟨zero_lit_value.1, fun t ht => absurd ht (Nat.not_lt_zero _),
      by simp [radReal, zero_lit_value.2]⟩)
    (fun k s hk ih hs => by
      rw [toNat_toUInt64 hw] at hk
      simp only [ofNat_toNat (hk.trans hw)] at hs ⊢
      obtain ⟨ss, ts, hs', he⟩ := addUp_accepted hs
      rw [he]
      obtain ⟨-, -, so⟩ := outAdd_accepted hs'
      obtain ⟨fr, b⟩ := upper so
      obtain ⟨-, hf, hle⟩ := ih ss
      obtain ⟨f1, f2, f3, f4, -, tb⟩ := radTerm_ge ts (hrw k hk)
      refine ⟨fr, fun t ht => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
        · exact hf t ht
        · subst ht; exact ⟨f1, f2, f3, f4⟩
      · rw [radReal, Finset.sum_range_succ]
        rw [radReal] at hle
        linarith)
  rw [toNat_toUInt64 hw] at this
  exact this h

/-! ### An entry as a computation on a row and a column -/

/-- The radius of an entry before the ends: the radius sum plus the error bound of the midpoint
sum, rounded up. -/
def radius (w rw z rz : Array Float) : Checked :=
  outAdd true (radSum w rw z rz).value (errBound w z z).value

/-- `mrEntry` on whole arrays. -/
def mrCore (w rw z rz : Array Float) : MREntry :=
  let n := w.size.toUInt64
  if n == 0 then ⟨0, 0.0, 0.0, 0.0, 0.0⟩
  else if n < 4503599627370496 then
    let s := magBound w z z
    if s.status == 0 && s.value ≤ magLimit then
      let e := budget n s.value
      let g := radSum w rw z rz
      if e.status == 0 && g.status == 0 then
        let r := outAdd true g.value e.value
        if r.status == 0 then
          let c := selDot false w z z
          let x := join true (outSub false c r.value) (outAdd true c r.value)
          ⟨x.status, x.lo, x.hi, c, r.value⟩
        else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
      else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
    else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

/-- **An entry of the program is the midpoint-radius product of a row and a column.** -/
theorem mrEntry_eq (mA rA mB rB : Array Float) (aoff j p k : UInt64)
    (ha : aoff.toNat + k.toNat < 2 ^ 64) (hj : j.toNat < p.toNat)
    (hkp : k.toNat * p.toNat < 2 ^ 64) :
    mrEntry mA rA mB rB aoff j p k =
      mrCore (rowArr mA aoff.toNat k.toNat) (rowArr rA aoff.toNat k.toNat)
        (colArr mB j.toNat p.toNat k.toNat) (colArr rB j.toNat p.toNat k.toNat) := by
  unfold mrEntry mrCore
  rw [rowArr_size, show k.toNat.toUInt64 = k by simp, selDotCol_eq _ _ _ _ _ _ _ _ ha hj hkp,
    magBoundCol_eq _ _ _ _ _ _ _ ha hj hkp, radCol_eq _ _ _ _ _ _ _ _ ha hj hkp]

theorem mrCore_zero {w rw z rz : Array Float} (h : w.size = 0) :
    mrCore w rw z rz = ⟨0, 0.0, 0.0, 0.0, 0.0⟩ := by
  unfold mrCore
  rw [h]
  rfl

theorem mrCore_status (w rw z rz : Array Float) :
    (mrCore w rw z rz).status = 0 ∨ (mrCore w rw z rz).status = 1 := by
  unfold mrCore join
  dsimp only
  split_ifs <;> simp

/-- **The accepted entries.**  Zeros for no terms, and otherwise, for fewer than `2^52` terms, an
accepted magnitude bound at most `2^1021`, an accepted error bound and radius sum, an accepted
radius, and the ends of the midpoint sum moved by the radius outward. -/
theorem mrCore_cases {w rw z rz : Array Float} (hw : w.size < 2 ^ 64)
    (h : (mrCore w rw z rz).status = 0) :
    (w.size = 0 ∧ mrCore w rw z rz = ⟨0, 0.0, 0.0, 0.0, 0.0⟩) ∨
      (0 < w.size ∧ w.size < 2 ^ 52 ∧ (magBound w z z).status = 0 ∧
        (Finite (magBound w z z).value.toBits → value (magBound w z z).value.toBits ≤ 2 ^ 1021) ∧
        (errBound w z z).status = 0 ∧ (radSum w rw z rz).status = 0 ∧
        (radius w rw z rz).status = 0 ∧
        (outSub false (selDot false w z z) (radius w rw z rz).value).status = 0 ∧
        (outAdd true (selDot false w z z) (radius w rw z rz).value).status = 0 ∧
        mrCore w rw z rz = ⟨0, (outSub false (selDot false w z z) (radius w rw z rz).value).value,
          (outAdd true (selDot false w z z) (radius w rw z rz).value).value,
          selDot false w z z, (radius w rw z rz).value⟩) := by
  unfold mrCore at h ⊢
  simp only at h ⊢
  by_cases h0 : (w.size.toUInt64 == 0) = true
  · rw [ite_eq_left h0]
    exact Or.inl ⟨size_zero_of hw h0, rfl⟩
  rw [ite_eq_right h0] at h ⊢
  have hpos : 0 < w.size :=
    Nat.pos_of_ne_zero fun he => h0 (by rw [he]; rfl)
  by_cases h1 : w.size.toUInt64 < 4503599627370496
  swap
  · rw [ite_eq_right h1] at h
    exact absurd h (by decide)
  rw [ite_eq_left h1] at h ⊢
  by_cases h2 : ((magBound w z z).status == 0 && (magBound w z z).value ≤ magLimit) = true
  swap
  · rw [ite_eq_right h2] at h
    exact absurd h (by decide)
  rw [ite_eq_left h2] at h ⊢
  obtain ⟨hms, hml⟩ := magTest h2
  by_cases h3 : ((budget w.size.toUInt64 (magBound w z z).value).status == 0 &&
      (radSum w rw z rz).status == 0) = true
  swap
  · rw [ite_eq_right h3] at h
    exact absurd h (by decide)
  rw [ite_eq_left h3] at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  by_cases h4 : ((outAdd true (radSum w rw z rz).value
      (budget w.size.toUInt64 (magBound w z z).value).value).status == 0) = true
  swap
  · rw [ite_eq_right h4] at h
    exact absurd h (by decide)
  rw [ite_eq_left h4] at h ⊢
  simp only [beq_iff_eq] at h4
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  refine Or.inr ⟨hpos, size_lt_of hw h1, hms, hml, h3.1, h3.2, h4, hl, hh, ?_⟩
  rw [he]
  rfl

/-- **An accepted entry of `1 ≤ n` terms.**  Its words are finite, the midpoint is the sum of the
products rounded to nearest, the ends are the midpoint moved by the radius outward, every
operand is finite, and the radius is at least the error of the midpoint sum plus
`Σₜ |wₜ| rzₜ + rwₜ (|zₜ| + rzₜ)`. -/
theorem mrCore_accepted {w rw z rz : Array Float} (hw : w.size < 2 ^ 64)
    (hz : z.size = w.size)
    (hrw : ∀ t < w.size, Finite rw[t]!.toBits → 0 ≤ value rw[t]!.toBits)
    (hpos : 0 < w.size) (h : (mrCore w rw z rz).status = 0) :
    let x := mrCore w rw z rz
    Finite x.lo.toBits ∧ Finite x.hi.toBits ∧ Finite x.mid.toBits ∧ Finite x.rad.toBits ∧
      x.mid = selDot false w z z ∧ x.rad = (radius w rw z rz).value ∧
      x.lo = (outSub false x.mid x.rad).value ∧ x.hi = (outAdd true x.mid x.rad).value ∧
      (∀ t < w.size, Finite w[t]!.toBits ∧ Finite rw[t]!.toBits ∧ Finite z[t]!.toBits ∧
        Finite rz[t]!.toBits) ∧
      |value x.mid.toBits - ∑ t ∈ Finset.range w.size, val w t * val z t| +
          radReal w rw z rz w.size ≤ value x.rad.toBits ∧
      value x.lo.toBits ≤ value x.mid.toBits - value x.rad.toBits ∧
      value x.mid.toBits + value x.rad.toBits ≤ value x.hi.toBits := by
  intro x
  rcases mrCore_cases hw h with ⟨h0, -⟩ | ⟨-, hn, hms, hml, hes, hgs, hrs, hls, hhs, he⟩
  · omega
  obtain ⟨fg, hf, hg⟩ := radSum_ge hw hrw hgs
  have hv : Valid w z z := ⟨hz, hz, fun t ht =>
    ⟨(hf t ht).1, (hf t ht).2.2.1, (hf t ht).2.2.1, le_rfl⟩⟩
  obtain ⟨fm, -⟩ := magBound_ge hw (fun t ht => ⟨(hf t ht).2.2.1, (hf t ht).2.2.1⟩) hms
  obtain ⟨fc, fe, dc⟩ := errBound_covers false hv hn hms (hml fm) hes
  rw [selSum_false] at dc
  have hlow : lowSum w z z w.size = ∑ t ∈ Finset.range w.size, val w t * val z t := by
    unfold lowSum
    exact Finset.sum_congr rfl fun t _ => by rw [ite_self]
  rw [hlow] at dc
  obtain ⟨-, -, sr⟩ := outAdd_accepted hrs
  obtain ⟨fr, br⟩ := upper sr
  obtain ⟨-, -, sl⟩ := outSub_accepted hls
  obtain ⟨fl, bl⟩ := lower sl
  obtain ⟨-, -, sh⟩ := outAdd_accepted hhs
  obtain ⟨fh, bh⟩ := upper sh
  have ex : x = ⟨0, (outSub false (selDot false w z z) (radius w rw z rz).value).value,
      (outAdd true (selDot false w z z) (radius w rw z rz).value).value,
      selDot false w z z, (radius w rw z rz).value⟩ := he
  rw [ex]
  refine ⟨fl, fh, fc, fr, rfl, rfl, rfl, rfl, hf, ?_, ?_, ?_⟩
  · have : value (radius w rw z rz).value.toBits ≥
        value (radSum w rw z rz).value.toBits + value (errBound w z z).value.toBits := br
    linarith
  · exact bl
  · exact bh

/-! ### The entries -/

theorem midArr_get (lo hi : Array Float) {c : UInt64} {e : ℕ} (h : e < c.toNat) :
    (midArr lo hi c)[e]! = midOf lo[e]! hi[e]! := by
  rw [midArr, LeanExe.Dialect.build_get h, ofNat_toNat (h.trans c.toNat_lt)]

theorem radArr_get (lo hi : Array Float) {c : UInt64} {e : ℕ} (h : e < c.toNat) :
    (radArr lo hi c)[e]! = radOf lo[e]! hi[e]! := by
  rw [radArr, LeanExe.Dialect.build_get h, ofNat_toNat (h.trans c.toNat_lt)]

/-- The entries of `midRadMul`. -/
def mrEntries (Alo Ahi Blo Bhi : Array Float) (m k p : UInt64) : Array MREntry :=
  LeanExe.build (m * p) fun e =>
    mrEntry (midArr Alo Ahi (m * k)) (radArr Alo Ahi (m * k)) (midArr Blo Bhi (k * p))
      (radArr Blo Bhi (k * p)) (e / p * k) (e % p) p k

theorem midRadMul_eq (Alo Ahi Blo Bhi : Array Float) (m k p : UInt64) :
    midRadMul Alo Ahi Blo Bhi m k p =
      if validMR Alo Ahi Blo Bhi m k p then collectMR (mrEntries Alo Ahi Blo Bhi m k p) (m * p)
      else ⟨3, #[], #[], #[], #[]⟩ :=
  rfl

/-- The row and column arrays of entry `(i, j)`: the midpoints and radii of row `i` of
`[Alo, Ahi]` and of column `j` of `[Blo, Bhi]`. -/
def rowMid (Alo Ahi : Array Float) (m k : UInt64) (i : ℕ) : Array Float :=
  row (midArr Alo Ahi (m * k)) k.toNat i

def rowRad (Alo Ahi : Array Float) (m k : UInt64) (i : ℕ) : Array Float :=
  row (radArr Alo Ahi (m * k)) k.toNat i

def colMid (Blo Bhi : Array Float) (k p : UInt64) (j : ℕ) : Array Float :=
  colArr (midArr Blo Bhi (k * p)) j p.toNat k.toNat

def colRad (Blo Bhi : Array Float) (k p : UInt64) (j : ℕ) : Array Float :=
  colArr (radArr Blo Bhi (k * p)) j p.toNat k.toNat

/-- Entry `(i, j)` of valid input, at index `i p + j`, is `mrCore` of the midpoints and radii of
row `i` and column `j`. -/
theorem mrEntries_get {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat) {i j : ℕ} (hix : i < m.toNat)
    (hj : j < p.toNat) :
    (mrEntries Alo Ahi Blo Bhi m k p)[i * p.toNat + j]! =
      mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
        (colRad Blo Bhi k p j) := by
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
  rw [mrEntries, LeanExe.Dialect.build_get (by rw [hmp]; exact hij),
    mrEntry_eq _ _ _ _ _ _ _ _ (by rw [hoff]; nlinarith) (by rw [hmod]; exact hj) (by nlinarith),
    hoff, hmod]
  rfl

/-! ### The assembly -/

/-- `collectMR` accepts exactly when every entry is accepted, and then returns the entries' four
fields in four arrays of length `c`; otherwise it returns status 1 with empty arrays. -/
theorem collectMR_spec (es : Array MREntry) (c : UInt64) :
    ((collectMR es c).status = 0 ↔ ∀ e < c.toNat, es[e]!.status = 0) ∧
      ((collectMR es c).status = 0 ∨ (collectMR es c).status = 1) ∧
      ((collectMR es c).status = 0 → (collectMR es c).lo.size = c.toNat ∧
        (collectMR es c).hi.size = c.toNat ∧ (collectMR es c).mid.size = c.toNat ∧
        (collectMR es c).rad.size = c.toNat ∧
        ∀ e < c.toNat, (collectMR es c).lo[e]! = es[e]!.lo ∧ (collectMR es c).hi[e]! = es[e]!.hi ∧
          (collectMR es c).mid[e]! = es[e]!.mid ∧ (collectMR es c).rad[e]! = es[e]!.rad) ∧
      ((collectMR es c).status ≠ 0 → (collectMR es c).lo = #[] ∧ (collectMR es c).hi = #[] ∧
        (collectMR es c).mid = #[] ∧ (collectMR es c).rad = #[]) := by
  have hloop : (LeanExe.loop c true fun e ok => ok && es[e.toNat]!.status == 0) = true ↔
      ∀ e < c.toNat, es[e]!.status = 0 := by
    rw [LeanExe.Dialect.loop_and_iff]
    refine forall₂_congr fun e he => ?_
    rw [ofNat_toNat (he.trans c.toNat_lt), beq_iff_eq]
  unfold collectMR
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

theorem validMR_iff {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64} (h1 : Alo.size < 2 ^ 64)
    (h2 : Ahi.size < 2 ^ 64) (h3 : Blo.size < 2 ^ 64) (h4 : Bhi.size < 2 ^ 64) :
    validMR Alo Ahi Blo Bhi m k p = true ↔ ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat := by
  unfold validMR ValidMR
  by_cases hs : (m < 4294967296 && k < 4294967296 && p < 4294967296) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, validBox_iff h1 h2, validBox_iff h3 h4]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hm, hk⟩, hp⟩ := hs
    have hm' : m.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hm
    have hk' : k.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hk
    have hp' : p.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hp
    rw [mul_toNat hm' hk', mul_toNat hk' hp']
    constructor
    · rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
      exact ⟨hm', hk', hp', a1, a2, b1, b2, a3, b3⟩
    · rintro ⟨-, -, -, a1, a2, b1, b2, a3, b3⟩
      exact ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hm, hk, hp, -⟩
    apply hs
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by simpa [UInt64.lt_iff_toNat_lt] using hm, by simpa [UInt64.lt_iff_toNat_lt] using hk⟩,
      by simpa [UInt64.lt_iff_toNat_lt] using hp⟩

theorem midRadMul_status (Alo Ahi Blo Bhi : Array Float) (m k p : UInt64) :
    ((midRadMul Alo Ahi Blo Bhi m k p).status = 0 ∨ (midRadMul Alo Ahi Blo Bhi m k p).status = 1 ∨
        (midRadMul Alo Ahi Blo Bhi m k p).status = 3) ∧
      ((midRadMul Alo Ahi Blo Bhi m k p).status = 3 ↔ validMR Alo Ahi Blo Bhi m k p = false) ∧
      ((midRadMul Alo Ahi Blo Bhi m k p).status ≠ 0 →
        (midRadMul Alo Ahi Blo Bhi m k p).lo = #[] ∧ (midRadMul Alo Ahi Blo Bhi m k p).hi = #[] ∧
        (midRadMul Alo Ahi Blo Bhi m k p).mid = #[] ∧
        (midRadMul Alo Ahi Blo Bhi m k p).rad = #[]) := by
  rw [midRadMul_eq]
  cases hv : validMR Alo Ahi Blo Bhi m k p
  · simp
  · obtain ⟨-, h01, -, hne⟩ := collectMR_spec (mrEntries Alo Ahi Blo Bhi m k p) (m * p)
    simp only [ite_true, Bool.true_eq_false, iff_false]
    refine ⟨?_, ?_, hne⟩ <;> rcases h01 with h | h <;> simp [h]

/-! ### Soundness of an entry -/

/-- The elements of the row and column arrays of entry `(i, j)`. -/
theorem rowcol_get {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat) {i j t : ℕ} (hix : i < m.toNat)
    (hj : j < p.toNat) (ht : t < k.toNat) :
    (rowMid Alo Ahi m k i)[t]! = midOf Alo[i * k.toNat + t]! Ahi[i * k.toNat + t]! ∧
      (rowRad Alo Ahi m k i)[t]! = radOf Alo[i * k.toNat + t]! Ahi[i * k.toNat + t]! ∧
      (colMid Blo Bhi k p j)[t]! = midOf Blo[t * p.toNat + j]! Bhi[t * p.toNat + j]! ∧
      (colRad Blo Bhi k p j)[t]! = radOf Blo[t * p.toNat + j]! Bhi[t * p.toNat + j]! := by
  obtain ⟨hm, hk, hp, -⟩ := hV
  have h1 : i * k.toNat + t < (m * k).toNat := by
    rw [mul_toNat hm hk]
    calc i * k.toNat + t < i * k.toNat + k.toNat := by omega
      _ = (i + 1) * k.toNat := by ring
      _ ≤ m.toNat * k.toNat := Nat.mul_le_mul_right _ hix
  have h2 : t * p.toNat + j < (k * p).toNat := by
    rw [mul_toNat hk hp]
    calc t * p.toNat + j < t * p.toNat + p.toNat := by omega
      _ = (t + 1) * p.toNat := by ring
      _ ≤ k.toNat * p.toNat := Nat.mul_le_mul_right _ ht
  simp only [rowMid, rowRad, colMid, colRad, row, rowArr_get _ _ ht, colArr_get _ ht]
  exact ⟨midArr_get _ _ h1, radArr_get _ _ h1, midArr_get _ _ h2, radArr_get _ _ h2⟩

theorem rowcol_size (Alo Ahi Blo Bhi : Array Float) (m k p : UInt64) (i j : ℕ) :
    (rowMid Alo Ahi m k i).size = k.toNat ∧ (rowRad Alo Ahi m k i).size = k.toNat ∧
      (colMid Blo Bhi k p j).size = k.toNat ∧ (colRad Blo Bhi k p j).size = k.toNat := by
  simp only [rowMid, rowRad, colMid, colRad, row_size, colArr_size, and_self]

/-- The exact midpoint and radius of an input interval of the first matrix. -/
theorem midM_A {Alo Ahi : Array Float} {m k : ℕ} (i : Fin m) (t : Fin k) :
    midM (mat m k Alo) (mat m k Ahi) i t =
        (value Alo[i.val * k + t.val]!.toBits + value Ahi[i.val * k + t.val]!.toBits) / 2 ∧
      radM (mat m k Alo) (mat m k Ahi) i t =
        (value Ahi[i.val * k + t.val]!.toBits - value Alo[i.val * k + t.val]!.toBits) / 2 := by
  simp [midM, radM, mat]

/-- The exact midpoint and radius of an input interval of the second matrix. -/
theorem midM_B {Blo Bhi : Array Float} {k p : ℕ} (t : Fin k) (j : Fin p) :
    midM (mat k p Blo) (mat k p Bhi) t j =
        (value Blo[t.val * p + j.val]!.toBits + value Bhi[t.val * p + j.val]!.toBits) / 2 ∧
      radM (mat k p Blo) (mat k p Bhi) t j =
        (value Bhi[t.val * p + j.val]!.toBits - value Blo[t.val * p + j.val]!.toBits) / 2 := by
  simp [midM, radM, mat]

/-- **An accepted entry contains the exact midpoint-radius product.**  For valid input and an
accepted entry `(i, j)` of `1 ≤ k` terms, the radius `R` and the midpoint `c` satisfy
`|c - (μA μB)ᵢⱼ| + Γᵢⱼ ≤ R`, and the ends lie beyond `c - R` and `c + R`. -/
theorem entry_mr {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat) {i j : ℕ} (hix : i < m.toNat)
    (hj : j < p.toNat) (hk0 : 0 < k.toNat)
    (hs : (mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
      (colRad Blo Bhi k p j)).status = 0) :
    let x := mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
      (colRad Blo Bhi k p j)
    let LA := mat m.toNat k.toNat Alo
    let UA := mat m.toNat k.toNat Ahi
    let LB := mat k.toNat p.toNat Blo
    let UB := mat k.toNat p.toNat Bhi
    Finite x.lo.toBits ∧ Finite x.hi.toBits ∧ Finite x.mid.toBits ∧ Finite x.rad.toBits ∧
      x.lo = (outSub false x.mid x.rad).value ∧ x.hi = (outAdd true x.mid x.rad).value ∧
      |value x.mid.toBits - (midM LA UA * midM LB UB) ⟨i, hix⟩ ⟨j, hj⟩| +
          mrRad LA UA LB UB ⟨i, hix⟩ ⟨j, hj⟩ ≤ value x.rad.toBits ∧
      value x.lo.toBits ≤ value x.mid.toBits - value x.rad.toBits ∧
      value x.mid.toBits + value x.rad.toBits ≤ value x.hi.toBits := by
  intro x LA UA LB UB
  obtain ⟨s1, s2, s3, s4⟩ := rowcol_size Alo Ahi Blo Bhi m k p i j
  have hw64 : (rowMid Alo Ahi m k i).size < 2 ^ 64 := by rw [s1]; exact k.toNat_lt
  have hAe : ∀ t < k.toNat, i * k.toNat + t < m.toNat * k.toNat := fun t ht => by
    calc i * k.toNat + t < i * k.toNat + k.toNat := by omega
      _ = (i + 1) * k.toNat := by ring
      _ ≤ m.toNat * k.toNat := Nat.mul_le_mul_right _ hix
  have hBe : ∀ t < k.toNat, t * p.toNat + j < k.toNat * p.toNat := fun t ht => by
    calc t * p.toNat + j < t * p.toNat + p.toNat := by omega
      _ = (t + 1) * p.toNat := by ring
      _ ≤ k.toNat * p.toNat := Nat.mul_le_mul_right _ ht
  have hrw : ∀ t < (rowMid Alo Ahi m k i).size,
      Finite (rowRad Alo Ahi m k i)[t]!.toBits → 0 ≤ value (rowRad Alo Ahi m k i)[t]!.toBits :=
    fun t ht hf => by
      rw [s1] at ht
      rw [(rowcol_get hV hix hj ht).2.1] at hf ⊢
      exact (radOf_sound (hV.2.2.2.2.2.2.2.1 _ (hAe t ht)).2.2 hf).2.1
  obtain ⟨fl, fh, fc, fr, -, -, el, eh, hf, hR, bl, bh⟩ :=
    mrCore_accepted hw64 (by rw [s3, s1]) hrw (by rw [s1]; exact hk0) hs
  refine ⟨fl, fh, fc, fr, el, eh, ?_, bl, bh⟩
  rw [s1] at hR hf
  -- the conversion of each input interval
  have conv : ∀ t (ht : t < k.toNat),
      |val (rowMid Alo Ahi m k i) t - midM LA UA ⟨i, hix⟩ ⟨t, ht⟩| +
          radM LA UA ⟨i, hix⟩ ⟨t, ht⟩ ≤ val (rowRad Alo Ahi m k i) t ∧
        |val (colMid Blo Bhi k p j) t - midM LB UB ⟨t, ht⟩ ⟨j, hj⟩| +
          radM LB UB ⟨t, ht⟩ ⟨j, hj⟩ ≤ val (colRad Blo Bhi k p j) t ∧
        0 ≤ radM LA UA ⟨i, hix⟩ ⟨t, ht⟩ ∧ 0 ≤ radM LB UB ⟨t, ht⟩ ⟨j, hj⟩ :=
    fun t ht => by
      obtain ⟨g1, g2, g3, g4⟩ := rowcol_get hV hix hj ht
      obtain ⟨-, fr1, -, fr2⟩ := hf t ht
      have va := hV.2.2.2.2.2.2.2.1 _ (hAe t ht)
      have vb := hV.2.2.2.2.2.2.2.2 _ (hBe t ht)
      rw [g2] at fr1
      rw [g4] at fr2
      obtain ⟨-, -, ca⟩ := radOf_sound va.2.2 fr1
      obtain ⟨-, -, cb⟩ := radOf_sound vb.2.2 fr2
      obtain ⟨ma, ra⟩ := midM_A (Alo := Alo) (Ahi := Ahi) (m := m.toNat) (k := k.toNat) ⟨i, hix⟩
        ⟨t, ht⟩
      obtain ⟨mb, rb⟩ := midM_B (Blo := Blo) (Bhi := Bhi) (k := k.toNat) (p := p.toNat)
        ⟨t, ht⟩ ⟨j, hj⟩
      simp only [val]
      rw [g1, g2, g3, g4, ma, ra, mb, rb]
      exact ⟨ca, cb, by linarith [va.2.2], by linarith [vb.2.2]⟩
  -- the exact product and Γ as sums over `t < k`
  have eprod : (midM LA UA * midM LB UB) ⟨i, hix⟩ ⟨j, hj⟩ =
      ∑ t ∈ Finset.range k.toNat, (if h : t < k.toNat then
        midM LA UA ⟨i, hix⟩ ⟨t, h⟩ * midM LB UB ⟨t, h⟩ ⟨j, hj⟩ else 0) := by
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => by rw [dite_eq_left t.isLt]
  have egam : mrRad LA UA LB UB ⟨i, hix⟩ ⟨j, hj⟩ =
      ∑ t ∈ Finset.range k.toNat, (if h : t < k.toNat then
        mrTerm (midM LA UA ⟨i, hix⟩ ⟨t, h⟩) (radM LA UA ⟨i, hix⟩ ⟨t, h⟩)
          (midM LB UB ⟨t, h⟩ ⟨j, hj⟩) (radM LB UB ⟨t, h⟩ ⟨j, hj⟩) else 0) := by
    rw [mrRad_apply, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => by rw [dite_eq_left t.isLt]
  have iso : ∀ t ∈ Finset.range k.toNat,
      |val (rowMid Alo Ahi m k i) t * val (colMid Blo Bhi k p j) t -
          (if h : t < k.toNat then midM LA UA ⟨i, hix⟩ ⟨t, h⟩ * midM LB UB ⟨t, h⟩ ⟨j, hj⟩
            else 0)| +
        (if h : t < k.toNat then
          mrTerm (midM LA UA ⟨i, hix⟩ ⟨t, h⟩) (radM LA UA ⟨i, hix⟩ ⟨t, h⟩)
            (midM LB UB ⟨t, h⟩ ⟨j, hj⟩) (radM LB UB ⟨t, h⟩ ⟨j, hj⟩) else 0) ≤
        mrTerm (val (rowMid Alo Ahi m k i) t) (val (rowRad Alo Ahi m k i) t)
          (val (colMid Blo Bhi k p j) t) (val (colRad Blo Bhi k p j) t) := fun t ht => by
    have ht' := Finset.mem_range.mp ht
    rw [dite_eq_left ht', dite_eq_left ht']
    obtain ⟨c1, c2, r1, r2⟩ := conv t ht'
    exact mrTerm_iso r1 r2 c1 c2
  have hsum := Finset.sum_le_sum iso
  rw [Finset.sum_add_distrib] at hsum
  have tri : |value x.mid.toBits - (midM LA UA * midM LB UB) ⟨i, hix⟩ ⟨j, hj⟩| ≤
      |value x.mid.toBits - ∑ t ∈ Finset.range k.toNat,
          val (rowMid Alo Ahi m k i) t * val (colMid Blo Bhi k p j) t| +
        ∑ t ∈ Finset.range k.toNat,
          |val (rowMid Alo Ahi m k i) t * val (colMid Blo Bhi k p j) t -
            (if h : t < k.toNat then midM LA UA ⟨i, hix⟩ ⟨t, h⟩ * midM LB UB ⟨t, h⟩ ⟨j, hj⟩
              else 0)| := by
    rw [eprod]
    have := abs_sub_le (value x.mid.toBits)
      (∑ t ∈ Finset.range k.toNat, val (rowMid Alo Ahi m k i) t * val (colMid Blo Bhi k p j) t)
      (∑ t ∈ Finset.range k.toNat, (if h : t < k.toNat then
        midM LA UA ⟨i, hix⟩ ⟨t, h⟩ * midM LB UB ⟨t, h⟩ ⟨j, hj⟩ else 0))
    rw [← Finset.sum_sub_distrib] at this
    exact this.trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  rw [egam]
  unfold radReal at hR
  linarith

/-- An accepted entry has finite words, and for every admissible pair its ends contain
`(X Y)ᵢⱼ`. -/
theorem entry_contains {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat) {i j : ℕ} (hix : i < m.toNat)
    (hj : j < p.toNat)
    (hs : (mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
      (colRad Blo Bhi k p j)).status = 0) :
    let x := mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
      (colRad Blo Bhi k p j)
    Finite x.lo.toBits ∧ Finite x.hi.toBits ∧ Finite x.mid.toBits ∧ Finite x.rad.toBits ∧
      ∀ (X : Matrix (Fin m.toNat) (Fin k.toNat) ℝ) (Y : Matrix (Fin k.toNat) (Fin p.toNat) ℝ),
        (∀ i t, mat m.toNat k.toNat Alo i t ≤ X i t ∧ X i t ≤ mat m.toNat k.toNat Ahi i t) →
        (∀ t j, mat k.toNat p.toNat Blo t j ≤ Y t j ∧ Y t j ≤ mat k.toNat p.toNat Bhi t j) →
        value x.lo.toBits ≤ (X * Y) ⟨i, hix⟩ ⟨j, hj⟩ ∧
          (X * Y) ⟨i, hix⟩ ⟨j, hj⟩ ≤ value x.hi.toBits := by
  intro x
  rcases Nat.eq_zero_or_pos k.toNat with h0 | hk0
  · have hz : x = ⟨0, 0.0, 0.0, 0.0, 0.0⟩ :=
      mrCore_zero (by rw [(rowcol_size Alo Ahi Blo Bhi m k p i j).1, h0])
    rw [hz]
    refine ⟨zero_lit_value.1, zero_lit_value.1, zero_lit_value.1, zero_lit_value.1,
      fun X Y _ _ => ?_⟩
    have e : (X * Y) ⟨i, hix⟩ ⟨j, hj⟩ = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun t _ => absurd t.isLt (by omega)
    rw [e, zero_lit_value.2]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨fl, fh, fc, fr, -, -, hR, bl, bh⟩ := entry_mr hV hix hj hk0 hs
  refine ⟨fl, fh, fc, fr, fun X Y hX hY => ?_⟩
  have hc := abs_le.mp (mr_contains hX hY ⟨i, hix⟩ ⟨j, hj⟩)
  have hd := abs_le.mp (le_refl |value x.mid.toBits -
    (midM (mat m.toNat k.toNat Alo) (mat m.toNat k.toNat Ahi) *
      midM (mat k.toNat p.toNat Blo) (mat k.toNat p.toNat Bhi)) ⟨i, hix⟩ ⟨j, hj⟩|)
  constructor <;> linarith [hd.1, hd.2]

/-- **Soundness of the midpoint-radius product.**  An accepted result comes from valid input, has
four arrays of `m p` finite words, and for every pair `X` in `[Alo, Ahi]` and `Y` in `[Blo, Bhi]`
contains every entry of `X Y`, all at once. -/
theorem midRadMul_sound {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (h1 : Alo.size < 2 ^ 64) (h2 : Ahi.size < 2 ^ 64) (h3 : Blo.size < 2 ^ 64)
    (h4 : Bhi.size < 2 ^ 64) (h : (midRadMul Alo Ahi Blo Bhi m k p).status = 0) :
    let r := midRadMul Alo Ahi Blo Bhi m k p
    ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat ∧ r.lo.size = m.toNat * p.toNat ∧
      r.hi.size = m.toNat * p.toNat ∧ r.mid.size = m.toNat * p.toNat ∧
      r.rad.size = m.toNat * p.toNat ∧
      (∀ e < m.toNat * p.toNat, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits ∧
        Finite r.mid[e]!.toBits ∧ Finite r.rad[e]!.toBits) ∧
      ∀ (X : Matrix (Fin m.toNat) (Fin k.toNat) ℝ) (Y : Matrix (Fin k.toNat) (Fin p.toNat) ℝ),
        (∀ i t, mat m.toNat k.toNat Alo i t ≤ X i t ∧ X i t ≤ mat m.toNat k.toNat Ahi i t) →
        (∀ t j, mat k.toNat p.toNat Blo t j ≤ Y t j ∧ Y t j ≤ mat k.toNat p.toNat Bhi t j) →
        ∀ i j, mat m.toNat p.toNat r.lo i j ≤ (X * Y) i j ∧
          (X * Y) i j ≤ mat m.toNat p.toNat r.hi i j := by
  intro r
  by_cases hv : validMR Alo Ahi Blo Bhi m k p = true
  · have hV := (validMR_iff h1 h2 h3 h4).mp hv
    have hmp := mul_toNat hV.1 hV.2.2.1
    have hr : r = collectMR (mrEntries Alo Ahi Blo Bhi m k p) (m * p) := by
      show midRadMul Alo Ahi Blo Bhi m k p = _
      rw [midRadMul_eq, ite_eq_left hv]
    have h' : (collectMR (mrEntries Alo Ahi Blo Bhi m k p) (m * p)).status = 0 := by
      rw [← hr]; exact h
    rw [hr]
    obtain ⟨hacc, -, hshape, -⟩ := collectMR_spec (mrEntries Alo Ahi Blo Bhi m k p) (m * p)
    have hall := hacc.mp h'
    obtain ⟨s1, s2, s3, s4, hget⟩ := hshape h'
    rw [hmp] at s1 s2 s3 s4 hall hget
    have hent : ∀ i (hix : i < m.toNat) j (hj : j < p.toNat),
        (mrCore (rowMid Alo Ahi m k i) (rowRad Alo Ahi m k i) (colMid Blo Bhi k p j)
          (colRad Blo Bhi k p j)).status = 0 := fun i hix j hj => by
      rw [← mrEntries_get hV hix hj]
      exact hall _ (by
        calc i * p.toNat + j < i * p.toNat + p.toNat := by omega
          _ = (i + 1) * p.toNat := by ring
          _ ≤ m.toNat * p.toNat := Nat.mul_le_mul_right _ hix)
    refine ⟨hV, s1, s2, s3, s4, fun e he => ?_, fun X Y hX hY i j => ?_⟩
    · obtain ⟨hix, hj, hee⟩ := index_split he
      obtain ⟨g1, g2, g3, g4⟩ := hget e he
      rw [g1, g2, g3, g4, hee, mrEntries_get hV hix hj]
      obtain ⟨f1, f2, f3, f4, -⟩ := entry_contains hV hix hj (hent _ hix _ hj)
      exact ⟨f1, f2, f3, f4⟩
    · have hidx : i.val * p.toNat + j.val < m.toNat * p.toNat := by
        calc i.val * p.toNat + j.val < i.val * p.toNat + p.toNat := by omega
          _ = (i.val + 1) * p.toNat := by ring
          _ ≤ m.toNat * p.toNat := Nat.mul_le_mul_right _ i.isLt
      obtain ⟨g1, g2, -, -⟩ := hget _ hidx
      obtain ⟨-, -, -, -, hc⟩ := entry_contains hV i.isLt j.isLt (hent _ i.isLt _ j.isLt)
      have := hc X Y hX hY
      simp only [mat]
      rw [g1, g2, mrEntries_get hV i.isLt j.isLt]
      exact this
  · have h3' := (midRadMul_status Alo Ahi Blo Bhi m k p).2.1.mpr (by simpa using hv)
    rw [h] at h3'
    exact absurd h3' (by decide)

end Library.Numerics.LinearAlgebra.Inflated.MidRad
