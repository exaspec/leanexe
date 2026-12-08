module

public import Library.Numerics.Interval.AffineForms.Spec
public import Library.Numerics.LinearAlgebra.Interval.Affine.Batch
public import Library.Numerics.LinearAlgebra.Interval.Affine.Accept

@[expose] public section

/-!
The checks and the scalar steps of the forms.  `validForms_iff` and `validFormAffine_iff` turn the
programs' checks into the predicates of `Spec.lean`.  `absF` is exact, `mid` returns a float of
`[lo, hi]`, and the bound of an accepted `offset lo hi x` bounds `|y - x|` for every `y` of
`[lo, hi]` (`offset_sound`), exceeds `max (hi - x) (x - lo)` by at most one outward rounding
(`offset_near`), and is accepted for a width below `2^899` (`offset_accepts`).
-/

namespace Library.Numerics.Interval.AffineForms

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open LeanExe.ProofKit
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### The checks -/

theorem zero_le_iff {x : Float} (hx : Finite x.toBits) : (0.0 : Float) ≤ x ↔ 0 ≤ value x.toBits := by
  rw [le_iff_value zero_lit_value.1 hx, zero_lit_value.2]

theorem allNonneg_iff {xs : Array Float} (h : xs.size < 2 ^ 64) :
    allNonneg xs = true ↔ ∀ k < xs.size, Finite xs[k]!.toBits ∧ 0 ≤ value xs[k]!.toBits := by
  unfold allNonneg
  rw [LeanExe.Dialect.loop_and_iff, toNat_toUInt64 h]
  refine forall₂_congr fun k hk => ?_
  rw [ofNat_toNat (hk.trans h), Bool.and_eq_true, finite_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hf, hz⟩; exact ⟨hf, (zero_le_iff hf).mp hz⟩
  · rintro ⟨hf, hz⟩; exact ⟨hf, (zero_le_iff hf).mpr hz⟩

theorem size_iff {a : ℕ} {v : UInt64} (ha : a < 2 ^ 64) : (a.toUInt64 == v) = true ↔ a = v.toNat := by
  rw [beq_iff_eq]
  constructor
  · intro e; rw [← e, toNat_toUInt64 ha]
  · intro e; rw [e]; simp

theorem lt29_iff (a : UInt64) : a < 536870912 ↔ a.toNat < 2 ^ 29 := by
  simp [UInt64.lt_iff_toNat_lt]

theorem mul29 {a c : UInt64} (ha : a.toNat < 2 ^ 29) (hc : c.toNat < 2 ^ 29) :
    (a * c).toNat = a.toNat * c.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)

theorem add29 {a c : UInt64} (ha : a.toNat < 2 ^ 29) (hc : c.toNat < 2 ^ 29) :
    (a + c).toNat = a.toNat + c.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

theorem validForms_iff {c g r h : Array Float} {n p : UInt64} (hc : c.size < 2 ^ 64)
    (hg : g.size < 2 ^ 64) (hr : r.size < 2 ^ 64) (hh : h.size < 2 ^ 64) :
    validForms c g r h n p = true ↔ ValidForms c g r h n.toNat p.toNat := by
  unfold validForms ValidForms
  by_cases hs : (n < 536870912 && p < 536870912 && n + p < 536870912 &&
      c.size.toUInt64 == n && g.size.toUInt64 == p * n && r.size.toUInt64 == n &&
      h.size.toUInt64 == p) = true
  · rw [ite_eq_left hs]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨⟨⟨hn, hp⟩, hnp⟩, ec⟩, eg⟩, er⟩, eh⟩ := hs
    rw [lt29_iff] at hn hp hnp
    rw [size_iff hc] at ec
    rw [size_iff hg, mul29 hp hn] at eg
    rw [size_iff hr] at er
    rw [size_iff hh] at eh
    rw [add29 hn hp] at hnp
    simp only [Bool.and_eq_true, allFinite_iff hc, allFinite_iff hg, allNonneg_iff hr,
      allNonneg_iff hh, ec, eg, er, eh]
    constructor
    · rintro ⟨⟨⟨fc, fg⟩, fr⟩, fh⟩
      exact ⟨hnp, trivial, trivial, trivial, trivial, fun k hk => ⟨fc k hk, (fr k hk).1, (fr k hk).2⟩, fg, fh⟩
    · rintro ⟨-, -, -, -, -, fcr, fg, fh⟩
      exact ⟨⟨⟨fun k hk => (fcr k hk).1, fg⟩, fun k hk => (fcr k hk).2⟩, fh⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hnp, ec, eg, er, eh, -⟩
    apply hs
    have hn : n.toNat < 2 ^ 29 := by omega
    have hp : p.toNat < 2 ^ 29 := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, lt29_iff, size_iff hc, size_iff hg,
      size_iff hr, size_iff hh, mul29 hp hn, add29 hn hp]
    exact ⟨⟨⟨⟨⟨⟨hn, hp⟩, hnp⟩, ec⟩, eg⟩, er⟩, eh⟩

theorem validFormAffine_iff {W b c g r h : Array Float} {m n p : UInt64} (hw : W.size < 2 ^ 64)
    (hb : b.size < 2 ^ 64) (hc : c.size < 2 ^ 64) (hg : g.size < 2 ^ 64) (hr : r.size < 2 ^ 64)
    (hh : h.size < 2 ^ 64) :
    validFormAffine W b c g r h m n p = true ↔ ValidFormAffine W b c g r h m.toNat n.toNat p.toNat := by
  unfold validFormAffine ValidFormAffine
  by_cases hs : (m < 536870912 && n < 536870912 && W.size.toUInt64 == m * n &&
      b.size.toUInt64 == m) = true
  · rw [ite_eq_left hs]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hm, hn⟩, eW⟩, eb⟩ := hs
    rw [lt29_iff] at hm hn
    rw [size_iff hw, mul29 hm hn] at eW
    rw [size_iff hb] at eb
    simp only [Bool.and_eq_true, allFinite_iff hw, allFinite_iff hb, validForms_iff hc hg hr hh,
      eW, eb]
    constructor
    · rintro ⟨⟨fW, fb⟩, hF⟩
      exact ⟨hm, trivial, trivial, fW, fb, hF⟩
    · rintro ⟨-, -, -, fW, fb, hF⟩
      exact ⟨⟨fW, fb⟩, hF⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hm, eW, eb, -, -, hnp, -⟩
    apply hs
    have hn : n.toNat < 2 ^ 29 := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, lt29_iff, size_iff hw, size_iff hb,
      mul29 hm hn]
    exact ⟨⟨⟨hm, hn⟩, eW⟩, eb⟩

/-! ### Scalar steps -/

theorem absF_value {x : Float} (hx : Finite x.toBits) :
    Finite (absF x).toBits ∧ value (absF x).toBits = |value x.toBits| := by
  unfold absF
  by_cases h : (0.0 : Float) ≤ x
  · rw [ite_eq_left h]
    exact ⟨hx, (abs_of_nonneg ((zero_le_iff hx).mp h)).symm⟩
  · rw [ite_eq_right h]
    have hn : value x.toBits < 0 := lt_of_not_ge fun h' => h ((zero_le_iff hx).mpr h')
    obtain ⟨f, v⟩ := neg_value hx
    exact ⟨f, by rw [v, abs_of_neg hn]⟩

theorem mid_mem {lo hi : Float} (hl : Finite lo.toBits) (hh : Finite hi.toBits)
    (hle : value lo.toBits ≤ value hi.toBits) :
    Finite (mid lo hi).toBits ∧ value lo.toBits ≤ value (mid lo hi).toBits ∧
      value (mid lo hi).toBits ≤ value hi.toBits := by
  unfold mid
  dsimp only
  by_cases hc : (finite (0.5 * lo + 0.5 * hi) && lo ≤ 0.5 * lo + 0.5 * hi &&
      0.5 * lo + 0.5 * hi ≤ hi) = true
  · rw [ite_eq_left hc]
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨hf, h1⟩, h2⟩ := hc
    have hf' := (finite_iff _).mp hf
    exact ⟨hf', (le_iff_value hl hf').mp (of_decide_eq_true h1),
      (le_iff_value hf' hh).mp (of_decide_eq_true h2)⟩
  · rw [ite_eq_right hc]
    exact ⟨hl, le_rfl, hle⟩

/-- An accepted difference rounded and moved one step outward lies within `|s| 2^-51 + 2^-1074`
of the exact difference `s`. -/
theorem outSub_near {up : Bool} {a b : Float} (h : (outSub up a b).status = 0) :
    |value (outSub up a b).value.toBits - (value a.toBits - value b.toBits)| ≤
      |value a.toBits - value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  have o := outSub_outward up a b
  obtain ⟨⟨fa, fb⟩, fm, -⟩ := o.1.mp h
  obtain ⟨ev, -⟩ := o.2 h
  have em := Library.Numerics.Polynomial.Rounding.sub_rel fa fb fm
  rw [unitRoundoff_eq] at em
  set p := value a.toBits - value b.toBits
  set q := value (Wasm.IEEE64.sub a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |p| := by
    have := abs_sub_abs_le_abs_sub q p
    linarith
  have dn : |value (F64Outward.neighbor up (Wasm.IEEE64.sub a.toBits b.toBits)) - q| ≤
      |q| / 2 ^ 52 + 1 / 2 ^ 1074 := by
    cases up
    · exact Library.Numerics.Polynomial.nextDown_dist fm
    · exact Library.Numerics.Polynomial.nextUp_dist fm
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.sub a.toBits b.toBits))) q p
  have hp0 := abs_nonneg p
  linarith

/-- A difference of finite floats at most `2^899` in magnitude, rounded and moved one step
outward, is accepted and finite. -/
theorem outSub_close (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits - value b.toBits| ≤ 2 ^ 899) :
    (outSub up a b).status = 0 ∧ Finite (outSub up a b).value.toBits := by
  set s := value a.toBits - value b.toBits
  have hT : |s| < 2 ^ 1024 - 2 ^ 970 := by
    linarith [show (2 : ℝ) ^ 899 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopPack.sub_real_relative_top _ _ fa fb hT
  rw [unitRoundoff_eq] at em
  set q := value (Wasm.IEEE64.sub a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |s| := by
    have := abs_sub_abs_le_abs_sub q s
    linarith
  have hs0 := abs_nonneg s
  obtain ⟨fn, -⟩ := neighbor_close up fm (by linarith)
  have o := outSub_outward up a b
  have hs : (outSub up a b).status = 0 := o.1.mpr ⟨⟨fa, fb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  exact ⟨hs, by rw [ev]; exact fn⟩

theorem offset_eq {lo hi x : Float} (hl : Finite lo.toBits) (hh : Finite hi.toBits)
    (hle : value lo.toBits ≤ value hi.toBits) (hx : Finite x.toBits) :
    offset lo hi x = join true (outSub false lo x) (outSub true hi x) := by
  have hm : make lo hi = ⟨0, lo, hi⟩ := by
    unfold make
    rw [ite_eq_left (by simp only [(finite_iff lo).mpr hl, (finite_iff hi).mpr hh, Bool.and_self]),
      ite_eq_left ((le_iff_value hl hh).mpr hle)]
  unfold offset sub
  rw [hm, point_eq_of hx]
  rfl

/-- **The bound of an offset.**  An accepted `offset lo hi x` comes from finite `lo ≤ hi` and
`x`, and its bound is finite and at least `|y - x|` for every `y` of `[lo, hi]`. -/
theorem offset_sound {lo hi x : Float} (h : (offset lo hi x).status = 0) :
    Finite lo.toBits ∧ Finite hi.toBits ∧ value lo.toBits ≤ value hi.toBits ∧ Finite x.toBits ∧
      Finite (bound (offset lo hi x)).toBits ∧
      ∀ y, value lo.toBits ≤ y → y ≤ value hi.toBits →
        |y - value x.toBits| ≤ value (bound (offset lo hi x)).toBits := by
  obtain ⟨s1, s2, hsub⟩ := sub_sound h
  obtain ⟨fl, fh, hle, hmk⟩ := make_sound s1
  obtain ⟨fx, hpx⟩ := point_sound s2
  obtain ⟨-, fDl, fDh, -, -⟩ := hsub _ _ (hmk _ hle le_rfl) hpx
  obtain ⟨fn, vn⟩ := neg_value fDl
  obtain ⟨fb, vb⟩ := fmax_value fn fDh
  refine ⟨fl, fh, hle, fx, fb, fun y h1 h2 => ?_⟩
  obtain ⟨-, -, -, d1, d2⟩ := hsub _ _ (hmk y h1 h2) hpx
  unfold bound offset
  rw [vb, vn, abs_le]
  constructor
  · linarith [le_max_left (-value (sub (make lo hi) (point x)).lo.toBits)
      (value (sub (make lo hi) (point x)).hi.toBits)]
  · linarith [le_max_right (-value (sub (make lo hi) (point x)).lo.toBits)
      (value (sub (make lo hi) (point x)).hi.toBits)]

/-- The bound of an accepted offset of a point `x` of `[lo, hi]` exceeds the width `hi - lo` by at
most one outward rounding. -/
theorem offset_near {lo hi x : Float} (h : (offset lo hi x).status = 0)
    (h1 : value lo.toBits ≤ value x.toBits) (h2 : value x.toBits ≤ value hi.toBits) :
    value (bound (offset lo hi x)).toBits ≤
      (value hi.toBits - value lo.toBits) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by
  obtain ⟨fl, fh, hle, fx, -, -⟩ := offset_sound h
  rw [offset_eq fl fh hle fx] at h ⊢
  obtain ⟨-, sl, sh, ev⟩ := join_accepted h
  have fDl : Finite (outSub false lo x).value.toBits := by
    obtain ⟨e, -⟩ := (outSub_outward false lo x).2 sl
    rw [e]; exact ((outSub_outward false lo x).1.mp sl).2.2
  have fDh : Finite (outSub true hi x).value.toBits := by
    obtain ⟨e, -⟩ := (outSub_outward true hi x).2 sh
    rw [e]; exact ((outSub_outward true hi x).1.mp sh).2.2
  have nl := outSub_near sl
  have nh := outSub_near sh
  obtain ⟨fn, vn⟩ := neg_value fDl
  obtain ⟨-, vb⟩ := fmax_value fn fDh
  rw [ev]
  show value (fmax (-(outSub false lo x).value) (outSub true hi x).value).toBits ≤ _
  rw [vb, vn]
  rw [abs_of_nonpos (by linarith : value lo.toBits - value x.toBits ≤ 0)] at nl
  rw [abs_of_nonneg (by linarith : 0 ≤ value hi.toBits - value x.toBits)] at nh
  rw [abs_le] at nl nh
  apply max_le <;> nlinarith

/-- `offset lo hi x` is accepted for finite `lo ≤ x ≤ hi` with `hi - lo ≤ 2^899`. -/
theorem offset_accepts {lo hi x : Float} (hl : Finite lo.toBits) (hh : Finite hi.toBits)
    (hx : Finite x.toBits) (h1 : value lo.toBits ≤ value x.toBits)
    (h2 : value x.toBits ≤ value hi.toBits)
    (hw : value hi.toBits - value lo.toBits ≤ 2 ^ 899) : (offset lo hi x).status = 0 := by
  rw [offset_eq hl hh (h1.trans h2) hx]
  have sl := (outSub_close false hl hx (by rw [abs_le]; constructor <;> linarith)).1
  have sh := (outSub_close true hh hx (by rw [abs_le]; constructor <;> linarith)).1
  unfold join
  rw [ite_eq_left (by simp [sl, sh])]

/-! ### The indices of the residual and radius maps -/

theorem ofNat_lt_iff {q : ℕ} {n : UInt64} (hq : q < 2 ^ 64) :
    UInt64.ofNat q < n ↔ q < n.toNat := by
  rw [UInt64.lt_iff_toNat_lt, ofNat_toNat hq]

theorem ofNat_beq_iff {q : ℕ} {n : UInt64} (hq : q < 2 ^ 64) :
    (UInt64.ofNat q == n) = true ↔ q = n.toNat := by
  rw [beq_iff_eq]
  constructor
  · intro e; rw [← e, ofNat_toNat hq]
  · intro e; apply UInt64.toNat_inj.mp; rw [ofNat_toNat hq, e]

theorem resValues_get {r h : Array Float} {n p : UInt64} (hn : n.toNat < 2 ^ 29)
    (hp : p.toNat < 2 ^ 29) {q : ℕ} (hq : q < n.toNat + 1 + p.toNat) :
    (resValues r h n p)[q]! = if q < n.toNat then r[q]! else if q = n.toNat then 1.0
      else h[q - n.toNat - 1]! := by
  have hN : (n + 1 + p).toNat = n.toNat + 1 + p.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  unfold resValues
  rw [LeanExe.Dialect.build_get (by rw [hN]; exact hq)]
  have hq64 : q < 2 ^ 64 := by omega
  by_cases h1 : q < n.toNat
  · rw [ite_eq_left ((ofNat_lt_iff hq64).mpr h1), ite_eq_left h1, ofNat_toNat hq64]
  · rw [ite_eq_right (fun h' => h1 ((ofNat_lt_iff hq64).mp h')), ite_eq_right h1]
    by_cases h2 : q = n.toNat
    · rw [ite_eq_left ((ofNat_beq_iff hq64).mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (fun h' => h2 ((ofNat_beq_iff hq64).mp h')), ite_eq_right h2]
      congr 2
      have hle : n ≤ UInt64.ofNat q := by
        rw [UInt64.le_iff_toNat_le, ofNat_toNat hq64]; omega
      have hle1 : 1 ≤ UInt64.ofNat q - n := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hle, ofNat_toNat hq64]; simp; omega
      rw [UInt64.toNat_sub_of_le _ _ hle1, UInt64.toNat_sub_of_le _ _ hle, ofNat_toNat hq64]
      simp

theorem divmod_ofNat {j q N : ℕ} {N' : UInt64} (hN : N'.toNat = N) (hq : q < N)
    (h64 : j * N + q < 2 ^ 64) :
    (UInt64.ofNat (j * N + q) % N').toNat = q ∧ (UInt64.ofNat (j * N + q) / N').toNat = j := by
  have hN0 : 0 < N := by omega
  rw [UInt64.toNat_mod, UInt64.toNat_div, ofNat_toNat h64, hN]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN0, Nat.div_eq_of_lt hq, Nat.zero_add]

theorem resWeights_get {W : Array Float} {DC DG : Array Interval} {m n p : UInt64}
    (hm : m.toNat < 2 ^ 29) (hn : n.toNat < 2 ^ 29) (hp : p.toNat < 2 ^ 29) {j q : ℕ}
    (hj : j < m.toNat) (hq : q < n.toNat + 1 + p.toNat) :
    (resWeights W DC DG m n p)[j * (n.toNat + 1 + p.toNat) + q]! =
      if q < n.toNat then absF W[j * n.toNat + q]! else if q = n.toNat then bound DC[j]!
      else bound DG[(q - n.toNat - 1) * m.toNat + j]! := by
  have hN : (n + 1 + p).toNat = n.toNat + 1 + p.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  have hjN : j * (n.toNat + 1 + p.toNat) + q < m.toNat * (n.toNat + 1 + p.toNat) := by
    nlinarith
  have hmN : (m * (n + 1 + p)).toNat = m.toNat * (n.toNat + 1 + p.toNat) := by
    rw [UInt64.toNat_mul, hN]; exact Nat.mod_eq_of_lt (by nlinarith)
  have h64 : j * (n.toNat + 1 + p.toNat) + q < 2 ^ 64 := by nlinarith
  unfold resWeights
  dsimp only
  rw [LeanExe.Dialect.build_get (by rw [hmN]; exact hjN)]
  obtain ⟨hmod, hdiv⟩ := divmod_ofNat hN hq h64
  set e := UInt64.ofNat (j * (n.toNat + 1 + p.toNat) + q)
  have hlt : e % (n + 1 + p) < n ↔ q < n.toNat := by rw [UInt64.lt_iff_toNat_lt, hmod]
  have heq : (e % (n + 1 + p) == n) = true ↔ q = n.toNat := by
    rw [beq_iff_eq]
    constructor
    · intro h'; rw [← hmod, h']
    · intro h'; apply UInt64.toNat_inj.mp; rw [hmod, h']
  by_cases h1 : q < n.toNat
  · rw [ite_eq_left (hlt.mpr h1), ite_eq_left h1]
    congr 1
    have a1 : j * n.toNat < 2 ^ 64 := by nlinarith
    have a2 : j * n.toNat + q < 2 ^ 64 := by nlinarith
    rw [UInt64.toNat_add, UInt64.toNat_mul, hdiv, hmod, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2]
  · rw [ite_eq_right (fun h' => h1 (hlt.mp h')), ite_eq_right h1]
    by_cases h2 : q = n.toNat
    · rw [ite_eq_left (heq.mpr h2), ite_eq_left h2, hdiv]
    · rw [ite_eq_right (fun h' => h2 (heq.mp h')), ite_eq_right h2]
      congr 2
      have hle : n ≤ e % (n + 1 + p) := by rw [UInt64.le_iff_toNat_le, hmod]; omega
      have hle1 : 1 ≤ e % (n + 1 + p) - n := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hle, hmod]; simp; omega
      have hs : (e % (n + 1 + p) - n - 1).toNat = q - n.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ hle1, UInt64.toNat_sub_of_le _ _ hle, hmod]; simp
      have hb : (q - n.toNat - 1) * m.toNat + j < 2 ^ 64 := by
        have : q - n.toNat - 1 < 2 ^ 29 := by omega
        nlinarith
      have a1 : (q - n.toNat - 1) * m.toNat < 2 ^ 64 := by omega
      rw [UInt64.toNat_add, UInt64.toNat_mul, hs, hdiv, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt hb]

theorem rangeValues_get {h : Array Float} {p : UInt64} (hp : p.toNat < 2 ^ 29) {q : ℕ}
    (hq : q < p.toNat + 1) :
    (rangeValues h p)[q]! = if q < p.toNat then h[q]! else 1.0 := by
  have hN : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  unfold rangeValues
  rw [LeanExe.Dialect.build_get (by rw [hN]; exact hq)]
  have hq64 : q < 2 ^ 64 := by omega
  by_cases h1 : q < p.toNat
  · rw [ite_eq_left ((ofNat_lt_iff hq64).mpr h1), ite_eq_left h1, ofNat_toNat hq64]
  · rw [ite_eq_right (fun h' => h1 ((ofNat_lt_iff hq64).mp h')), ite_eq_right h1]

theorem rangeWeights_get {g r : Array Float} {m p : UInt64} (hm : m.toNat < 2 ^ 29)
    (hp : p.toNat < 2 ^ 29) {j q : ℕ} (hj : j < m.toNat) (hq : q < p.toNat + 1) :
    (rangeWeights g r m p)[j * (p.toNat + 1) + q]! =
      if q < p.toNat then absF g[q * m.toNat + j]! else r[j]! := by
  have hN : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hjN : j * (p.toNat + 1) + q < m.toNat * (p.toNat + 1) := by nlinarith
  have hmN : (m * (p + 1)).toNat = m.toNat * (p.toNat + 1) := by
    rw [UInt64.toNat_mul, hN]; exact Nat.mod_eq_of_lt (by nlinarith)
  have h64 : j * (p.toNat + 1) + q < 2 ^ 64 := by nlinarith
  unfold rangeWeights
  rw [LeanExe.Dialect.build_get (by rw [hmN]; exact hjN)]
  obtain ⟨hmod, hdiv⟩ := divmod_ofNat hN hq h64
  set e := UInt64.ofNat (j * (p.toNat + 1) + q)
  have hlt : e % (p + 1) < p ↔ q < p.toNat := by rw [UInt64.lt_iff_toNat_lt, hmod]
  by_cases h1 : q < p.toNat
  · rw [ite_eq_left (hlt.mpr h1), ite_eq_left h1]
    congr 2
    have a1 : q * m.toNat < 2 ^ 64 := by nlinarith
    have a2 : q * m.toNat + j < 2 ^ 64 := by nlinarith
    rw [UInt64.toNat_add, UInt64.toNat_mul, hdiv, hmod, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2]
  · rw [ite_eq_right (fun h' => h1 (hlt.mp h')), ite_eq_right h1, hdiv]

end Library.Numerics.Interval.AffineForms
