module

public import Library.Numerics.LinearAlgebra.Inflated.Affine.Program
public import Library.Numerics.LinearAlgebra.Inflated.Accept
public import Library.Numerics.LinearAlgebra.Interval.Affine.Accept

@[expose] public section

/-!
Soundness of the interval affine map by error inflation.  `rowEnclosure_eq` states that the
program's row, which reads `W` at an offset, equals `Library.Numerics.LinearAlgebra.Inflated.dotCore`
on the array `rowArr W off n` of the row's weights, by `LeanExe.Dialect.loop_congr` and exact index
arithmetic, so every theorem of the error-inflated dot product applies to row `i` as
`row W n i` of the interval affine family (`rowEnclosure_row`, `infRows_get`).  An accepted row
plus the bias contains coordinate `i` of `M z + c` for every `z` of the box (`infRow_contains`), and
`intervalAffineInflated_sound` states the inclusion for all coordinates at once.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.Affine

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### Rows as arrays -/

theorem index_toNat {off n : UInt64} (h : off.toNat + n.toNat < 2 ^ 64) {k : ℕ} (hk : k < n.toNat) :
    (off + UInt64.ofNat k).toNat = off.toNat + k ∧ (UInt64.ofNat k).toNat = k := by
  have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  refine ⟨?_, hk'⟩
  rw [UInt64.toNat_add, hk']
  exact Nat.mod_eq_of_lt (by omega)

theorem selDotAt_eq (up : Bool) (W lo hi : Array Float) (off n : UInt64)
    (h : off.toNat + n.toNat < 2 ^ 64) :
    selDotAt up W lo hi off n = selDot up (rowArr W off.toNat n.toNat) lo hi := by
  unfold selDotAt selDot
  rw [rowArr_size, show n.toNat.toUInt64 = n by simp]
  apply LeanExe.Dialect.loop_congr
  intro k hk s
  obtain ⟨e1, e2⟩ := index_toNat h hk
  simp only [e1, e2, rowArr_get _ _ hk]

theorem magBoundAt_eq (W lo hi : Array Float) (off n : UInt64) (h : off.toNat + n.toNat < 2 ^ 64) :
    magBoundAt W lo hi off n = magBound (rowArr W off.toNat n.toNat) lo hi := by
  unfold magBoundAt magBound
  rw [rowArr_size, show n.toNat.toUInt64 = n by simp]
  apply LeanExe.Dialect.loop_congr
  intro k hk s
  obtain ⟨e1, e2⟩ := index_toNat h hk
  simp only [e1, e2, rowArr_get _ _ hk]

/-- **A row of the program is the error-inflated dot product on the row**, after its input
check. -/
theorem rowEnclosure_eq (W lo hi : Array Float) (off n : UInt64)
    (h : off.toNat + n.toNat < 2 ^ 64) :
    rowEnclosure W lo hi off n = dotCore (rowArr W off.toNat n.toNat) lo hi := by
  unfold rowEnclosure dotCore
  rw [rowArr_size, show n.toNat.toUInt64 = n by simp, selDotAt_eq _ _ _ _ _ _ h,
    selDotAt_eq _ _ _ _ _ _ h, magBoundAt_eq _ _ _ _ _ h]

/-- Row `i < m` of the program with `n` columns is `dotCore` on `row W n i`. -/
theorem rowEnclosure_row {W lo hi : Array Float} {m n i : ℕ} (hm : m < 2 ^ 32) (hn : n < 2 ^ 32)
    (hix : i < m) :
    rowEnclosure W lo hi (UInt64.ofNat i * UInt64.ofNat n) (UInt64.ofNat n) =
      dotCore (row W n i) lo hi := by
  have hn' : (UInt64.ofNat n).toNat = n := ofNat_toNat (by omega)
  have ho := offset_toNat (lt_trans hix hm) hn
  rw [rowEnclosure_eq _ _ _ _ _ (by rw [ho, hn']; nlinarith), ho, hn']
  rfl

/-- The rows of `intervalAffineInflated`. -/
def infRows (W b lo hi : Array Float) (m n : UInt64) : Array Interval :=
  LeanExe.build m fun i => add (rowEnclosure W lo hi (i * n) n) (point b[i.toNat]!)

theorem intervalAffineInflated_eq (W b lo hi : Array Float) (m n : UInt64) :
    intervalAffineInflated W b lo hi m n =
      if validAffine W b lo hi m n then collect (infRows W b lo hi m n) m else ⟨3, #[], #[]⟩ :=
  rfl

theorem infRows_get {W b lo hi : Array Float} {m n : UInt64}
    (hv : ValidAffine W b lo hi m.toNat n.toNat) {i : ℕ} (hix : i < m.toNat) :
    (infRows W b lo hi m n)[i]! = add (dotCore (row W n.toNat i) lo hi) (point b[i]!) := by
  obtain ⟨⟨hm, hn, -⟩, -⟩ := hv
  rw [infRows, LeanExe.Dialect.build_get hix, ← rowEnclosure_row hm hn hix, UInt64.ofNat_toNat,
    ofNat_toNat (hix.trans m.toNat_lt)]

/-- Row `i` of valid input is valid input of the dot product. -/
theorem valid_row {W lo hi : Array Float} {m n i : ℕ} (hV : ValidMatVec W lo hi m n)
    (hix : i < m) : Valid (row W n i) lo hi := by
  obtain ⟨-, -, -, hl, hh, hfW, hbox⟩ := hV
  refine ⟨by rw [row_size, hl], by rw [row_size, hh], fun j hj => ?_⟩
  rw [row_size] at hj
  rw [row, rowArr_get W _ hj]
  exact ⟨hfW _ (by nlinarith), hbox j hj⟩

/-! ### Statuses -/

theorem intervalAffineInflated_status (W b lo hi : Array Float) (m n : UInt64) :
    ((intervalAffineInflated W b lo hi m n).status = 0 ∨
        (intervalAffineInflated W b lo hi m n).status = 1 ∨
        (intervalAffineInflated W b lo hi m n).status = 3) ∧
      ((intervalAffineInflated W b lo hi m n).status = 3 ↔ validAffine W b lo hi m n = false) ∧
      ((intervalAffineInflated W b lo hi m n).status ≠ 0 →
        (intervalAffineInflated W b lo hi m n).lo = #[] ∧
          (intervalAffineInflated W b lo hi m n).hi = #[]) := by
  rw [intervalAffineInflated_eq]
  cases hv : validAffine W b lo hi m n
  · simp
  · obtain ⟨-, h01, -, hne⟩ := collect_spec (infRows W b lo hi m n) m
    simp only [ite_true, Bool.true_eq_false, iff_false]
    refine ⟨?_, ?_, hne⟩ <;> rcases h01 with h | h <;> simp [h]

/-! ### Soundness -/

/-- An accepted row plus the bias contains `(M z + c)ᵢ` for every `z` of the box. -/
theorem infRow_contains {W b lo hi : Array Float} {m n i : ℕ} (hV : ValidMatVec W lo hi m n)
    (hix : i < m) (hs : (add (dotCore (row W n i) lo hi) (point b[i]!)).status = 0)
    {z : Fin n → ℝ} (hz : z ∈ Set.Icc (vec n lo) (vec n hi)) :
    Contains (add (dotCore (row W n i) lo hi) (point b[i]!))
      ((mat m n W *ᵥ z + vec m b) ⟨i, hix⟩) := by
  obtain ⟨s1, s2, hadd⟩ := add_sound hs
  obtain ⟨-, hp⟩ := point_sound s2
  have hw : (row W n i).size < 2 ^ 64 := by rw [row_size]; exact lt_trans hV.2.1 (by norm_num)
  obtain ⟨f1, f2, b1, b2⟩ := dotCore_ends (valid_row hV hix) hw s1
  rw [row_size, ← row_lowerEnd hix] at b1
  rw [row_size, ← row_upperEnd hix] at b2
  have hr : Contains (dotCore (row W n i) lo hi) ((mat m n W *ᵥ z) ⟨i, hix⟩) :=
    ⟨s1, f1, f2, b1.trans (lowerEnd_le hz), (le_upperEnd hz).trans b2⟩
  exact hadd _ _ hr hp

/-- **Soundness of the affine map by error inflation.**  An accepted result comes from valid
input, has output arrays of `m` finite ends, and contains every coordinate of `W z + b` for every
`z` of the box, all at once. -/
theorem intervalAffineInflated_sound {W b lo hi : Array Float} {m n : UInt64}
    (hw : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (h : (intervalAffineInflated W b lo hi m n).status = 0) :
    let r := intervalAffineInflated W b lo hi m n
    ValidAffine W b lo hi m.toNat n.toNat ∧ r.lo.size = m.toNat ∧ r.hi.size = m.toNat ∧
      (∀ i < m.toNat, Finite r.lo[i]!.toBits ∧ Finite r.hi[i]!.toBits) ∧
      ∀ z ∈ Set.Icc (vec n.toNat lo) (vec n.toNat hi),
        mat m.toNat n.toNat W *ᵥ z + vec m.toNat b ∈ Set.Icc (vec m.toNat r.lo) (vec m.toNat r.hi) := by
  intro r
  by_cases hv : validAffine W b lo hi m n = true
  · have hV := (validAffine_iff hw hb hl hh).mp hv
    have hr : r = collect (infRows W b lo hi m n) m := by
      show intervalAffineInflated W b lo hi m n = _
      rw [intervalAffineInflated_eq, ite_eq_left hv]
    have h' : (collect (infRows W b lo hi m n) m).status = 0 := by rw [← hr]; exact h
    rw [hr]
    obtain ⟨hacc, -, hshape, -⟩ := collect_spec (infRows W b lo hi m n) m
    have hrows := hacc.mp h'
    obtain ⟨s1, s2, -⟩ := hshape h'
    have hrow : ∀ i (hix : i < m.toNat),
        (add (dotCore (row W n.toNat i) lo hi) (point b[i]!)).status = 0 := by
      intro i hix
      rw [← infRows_get hV hix]
      exact hrows i hix
    refine ⟨hV, s1, s2, fun i hix => ?_, fun z hz => ⟨fun i => ?_, fun i => ?_⟩⟩
    · obtain ⟨e1, e2⟩ := out_get h' hix
      have hc := infRow_contains hV.1 hix (hrow i hix) (vec_le_box hV.1)
      rw [e1, e2, infRows_get hV hix]
      exact ⟨hc.2.1, hc.2.2.1⟩
    · obtain ⟨e1, -⟩ := out_get h' i.isLt
      have hc := infRow_contains hV.1 i.isLt (hrow i i.isLt) hz
      show value (collect (infRows W b lo hi m n) m).lo[i.val]!.toBits ≤ _
      rw [e1, infRows_get hV i.isLt]
      exact hc.2.2.2.1
    · obtain ⟨-, e2⟩ := out_get h' i.isLt
      have hc := infRow_contains hV.1 i.isLt (hrow i i.isLt) hz
      show _ ≤ value (collect (infRows W b lo hi m n) m).hi[i.val]!.toBits
      rw [e2, infRows_get hV i.isLt]
      exact hc.2.2.2.2
  · have h3 := (intervalAffineInflated_status W b lo hi m n).2.1.mpr (by simpa using hv)
    rw [h] at h3
    exact absurd h3 (by decide)

end Library.Numerics.LinearAlgebra.Inflated.Affine
