module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Proof
public import Library.Numerics.LinearAlgebra.Interval.Accept

@[expose] public section

/-!
Distances and acceptance of the interval affine maps.  Each row is the loop of the interval dot
product on `row W n i`, so `dotLoop_near` and `dotLoop_close` of the interval family give the
distance of an accepted row from the exact ends and the acceptance of a row whose magnitude
`Sᵢ = Σⱼ |Wᵢⱼ| max(|lⱼ|, |uⱼ|)` is at most `2^898`.  The outward addition of the bias is one more
step of the same form, a term `bᵢ · 1` whose magnitude is `|bᵢ|`, so `step_dist` and `step_arith`
of the interval family extend the bounds to `(n + 1) ((Sᵢ + |bᵢ|) 2^-49 + 2^-1071)`.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Affine

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### Rows in the forms of the interval family -/

theorem mat_row {W : Array Float} {m n i : ℕ} (hix : i < m) (j : Fin n) :
    mat m n W ⟨i, hix⟩ j = val (row W n i) j := by
  simp only [mat, val, row, rowArr_get W (i * n) j.isLt]

theorem row_lowerEnd {W lo hi : Array Float} {m n i : ℕ} (hix : i < m) :
    lowerEnd (mat m n W ⟨i, hix⟩) (vec n lo) (vec n hi) = lowSum (row W n i) lo hi n := by
  unfold lowerEnd lowSum
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mat_row hix j, vec, val]

theorem row_upperEnd {W lo hi : Array Float} {m n i : ℕ} (hix : i < m) :
    upperEnd (mat m n W ⟨i, hix⟩) (vec n lo) (vec n hi) = highSum (row W n i) lo hi n := by
  unfold upperEnd highSum
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mat_row hix j, vec, val]

theorem row_magnitude {W lo hi : Array Float} {m n i : ℕ} (hix : i < m) :
    magnitude (mat m n W ⟨i, hix⟩) (vec n lo) (vec n hi) = magSum (row W n i) lo hi n := by
  unfold magnitude magSum
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mat_row hix j, vec, val]

/-! ### Distances of accepted rows -/

/-- An accepted row of the matrix-vector map has ends within `n (Sᵢ 2^-49 + 2^-1071)` of the exact
ends of row `i`. -/
theorem row_near {W lo hi : Array Float} {n i : ℕ} (hn : n ≤ 2 ^ 29)
    (hs : (dotLoop (row W n i) lo hi).status = 0) :
    |value (dotLoop (row W n i) lo hi).lo.toBits - lowSum (row W n i) lo hi n| ≤
        n * (magSum (row W n i) lo hi n / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value (dotLoop (row W n i) lo hi).hi.toBits - highSum (row W n i) lo hi n| ≤
        n * (magSum (row W n i) lo hi n / 2 ^ 49 + 1 / 2 ^ 1071) := by
  have := dotLoop_near (w := row W n i) (lo := lo) (hi := hi) (by rw [row_size]; exact hn) hs
  rwa [row_size] at this

/-- An accepted row of the affine map has ends within `(n + 1) ((Sᵢ + |bᵢ|) 2^-49 + 2^-1071)` of
the exact ends of row `i` plus `bᵢ`. -/
theorem affRow_near {W b lo hi : Array Float} {n i : ℕ} (hn : n < 2 ^ 29)
    (hs : (add (dotLoop (row W n i) lo hi) (point b[i]!)).status = 0) :
    |value (add (dotLoop (row W n i) lo hi) (point b[i]!)).lo.toBits -
        (lowSum (row W n i) lo hi n + value b[i]!.toBits)| ≤
        (n + 1) * ((magSum (row W n i) lo hi n + |value b[i]!.toBits|) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value (add (dotLoop (row W n i) lo hi) (point b[i]!)).hi.toBits -
        (highSum (row W n i) lo hi n + value b[i]!.toBits)| ≤
        (n + 1) * ((magSum (row W n i) lo hi n + |value b[i]!.toBits|) / 2 ^ 49 + 1 / 2 ^ 1071) := by
  obtain ⟨s1, s2, -⟩ := add_sound hs
  obtain ⟨fb, -⟩ := point_sound s2
  obtain ⟨el, eh⟩ := row_near hn.le s1
  have hS0 := magSum_nonneg (row W n i) lo hi n
  have hb : |value (point b[i]!).lo.toBits - value b[i]!.toBits| ≤
      |value b[i]!.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
    rw [point_eq_of fb, sub_self, abs_zero]; positivity
  have hb' : |value (point b[i]!).hi.toBits - value b[i]!.toBits| ≤
      |value b[i]!.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
    rw [point_eq_of fb, sub_self, abs_zero]; positivity
  unfold add at hs ⊢
  obtain ⟨-, h1, h2, he⟩ := join_accepted hs
  rw [he]
  exact ⟨step_dist hn hS0 (abs_lowSum_le _ _ _ n) le_rfl el hb (outAdd_near h1),
    step_dist hn hS0 (abs_highSum_le _ _ _ n) le_rfl eh hb' (outAdd_near h2)⟩

/-! ### Acceptance of rows -/

/-- A row of finite elements with `Sᵢ ≤ 2^898` is accepted. -/
theorem row_accepts {W lo hi : Array Float} {n i : ℕ} (hn : n ≤ 2 ^ 29)
    (hf : ∀ j < n, Finite (row W n i)[j]!.toBits ∧ Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits)
    (hm : magSum (row W n i) lo hi n ≤ 2 ^ 898) :
    Close (row W n i) lo hi n (dotLoop (row W n i) lo hi) := by
  have := dotLoop_close (w := row W n i) (lo := lo) (hi := hi) (by rw [row_size]; exact hn)
    (by rw [row_size]; exact hf) (by rw [row_size]; exact hm)
  rwa [row_size] at this

/-- A row of the affine map with finite elements and `Sᵢ + |bᵢ| ≤ 2^898` is accepted. -/
theorem affRow_accepts {W b lo hi : Array Float} {n i : ℕ} (hn : n < 2 ^ 29)
    (hf : ∀ j < n, Finite (row W n i)[j]!.toBits ∧ Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits)
    (fb : Finite b[i]!.toBits)
    (hm : magSum (row W n i) lo hi n + |value b[i]!.toBits| ≤ 2 ^ 898) :
    (add (dotLoop (row W n i) lo hi) (point b[i]!)).status = 0 := by
  have hb0 := abs_nonneg (value b[i]!.toBits)
  obtain ⟨ss, fl, fh, el, eh⟩ := row_accepts hn.le hf (by linarith)
  have hS0 := magSum_nonneg (row W n i) lo hi n
  have hp := point_eq_of fb
  have hy : |value (point b[i]!).lo.toBits - value b[i]!.toBits| ≤
      |value b[i]!.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
    rw [hp, sub_self, abs_zero]; positivity
  have hy' : |value (point b[i]!).hi.toBits - value b[i]!.toBits| ≤
      |value b[i]!.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
    rw [hp, sub_self, abs_zero]; positivity
  obtain ⟨bl, -⟩ := step_arith hn hS0 hm (abs_lowSum_le _ _ _ n) le_rfl el hy
  obtain ⟨bh, -⟩ := step_arith hn hS0 hm (abs_highSum_le _ _ _ n) le_rfl eh hy'
  have fpl : Finite (point b[i]!).lo.toBits := by rw [hp]; exact fb
  have fph : Finite (point b[i]!).hi.toBits := by rw [hp]; exact fb
  obtain ⟨s1, -, -⟩ := outAdd_close false fl fpl bl
  obtain ⟨s2, -, -⟩ := outAdd_close true fh fph bh
  rw [add_accepted ss (by rw [hp]) s1 s2]

/-! ### The maps -/

theorem row_ends {W lo hi : Array Float} {m n : ℕ} (i : Fin m) :
    lowerEnd (mat m n W i) (vec n lo) (vec n hi) = lowSum (row W n i) lo hi n ∧
      upperEnd (mat m n W i) (vec n lo) (vec n hi) = highSum (row W n i) lo hi n ∧
      magnitude (mat m n W i) (vec n lo) (vec n hi) = magSum (row W n i) lo hi n :=
  ⟨row_lowerEnd i.isLt, row_upperEnd i.isLt, row_magnitude i.isLt⟩

/-- **Distance of the matrix-vector map.**  For at most `2^29` columns, each end of an accepted
result lies within `n (Sᵢ 2^-49 + 2^-1071)` of the exact end `(W⁺ l + W⁻ u)ᵢ` or `(W⁺ u + W⁻ l)ᵢ`,
with `Sᵢ` the magnitude of row `i`. -/
theorem intervalMatVec_near {W lo hi : Array Float} {m n : UInt64} (hw : W.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (hn : n.toNat ≤ 2 ^ 29)
    (h : (intervalMatVec W lo hi m n).status = 0) (i : Fin m.toNat) :
    let r := intervalMatVec W lo hi m n
    let M := mat m.toNat n.toNat W
    |vec m.toNat r.lo i - affLower M 0 (vec n.toNat lo) (vec n.toNat hi) i| ≤
        n.toNat * (magnitude (M i) (vec n.toNat lo) (vec n.toNat hi) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |vec m.toNat r.hi i - affUpper M 0 (vec n.toNat lo) (vec n.toNat hi) i| ≤
        n.toNat * (magnitude (M i) (vec n.toNat lo) (vec n.toNat hi) / 2 ^ 49 + 1 / 2 ^ 1071) := by
  intro r M
  have hv : validMatVec W lo hi m n = true := by
    by_contra hv
    have h3 := (intervalMatVec_status W lo hi m n).2.1.mpr (by simpa using hv)
    rw [h] at h3
    exact absurd h3 (by decide)
  have hV := (validMatVec_iff hw hl hh).mp hv
  have hr : r = collect (matRows W lo hi m n) m := by
    show intervalMatVec W lo hi m n = _
    rw [intervalMatVec_eq, ite_eq_left hv]
  have h' : (collect (matRows W lo hi m n) m).status = 0 := by rw [← hr]; exact h
  have hrow : (dotLoop (row W n.toNat i) lo hi).status = 0 := by
    rw [← matRows_get hV i.isLt]
    exact (collect_spec _ m).1.mp h' i i.isLt
  obtain ⟨e1, e2⟩ := out_get h' i.isLt
  obtain ⟨dl, dh⟩ := row_near hn hrow
  obtain ⟨E1, E2, E3⟩ := row_ends (W := W) (lo := lo) (hi := hi) (n := n.toNat) i
  rw [affLower_apply, affUpper_apply, E1, E2, E3, Pi.zero_apply, add_zero, add_zero]
  simp only [vec, r, hr, e1, e2, matRows_get hV i.isLt]
  exact ⟨dl, dh⟩

/-- **Acceptance of the matrix-vector map.**  Valid input of at most `2^29` columns whose rows all
have magnitude at most `2^898` is accepted. -/
theorem intervalMatVec_accepts {W lo hi : Array Float} {m n : UInt64} (hn : n.toNat ≤ 2 ^ 29)
    (hV : ValidMatVec W lo hi m.toNat n.toNat)
    (hm : ∀ i : Fin m.toNat,
      magnitude (mat m.toNat n.toNat W i) (vec n.toNat lo) (vec n.toNat hi) ≤ 2 ^ 898) :
    (intervalMatVec W lo hi m n).status = 0 := by
  obtain ⟨hm32, hn32, hW, hl, hh, hfW, hbox⟩ := hV
  have hw : W.size < 2 ^ 64 := by rw [hW]; nlinarith
  have hv : validMatVec W lo hi m n = true :=
    (validMatVec_iff hw (by omega) (by omega)).mpr ⟨hm32, hn32, hW, hl, hh, hfW, hbox⟩
  rw [intervalMatVec_eq, ite_eq_left hv]
  refine (collect_spec _ m).1.mpr fun i hix => ?_
  rw [matRows_get ⟨hm32, hn32, hW, hl, hh, hfW, hbox⟩ hix]
  have hf : ∀ j < n.toNat, Finite (row W n.toNat i)[j]!.toBits ∧ Finite lo[j]!.toBits ∧
      Finite hi[j]!.toBits := fun j hj => by
    rw [row, rowArr_get W _ hj]
    exact ⟨hfW _ (by nlinarith), (hbox j hj).1, (hbox j hj).2.1⟩
  have := hm ⟨i, hix⟩
  rw [(row_ends (W := W) (lo := lo) (hi := hi) (n := n.toNat) ⟨i, hix⟩).2.2] at this
  exact (row_accepts hn hf this).1

/-- **Distance of the affine map.**  For fewer than `2^29` columns, each end of an accepted result
lies within `(n + 1) ((Sᵢ + |bᵢ|) 2^-49 + 2^-1071)` of the exact end `(W⁺ l + W⁻ u + b)ᵢ` or
`(W⁺ u + W⁻ l + b)ᵢ`. -/
theorem intervalAffine_near {W b lo hi : Array Float} {m n : UInt64} (hw : W.size < 2 ^ 64)
    (hb : b.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hn : n.toNat < 2 ^ 29) (h : (intervalAffine W b lo hi m n).status = 0) (i : Fin m.toNat) :
    let r := intervalAffine W b lo hi m n
    let M := mat m.toNat n.toNat W
    let c := vec m.toNat b
    |vec m.toNat r.lo i - affLower M c (vec n.toNat lo) (vec n.toNat hi) i| ≤
        (n.toNat + 1) * ((magnitude (M i) (vec n.toNat lo) (vec n.toNat hi) + |c i|) / 2 ^ 49 +
          1 / 2 ^ 1071) ∧
      |vec m.toNat r.hi i - affUpper M c (vec n.toNat lo) (vec n.toNat hi) i| ≤
        (n.toNat + 1) * ((magnitude (M i) (vec n.toNat lo) (vec n.toNat hi) + |c i|) / 2 ^ 49 +
          1 / 2 ^ 1071) := by
  intro r M c
  have hv : validAffine W b lo hi m n = true := by
    by_contra hv
    have h3 := (intervalAffine_status W b lo hi m n).2.1.mpr (by simpa using hv)
    rw [h] at h3
    exact absurd h3 (by decide)
  have hV := (validAffine_iff hw hb hl hh).mp hv
  have hr : r = collect (affRows W b lo hi m n) m := by
    show intervalAffine W b lo hi m n = _
    rw [intervalAffine_eq, ite_eq_left hv]
  have h' : (collect (affRows W b lo hi m n) m).status = 0 := by rw [← hr]; exact h
  have hrow : (add (dotLoop (row W n.toNat i) lo hi) (point b[i.val]!)).status = 0 := by
    rw [← affRows_get hV i.isLt]
    exact (collect_spec _ m).1.mp h' i i.isLt
  obtain ⟨e1, e2⟩ := out_get h' i.isLt
  obtain ⟨dl, dh⟩ := affRow_near hn hrow
  obtain ⟨E1, E2, E3⟩ := row_ends (W := W) (lo := lo) (hi := hi) (n := n.toNat) i
  rw [affLower_apply, affUpper_apply, E1, E2, E3]
  simp only [vec, c, r, hr, e1, e2, affRows_get hV i.isLt]
  exact ⟨dl, dh⟩

/-- **Acceptance of the affine map.**  Valid input of fewer than `2^29` columns whose rows all
have `Sᵢ + |bᵢ| ≤ 2^898` is accepted. -/
theorem intervalAffine_accepts {W b lo hi : Array Float} {m n : UInt64} (hn : n.toNat < 2 ^ 29)
    (hV : ValidAffine W b lo hi m.toNat n.toNat)
    (hm : ∀ i : Fin m.toNat, magnitude (mat m.toNat n.toNat W i) (vec n.toNat lo) (vec n.toNat hi) +
      |vec m.toNat b i| ≤ 2 ^ 898) :
    (intervalAffine W b lo hi m n).status = 0 := by
  obtain ⟨⟨hm32, hn32, hW, hl, hh, hfW, hbox⟩, hbs, hfb⟩ := hV
  have hw : W.size < 2 ^ 64 := by rw [hW]; nlinarith
  have hv : validAffine W b lo hi m n = true :=
    (validAffine_iff hw (by omega) (by omega) (by omega)).mpr
      ⟨⟨hm32, hn32, hW, hl, hh, hfW, hbox⟩, hbs, hfb⟩
  rw [intervalAffine_eq, ite_eq_left hv]
  refine (collect_spec _ m).1.mpr fun i hix => ?_
  rw [affRows_get ⟨⟨hm32, hn32, hW, hl, hh, hfW, hbox⟩, hbs, hfb⟩ hix]
  have hf : ∀ j < n.toNat, Finite (row W n.toNat i)[j]!.toBits ∧ Finite lo[j]!.toBits ∧
      Finite hi[j]!.toBits := fun j hj => by
    rw [row, rowArr_get W _ hj]
    exact ⟨hfW _ (by nlinarith), (hbox j hj).1, (hbox j hj).2.1⟩
  have := hm ⟨i, hix⟩
  rw [(row_ends (W := W) (lo := lo) (hi := hi) (n := n.toNat) ⟨i, hix⟩).2.2] at this
  exact affRow_accepts hn hf (hfb i hix) this

end Library.Numerics.LinearAlgebra.Interval.Affine
