module

public import Library.Numerics.LinearAlgebra.Inflated.Affine.Proof

@[expose] public section

/-!
Distances, acceptance, and rejection of the interval affine map by error inflation.  Each row is
`dotCore` on `row W n i`, so `dotCore_near`, `dotCore_accepts`, and `dotCore_mag` of the
error-inflated dot product give the distance of an accepted row, its acceptance for
`Sᵢ ≤ 2^1021 (1 - 2^-20)`, and `Sᵢ ≤ 2^1021` for an accepted row.  The outward addition of the
bias is one more rounding: `bias_arith` extends the distance to
`2 γ_n Sᵢ (1 + 2^-17) + (Sᵢ + |bᵢ|) 2^-49 + (n + 2) 2^-1071`, and `bias_close_arith` bounds the
sum by `2^1023 + 2^1022` when `Sᵢ ≤ 2^1021` and `Sᵢ + |bᵢ| ≤ 2^1023`, where the error-inflated
dot product's `outAdd_close_max`, which accepts sums up to `2^1024 - 2^972`, applies.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.Affine

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### The arithmetic of the bias -/

/-- **The distance after the bias**, over plain reals.  An end `x` within the distance of
`dotEnclosure_near` of the exact end `L`, `|L| ≤ S`, plus a bias `c`, rounded and moved outward to
`v`, lies within `2 γ S (1 + 2^-17) + (S + |c|) 2^-49 + (n + 2) 2^-1071` of `L + c`. -/
theorem bias_arith {nn γ S L x c v : ℝ} (hn : nn ≤ 2 ^ 29) (hγ0 : 0 ≤ γ)
    (hS0 : 0 ≤ S) (hL : |L| ≤ S)
    (hx : |x - L| ≤ 2 * γ * S * (1 + 1 / 2 ^ 18) + S / 2 ^ 50 + (nn + 1) / 2 ^ 1071)
    (hv : |v - (x + c)| ≤ |x + c| / 2 ^ 51 + 1 / 2 ^ 1074) :
    |v - (L + c)| ≤ 2 * γ * S * (1 + 1 / 2 ^ 17) + (S + |c|) / 2 ^ 49 + (nn + 2) / 2 ^ 1071 := by
  have hxc : |x + c| ≤ |x - L| + |L| + |c| := by
    rw [show x + c = (x - L) + L + c by ring]
    exact (abs_add_le _ _).trans (by linarith [abs_add_le (x - L) L])
  have t : |v - (L + c)| ≤ |v - (x + c)| + |x - L| := by
    have := abs_sub_le v (x + c) (L + c)
    rw [show x + c - (L + c) = x - L by ring] at this
    exact this
  have hγS : 0 ≤ γ * S := mul_nonneg hγ0 hS0
  have hc0 := abs_nonneg c
  have hxc' : |x + c| / 2 ^ 51 ≤ (|x - L| + |L| + |c|) / 2 ^ 51 :=
    div_le_div_of_nonneg_right hxc (by positivity)
  linarith

/-- The sum of an end and a bias stays at most `2^1023 + 2^1022` when `S ≤ 2^1021` and
`S + |c| ≤ 2^1023`, for `n ≤ 2^29`. -/
theorem bias_close_arith {nn γ S L x c : ℝ} (hn : nn ≤ 2 ^ 29) (hγ1 : γ ≤ 1 / 2 ^ 23)
    (hS0 : 0 ≤ S) (hS : S ≤ 2 ^ 1021) (hL : |L| ≤ S) (hSc : S + |c| ≤ 2 ^ 1023)
    (hx : |x - L| ≤ 2 * γ * S * (1 + 1 / 2 ^ 18) + S / 2 ^ 50 + (nn + 1) / 2 ^ 1071) :
    |x + c| ≤ 2 ^ 1023 + 2 ^ 1022 := by
  have hxc : |x + c| ≤ |x - L| + |L| + |c| := by
    rw [show x + c = (x - L) + L + c by ring]
    exact (abs_add_le _ _).trans (by linarith [abs_add_le (x - L) L])
  have hγS : γ * S ≤ 1 / 2 ^ 23 * S := mul_le_mul_of_nonneg_right hγ1 hS0
  have hc0 := abs_nonneg c
  linarith

/-! ### Rows -/

/-- An accepted row plus the bias has ends within `2 γ_n Sᵢ (1 + 2^-17) + (Sᵢ + |bᵢ|) 2^-49 +
(n + 2) 2^-1071` of the exact ends of row `i` plus `bᵢ`, for at most `2^29` columns. -/
theorem infRow_near {W b lo hi : Array Float} {m n i : ℕ} (hV : ValidMatVec W lo hi m n)
    (hix : i < m) (hn : n ≤ 2 ^ 29)
    (hs : (add (dotCore (row W n i) lo hi) (point b[i]!)).status = 0) :
    |value (add (dotCore (row W n i) lo hi) (point b[i]!)).lo.toBits -
        (lowSum (row W n i) lo hi n + value b[i]!.toBits)| ≤
        2 * (n / (2 ^ 53 - n)) * magSum (row W n i) lo hi n * (1 + 1 / 2 ^ 17) +
          (magSum (row W n i) lo hi n + |value b[i]!.toBits|) / 2 ^ 49 + (n + 2) / 2 ^ 1071 ∧
      |value (add (dotCore (row W n i) lo hi) (point b[i]!)).hi.toBits -
        (highSum (row W n i) lo hi n + value b[i]!.toBits)| ≤
        2 * (n / (2 ^ 53 - n)) * magSum (row W n i) lo hi n * (1 + 1 / 2 ^ 17) +
          (magSum (row W n i) lo hi n + |value b[i]!.toBits|) / 2 ^ 49 + (n + 2) / 2 ^ 1071 := by
  obtain ⟨s1, s2, -⟩ := add_sound hs
  obtain ⟨fb, -⟩ := point_sound s2
  have hVr := valid_row hV hix
  obtain ⟨d1, d2⟩ := dotCore_near (by rw [row_size]; exact hn) hVr s1
  rw [row_size] at d1 d2
  have hp := point_eq_of fb
  have hbl : value (point b[i]!).lo.toBits = value b[i]!.toBits := by rw [hp]
  have hbh : value (point b[i]!).hi.toBits = value b[i]!.toBits := by rw [hp]
  have hnr : (n : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn
  have hγ0 := gamma_nonneg hnr (Nat.cast_nonneg n)
  have hS0 := magSum_nonneg (row W n i) lo hi n
  unfold add at hs ⊢
  obtain ⟨-, h1, h2, he⟩ := join_accepted hs
  rw [he]
  have n1 := outAdd_near h1
  have n2 := outAdd_near h2
  rw [hbl] at n1
  rw [hbh] at n2
  exact ⟨bias_arith hnr hγ0 hS0 (abs_lowSum_le _ _ _ n) d1 n1,
    bias_arith hnr hγ0 hS0 (abs_highSum_le _ _ _ n) d2 n2⟩

/-- A row with `Sᵢ ≤ 2^1021 (1 - 2^-20)` and `Sᵢ + |bᵢ| ≤ 2^1023`, and at most `2^29` columns, is
accepted: the sum of each end and the bias may lie in the top binade, where `outAdd_close_max`
accepts it. -/
theorem infRow_accepts {W b lo hi : Array Float} {m n i : ℕ} (hV : ValidMatVec W lo hi m n)
    (hix : i < m) (hn : n ≤ 2 ^ 29) (fb : Finite b[i]!.toBits)
    (hm1 : magSum (row W n i) lo hi n ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20))
    (hm2 : magSum (row W n i) lo hi n + |value b[i]!.toBits| ≤ 2 ^ 1023) :
    (add (dotCore (row W n i) lo hi) (point b[i]!)).status = 0 := by
  have hVr := valid_row hV hix
  have hw64 : (row W n i).size < 2 ^ 64 := by rw [row_size]; exact lt_of_le_of_lt hn (by norm_num)
  have s1 := dotCore_accepts (by rw [row_size]; exact hn) hVr (by rw [row_size]; exact hm1)
  obtain ⟨d1, d2⟩ := dotCore_near (by rw [row_size]; exact hn) hVr s1
  obtain ⟨f1, f2, -, -⟩ := dotCore_ends hVr hw64 s1
  rw [row_size] at d1 d2
  have hp := point_eq_of fb
  have hnr : (n : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn
  have hγ1 := gamma_le hnr
  have hS0 := magSum_nonneg (row W n i) lo hi n
  have hS : magSum (row W n i) lo hi n ≤ 2 ^ 1021 := by
    linarith [show (2 : ℝ) ^ 1021 * (1 - 1 / 2 ^ 20) ≤ 2 ^ 1021 by norm_num]
  have c1 := bias_close_arith hnr hγ1 hS0 hS (abs_lowSum_le _ _ _ n) hm2 d1
  have c2 := bias_close_arith hnr hγ1 hS0 hS (abs_highSum_le _ _ _ n) hm2 d2
  have fpl : Finite (point b[i]!).lo.toBits := by rw [hp]; exact fb
  have fph : Finite (point b[i]!).hi.toBits := by rw [hp]; exact fb
  have hbl : value (point b[i]!).lo.toBits = value b[i]!.toBits := by rw [hp]
  have hbh : value (point b[i]!).hi.toBits = value b[i]!.toBits := by rw [hp]
  have hT : (2 : ℝ) ^ 1023 + 2 ^ 1022 ≤ 2 ^ 1024 - 2 ^ 972 := by norm_num
  obtain ⟨o1, -, -⟩ := outAdd_close_max false f1 fpl (by rw [hbl]; linarith)
  obtain ⟨o2, -, -⟩ := outAdd_close_max true f2 fph (by rw [hbh]; linarith)
  rw [add_accepted s1 (by rw [hp]) o1 o2]

/-- An accepted row has `Sᵢ ≤ 2^1021`. -/
theorem infRow_mag {W b lo hi : Array Float} {m n i : ℕ} (hV : ValidMatVec W lo hi m n)
    (hix : i < m) (hs : (add (dotCore (row W n i) lo hi) (point b[i]!)).status = 0) :
    magSum (row W n i) lo hi n ≤ 2 ^ 1021 := by
  obtain ⟨s1, -, -⟩ := add_sound hs
  have hw64 : (row W n i).size < 2 ^ 64 := by
    rw [row_size]; exact lt_trans hV.2.1 (by norm_num)
  have := dotCore_mag hw64 (valid_row hV hix) s1
  rwa [row_size] at this

/-- **The computed widening of an accepted row dominates the analytical error bound and covers
the error.**  For an accepted row of `1 ≤ n` columns, the row's computed error bound `E`, its own
roundings included, is at least the bound `γ_n Sᵢ + n 2^-1074` of `dot_bound` at the row's
magnitude, and each of its two sums, rounded to nearest, lies within `E` of its exact end: the
error-inflated dot product's `budget_ge` and `errBound_covers` on `row W n i`. -/
theorem infRow_covers {W lo hi : Array Float} {m n i : ℕ}
    (hV : ValidMatVec W lo hi m n) (hix : i < m) (hn0 : 0 < n)
    (hs : (dotCore (row W n i) lo hi).status = 0) :
    (n : ℝ) / (2 ^ 53 - n) * magSum (row W n i) lo hi n + n / 2 ^ 1074 ≤
        value (errBound (row W n i) lo hi).value.toBits ∧
      ∀ up : Bool,
        |value (selDot up (row W n i) lo hi).toBits - selSum up (row W n i) lo hi n| ≤
          value (errBound (row W n i) lo hi).value.toBits := by
  have hw64 : (row W n i).size < 2 ^ 64 := by
    rw [row_size]; exact lt_trans hV.2.1 (by norm_num)
  have hVr := valid_row hV hix
  rcases dotCore_cases hw64 hs with ⟨h0, -⟩ | ⟨-, hn, hms, hml, hes, -, -, -⟩
  · rw [row_size] at h0
    omega
  obtain ⟨fm, hSm⟩ := magBound_ge hw64
    (fun j hj => ⟨(hVr.2.2 j hj).2.1, (hVr.2.2 j hj).2.2.1⟩) hms
  have hS0 := magSum_nonneg (row W n i) lo hi (row W n i).size
  obtain ⟨-, be⟩ := budget_ge (by rw [toNat_toUInt64 hw64]; exact hn) (hS0.trans hSm) hes
  rw [toNat_toUInt64 hw64] at be
  have hg0 : (0 : ℝ) ≤ (row W n i).size / (2 ^ 53 - (row W n i).size) := by
    have : ((row W n i).size : ℝ) < 2 ^ 52 := by exact_mod_cast hn
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hγ := mul_le_mul_of_nonneg_left hSm hg0
  refine ⟨?_, fun up => ?_⟩
  · have e : errBound (row W n i) lo hi =
        budget (row W n i).size.toUInt64 (magBound (row W n i) lo hi).value := rfl
    rw [e]
    rw [row_size] at hγ be ⊢
    linarith
  · have := (errBound_covers up hVr hn hms (hml fm) hes).2.2
    rwa [row_size] at this

/-! ### The map -/

theorem validAffine_of {W b lo hi : Array Float} {m n : UInt64}
    (h : (intervalAffineInflated W b lo hi m n).status ≠ 3) : validAffine W b lo hi m n = true := by
  by_contra hv
  exact h ((intervalAffineInflated_status W b lo hi m n).2.1.mpr (by simpa using hv))

/-- **Distance of the affine map by error inflation.**  For at most `2^29` columns, each end of an
accepted result lies within `2 γ_n Sᵢ (1 + 2^-17) + (Sᵢ + |bᵢ|) 2^-49 + (n + 2) 2^-1071` of the
exact end `(W⁺ l + W⁻ u + b)ᵢ` or `(W⁺ u + W⁻ l + b)ᵢ`. -/
theorem intervalAffineInflated_near {W b lo hi : Array Float} {m n : UInt64}
    (hw : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hn : n.toNat ≤ 2 ^ 29) (h : (intervalAffineInflated W b lo hi m n).status = 0)
    (i : Fin m.toNat) :
    let r := intervalAffineInflated W b lo hi m n
    let M := mat m.toNat n.toNat W
    let c := vec m.toNat b
    let l := vec n.toNat lo
    let u := vec n.toNat hi
    |vec m.toNat r.lo i - affLower M c l u i| ≤
        2 * (n.toNat / (2 ^ 53 - n.toNat)) * magnitude (M i) l u * (1 + 1 / 2 ^ 17) +
          (magnitude (M i) l u + |c i|) / 2 ^ 49 + (n.toNat + 2) / 2 ^ 1071 ∧
      |vec m.toNat r.hi i - affUpper M c l u i| ≤
        2 * (n.toNat / (2 ^ 53 - n.toNat)) * magnitude (M i) l u * (1 + 1 / 2 ^ 17) +
          (magnitude (M i) l u + |c i|) / 2 ^ 49 + (n.toNat + 2) / 2 ^ 1071 := by
  intro r M c l u
  have hv := validAffine_of (by rw [h]; decide)
  have hV := (validAffine_iff hw hb hl hh).mp hv
  have hr : r = collect (infRows W b lo hi m n) m := by
    show intervalAffineInflated W b lo hi m n = _
    rw [intervalAffineInflated_eq, ite_eq_left hv]
  have h' : (collect (infRows W b lo hi m n) m).status = 0 := by rw [← hr]; exact h
  have hrow : (add (dotCore (row W n.toNat i) lo hi) (point b[i.val]!)).status = 0 := by
    rw [← infRows_get hV i.isLt]
    exact (collect_spec _ m).1.mp h' i i.isLt
  obtain ⟨e1, e2⟩ := out_get h' i.isLt
  obtain ⟨dl, dh⟩ := infRow_near hV.1 i.isLt hn hrow
  obtain ⟨E1, E2, E3⟩ := row_ends (W := W) (lo := lo) (hi := hi) (n := n.toNat) i
  rw [affLower_apply, affUpper_apply, E1, E2, E3]
  simp only [vec, c, r, hr, e1, e2, infRows_get hV i.isLt]
  exact ⟨dl, dh⟩

/-- **Acceptance of the affine map by error inflation.**  Valid input of at
most `2^29` columns whose rows all have `Sᵢ ≤ 2^1021 (1 - 2^-20)` and `Sᵢ + |bᵢ| ≤ 2^1023` is
accepted. -/
theorem intervalAffineInflated_accepts {W b lo hi : Array Float} {m n : UInt64}
    (hn : n.toNat ≤ 2 ^ 29) (hV : ValidAffine W b lo hi m.toNat n.toNat)
    (hm : ∀ i : Fin m.toNat,
      magnitude (mat m.toNat n.toNat W i) (vec n.toNat lo) (vec n.toNat hi) ≤
          2 ^ 1021 * (1 - 1 / 2 ^ 20) ∧
        magnitude (mat m.toNat n.toNat W i) (vec n.toNat lo) (vec n.toNat hi) +
          |vec m.toNat b i| ≤ 2 ^ 1023) :
    (intervalAffineInflated W b lo hi m n).status = 0 := by
  obtain ⟨⟨hm32, hn32, hW, hl, hh, hfW, hbox⟩, hbs, hfb⟩ := hV
  have hw : W.size < 2 ^ 64 := by rw [hW]; nlinarith
  have hV' : ValidAffine W b lo hi m.toNat n.toNat := ⟨⟨hm32, hn32, hW, hl, hh, hfW, hbox⟩, hbs, hfb⟩
  have hv : validAffine W b lo hi m n = true :=
    (validAffine_iff hw (by omega) (by omega) (by omega)).mpr hV'
  rw [intervalAffineInflated_eq, ite_eq_left hv]
  refine (collect_spec _ m).1.mpr fun i hix => ?_
  rw [infRows_get hV' hix]
  obtain ⟨h1, h2⟩ := hm ⟨i, hix⟩
  rw [(row_ends (W := W) (lo := lo) (hi := hi) (n := n.toNat) ⟨i, hix⟩).2.2] at h1 h2
  exact infRow_accepts hV'.1 hix hn (hfb i hix) h1 h2

/-- **Rejection above the premise of `dot_bound`.**  Valid input with a row of `Sᵢ > 2^1021` has
status 1. -/
theorem intervalAffineInflated_rejects {W b lo hi : Array Float} {m n : UInt64}
    (hw : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hV : ValidAffine W b lo hi m.toNat n.toNat)
    (hm : ∃ i : Fin m.toNat,
      2 ^ 1021 < magnitude (mat m.toNat n.toNat W i) (vec n.toNat lo) (vec n.toNat hi)) :
    (intervalAffineInflated W b lo hi m n).status = 1 := by
  have hv := (validAffine_iff hw hb hl hh).mpr hV
  rw [intervalAffineInflated_eq, ite_eq_left hv]
  obtain ⟨hacc, h01, -, -⟩ := collect_spec (infRows W b lo hi m n) m
  rcases h01 with h0 | h1
  · obtain ⟨i, hgt⟩ := hm
    have hrow := hacc.mp h0 i i.isLt
    rw [infRows_get hV i.isLt] at hrow
    have := infRow_mag hV.1 i.isLt hrow
    rw [← (row_ends (W := W) (lo := lo) (hi := hi) (n := n.toNat) i).2.2] at this
    exact absurd this (not_le.mpr hgt)
  · exact h1

end Library.Numerics.LinearAlgebra.Inflated.Affine
