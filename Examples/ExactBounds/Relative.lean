module

public import Examples.ExactBounds.Proof

@[expose] public section

/-!
Exact ends of a cell of a uniform grid of `n` cells whose endpoint values are integers in units of
`1/(65536 n)`, through `lipschitzRange` on a normalized cell.

Scaling both coordinates by `n` gives the cell the width 1, which is the word `65536`, and leaves
the slope bound `M = raw m / 2^16` unchanged, and subtracting the left endpoint `a` moves it to 0.
The right endpoint becomes `b - a` in units of `2^-16`, which is the integer of the word
`delta a b` whenever `-2^31 ≤ b - a < 2^31`.  For such differences the condition
`|b - a| ≤ raw m` is the compatibility test of `lipschitzRange` on the normalized cell.  The word
holds `b - a` modulo `2^32`, so a larger difference can give status 0 with the ends of another
difference, and status 0 does not imply the condition.

The result's numerators are in units of `2^-33` of the scaled values, so in units of `1/(2^33 n)`
of the original values, and `recover` adds back `a`, which is `131072 a` in those units.
`exact_result` states the recovered ends: `65536 (a + b ∓ raw m)`, which over `2^33 n` are
`(A + B ∓ M h) / 2` for the endpoint values `A = a/(65536 n)` and `B = b/(65536 n)` and `h = 1/n`.
The offset `a` is an unbounded integer and only the difference `b - a` passes through a word, so the
ends hold for offsets beyond any machine word.  The hypothesis `0 ≤ raw m` follows from
`|b - a| ≤ raw m`.
-/

namespace Examples.ExactBounds.Relative

/-- The word of `b - a` modulo `2^32`, which holds the 32-bit two's complement integer `b - a` in
the low bits when `-2^31 ≤ b - a < 2^31`. -/
def delta (a b : ℤ) : UInt64 := UInt64.ofNat ((b-a) % 2^32).toNat

/-- `lipschitzRange` on the normalized cell: 0 at the left end, `b - a` at the right end, width 1,
and the slope word `m`. -/
def triple (a b : ℤ) (m : UInt64) := lipschitzRange 0 (delta a b) 65536 m

/-- An end of the normalized result with the left endpoint `a` added back, in units of `2^-17` of
`a`'s unit. -/
def recover (a : ℤ) (w : UInt64) : ℤ := 131072*a + w.toInt64.toInt

/-- The natural number of `delta a b` is `(b - a) % 2^32`. -/
theorem delta_toNat (a b : ℤ) : ((delta a b).toNat : ℤ) = (b - a) % 2 ^ 32 := by
  have h0 : 0 ≤ (b - a) % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have h1 : (b - a) % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h2 := Int.toNat_of_nonneg h0
  have h3 : ((b - a) % 2 ^ 32).toNat < 2 ^ 64 := by omega
  unfold delta
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h3, h2]

/-- `delta a b` has no high bits. -/
theorem fits_delta (a b : ℤ) : Fits (delta a b) := by
  have := delta_toNat a b
  have h1 : (b - a) % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  unfold Fits
  omega

/-- For `-2^31 ≤ b - a < 2^31`, the integer of `delta a b` is `b - a`. -/
theorem raw_delta {a b : ℤ} (h1 : -2 ^ 31 ≤ b - a) (h2 : b - a < 2 ^ 31) :
    raw (delta a b) = b - a := by
  have hd := delta_toNat a b
  have hf := fits_delta a b
  unfold Fits at hf
  unfold raw
  rw [Nat.mod_eq_of_lt hf]
  split_ifs <;> omega

/-- For a slope word `m` with no high bits and `|b - a| ≤ raw m`, the normalized call returns
status 0, and the recovered ends are `65536 (a + b ∓ raw m)`. -/
theorem exact_result {a b : ℤ} {m : UInt64} (hf : Fits m) (hm : 0 ≤ raw m)
    (hd : |b-a| ≤ raw m) :
    (triple a b m).1 = 0 ∧
    recover a (triple a b m).2.1 = 65536 * (a+b-raw m) ∧
    recover a (triple a b m).2.2 = 65536 * (a+b+raw m) := by
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  have hb := raw_bounds m
  have hr : raw (delta a b) = b - a := raw_delta (by omega) (by omega)
  have r0 : raw 0 = 0 := by decide
  have r1 : raw 65536 = 65536 := by decide
  have hw : RangeWellFormed 0 (delta a b) 65536 m :=
    ⟨by decide, fits_delta a b, by decide, hf, (val_nonneg _).mpr (by rw [r1]; norm_num),
      (val_nonneg m).mpr hm⟩
  have hc : Compatible 0 (delta a b) 65536 m := by
    rw [compatible_iff hw, abs_val_iff, hr, r0, r1, sub_zero]
    calc |b - a| * 2 ^ 16 ≤ raw m * 2 ^ 16 := mul_le_mul_of_nonneg_right hd (by norm_num)
      _ = raw m * 65536 := by norm_num
  have hs := rangeResult_spec 0 (delta a b) 65536 m
  have h0 : (rangeResult 0 (delta a b) 65536 m).1 = 0 := hs.2.2.1.mpr ⟨hw, hc⟩
  obtain ⟨hlo, hhi, -⟩ := hs.2.2.2.2 h0
  unfold triple recover
  rw [lipschitzRange_eq, hlo, hhi]
  refine ⟨h0, ?_, ?_⟩
  · simp only [lowerNum, hr, r0, r1]
    ring
  · simp only [upperNum, hr, r0, r1]
    ring

/-! ## Cases -/

/-- A negative increment at the limit: `b - a = -(2^31 - 1) = -raw m` for the slope word
`m = 2^31 - 1`, whose integer is the greatest, with `a = 3`.  The increment's word is `2^31 + 1`,
the call returns status 0 with `lo = -2^48 + 2^17` and `hi = 0`, and the recovered ends are
`65536 (a + b ∓ raw m)`.  One unit beyond the limit, the call returns status 2. -/
theorem negative_limit :
    delta 3 (3 - 2147483647) = 2147483649 ∧ raw 2147483649 = -2147483647 ∧
      raw 2147483647 = 2147483647 ∧
      triple 3 (3 - 2147483647) 2147483647 = (0, 18446462598732972032, 0) ∧
      (18446462598732972032 : UInt64).toInt64.toInt = -281474976579584 ∧
      recover 3 18446462598732972032 = 65536 * (3 + (3 - 2147483647) - raw 2147483647) ∧
      recover 3 0 = 65536 * (3 + (3 - 2147483647) + raw 2147483647) ∧
      recover 3 18446462598732972032 = -281474976186368 ∧
      (triple 3 (3 - 2147483648) 2147483647).1 = 2 := by
  have ht : triple 3 (3 - 2147483647) 2147483647 = (0, 18446462598732972032, 0) := by decide
  obtain ⟨-, h1, h2⟩ := exact_result (a := 3) (b := 3 - 2147483647) (m := 2147483647)
    (by decide) (by decide) (by norm_num [raw])
  rw [ht] at h1 h2
  exact ⟨by decide, by decide, by decide, ht, by decide, h1, h2, by decide, by decide⟩

/-- A positive increment at the limit: `b - a = 2^31 - 1 = raw m`, with `a = 5`.  The increment's
word is `2^31 - 1`, the call returns status 0 with `lo = 0` and `hi = 2^48 - 2^17`, and the
recovered ends are `65536 (a + b ∓ raw m)`.  One unit beyond the limit the call returns status 2,
for the difference `2^31 - 1` with the slope word `2^31 - 2`, for the difference 8 with the slope
word 7, and for the difference `2^31`, whose word holds `-2^31`. -/
theorem positive_limit :
    delta 5 (5 + 2147483647) = 2147483647 ∧
      triple 5 (5 + 2147483647) 2147483647 = (0, 0, 281474976579584) ∧
      (281474976579584 : UInt64).toInt64.toInt = 281474976579584 ∧
      recover 5 0 = 65536 * (5 + (5 + 2147483647) - raw 2147483647) ∧
      recover 5 281474976579584 = 65536 * (5 + (5 + 2147483647) + raw 2147483647) ∧
      recover 5 281474976579584 = 281474977234944 ∧
      (triple 5 (5 + 2147483647) 2147483646).1 = 2 ∧ (triple 5 (5 + 8) 7).1 = 2 ∧
      delta 5 (5 + 2147483648) = 2147483648 ∧ raw 2147483648 = -2147483648 ∧
      (triple 5 (5 + 2147483648) 2147483647).1 = 2 := by
  have ht : triple 5 (5 + 2147483647) 2147483647 = (0, 0, 281474976579584) := by decide
  obtain ⟨-, h1, h2⟩ := exact_result (a := 5) (b := 5 + 2147483647) (m := 2147483647)
    (by decide) (by decide) (by norm_num [raw])
  rw [ht] at h1 h2
  exact ⟨by decide, ht, by decide, h1, h2, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- A large offset: `a = 2^100`, far beyond a signed 64-bit word, `b = a + 5`, and the slope word
7.  The increment's word is 5, the call returns status 0 with `lo = -131072` and `hi = 786432`, and
the recovered ends are `65536 (a + b ∓ 7)`. -/
theorem large_offset :
    delta (2 ^ 100) (2 ^ 100 + 5) = 5 ∧
      triple (2 ^ 100) (2 ^ 100 + 5) 7 = (0, 18446744073709420544, 786432) ∧
      (18446744073709420544 : UInt64).toInt64.toInt = -131072 ∧
      recover (2 ^ 100) 18446744073709420544 = 65536 * (2 ^ 100 + (2 ^ 100 + 5) - raw 7) ∧
      recover (2 ^ 100) 786432 = 65536 * (2 ^ 100 + (2 ^ 100 + 5) + raw 7) ∧
      recover (2 ^ 100) 18446744073709420544 = 166153499473114484112975882534912000 := by
  have ht : triple (2 ^ 100) (2 ^ 100 + 5) 7 = (0, 18446744073709420544, 786432) := by decide
  obtain ⟨-, h1, h2⟩ := exact_result (a := 2 ^ 100) (b := 2 ^ 100 + 5) (m := 7)
    (by decide) (by decide) (by norm_num [raw])
  rw [ht] at h1 h2
  exact ⟨by decide, ht, by decide, h1, h2, by decide⟩

/-- Offsets of magnitude near `2^100` that are not multiples of `2^32`, so that `a` and `b = a + 5`
lie on either side of a multiple of `2^32`: `a = 2^100 - 2` and `a = -2^100 - 2`, with the slope
word 7.  Each increment's word is 5, each call returns status 0 with `lo = -131072` and
`hi = 786432`, and the recovered ends are `65536 (a + b ∓ 7)`. -/
theorem straddling_offsets :
    delta (2 ^ 100 - 2) (2 ^ 100 + 3) = 5 ∧ delta (-2 ^ 100 - 2) (-2 ^ 100 + 3) = 5 ∧
      triple (2 ^ 100 - 2) (2 ^ 100 + 3) 7 = (0, 18446744073709420544, 786432) ∧
      triple (-2 ^ 100 - 2) (-2 ^ 100 + 3) 7 = (0, 18446744073709420544, 786432) ∧
      recover (2 ^ 100 - 2) 18446744073709420544 =
        65536 * ((2 ^ 100 - 2) + (2 ^ 100 + 3) - raw 7) ∧
      recover (2 ^ 100 - 2) 786432 = 65536 * ((2 ^ 100 - 2) + (2 ^ 100 + 3) + raw 7) ∧
      recover (-2 ^ 100 - 2) 18446744073709420544 =
        65536 * ((-2 ^ 100 - 2) + (-2 ^ 100 + 3) - raw 7) ∧
      recover (-2 ^ 100 - 2) 786432 = 65536 * ((-2 ^ 100 - 2) + (-2 ^ 100 + 3) + raw 7) ∧
      recover (2 ^ 100 - 2) 18446744073709420544 = 166153499473114484112975882534649856 ∧
      recover (-2 ^ 100 - 2) 786432 = -166153499473114484112975882534518784 := by
  have hp : triple (2 ^ 100 - 2) (2 ^ 100 + 3) 7 = (0, 18446744073709420544, 786432) := by decide
  have hn : triple (-2 ^ 100 - 2) (-2 ^ 100 + 3) 7 = (0, 18446744073709420544, 786432) := by
    decide
  obtain ⟨-, p1, p2⟩ := exact_result (a := 2 ^ 100 - 2) (b := 2 ^ 100 + 3) (m := 7)
    (by decide) (by decide) (by norm_num [raw])
  obtain ⟨-, n1, n2⟩ := exact_result (a := -2 ^ 100 - 2) (b := -2 ^ 100 + 3) (m := 7)
    (by decide) (by decide) (by norm_num [raw])
  rw [hp] at p1 p2
  rw [hn] at n1 n2
  exact ⟨by decide, by decide, hp, hn, p1, p2, n1, n2, by decide, by decide⟩

/-- Two cells (`n = 2`), the slope word 1, 0 at both ends of the grid, and the middle reading in
`[-1, 1]` ticks: the lower envelope's middle value, half a tick below 0 by a computation outside
this module, is the integer -1 in units of `1/(65536 · 2)`.  Cell 0's lower pair `(0, -1)` gives
status 0 and the recovered lower end `-131072`, which over `2^33 · 2` is `-2^-17`, half a
tick. -/
theorem half_tick :
    delta 0 (-1) = 4294967295 ∧
      triple 0 (-1) 1 = (0, 18446744073709420544, 0) ∧
      recover 0 18446744073709420544 = 65536 * (0 + -1 - raw 1) ∧
      recover 0 0 = 65536 * (0 + -1 + raw 1) ∧
      recover 0 18446744073709420544 = -131072 := by
  have ht : triple 0 (-1) 1 = (0, 18446744073709420544, 0) := by decide
  obtain ⟨-, h1, h2⟩ := exact_result (a := 0) (b := -1) (m := 1) (by decide) (by decide)
    (by norm_num [raw])
  rw [ht] at h1 h2
  exact ⟨by decide, ht, h1, h2, by decide⟩

#print axioms delta_toNat
#print axioms fits_delta
#print axioms raw_delta
#print axioms exact_result
#print axioms negative_limit
#print axioms positive_limit
#print axioms large_offset
#print axioms straddling_offsets
#print axioms half_tick

end Examples.ExactBounds.Relative
