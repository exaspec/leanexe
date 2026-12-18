module

public import Examples.ExactBounds.Program
public import Examples.ExactBounds.Math
public import LeanExe.ProofKit.Signed64Value

@[expose] public section

/-!
The programs equal their specifications on every word.  `fits_eq` reads the test of the high
bits, and `low32_toInt` gives the integer of the sign extension by `toInt_shiftRight` of the
`Signed64Value` proof kit.  The inputs' integers lie in `[-2^31, 2^31)` (`raw_bounds`), so each
product, sum, and difference of the programs has the integer of the exact operation
(`bmod_exact`), and each `Int64` comparison is the comparison of the integers.  `reluBounds_eq`
and `lipschitzRange_eq` then follow from `reluClaim_iff` and `compatible_iff` of the mathematics.
-/

namespace Examples.ExactBounds

theorem fits_iff (w : UInt64) : fits w = true ↔ Fits w := by
  unfold fits Fits
  rw [decide_eq_true_iff, UInt64.lt_iff_toNat_lt]
  rfl

theorem low32_toInt (w : UInt64) : (low32 w).toInt = raw w := by
  have hl : (w <<< 32).toNat = w.toNat % 2 ^ 32 * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
    omega
  have h32 : ((32 : Int64).toUInt64.toNat) = 32 := by decide
  rw [low32, LeanExe.ProofKit.Signed64Value.toInt_shiftRight _ _ (by rw [h32]; decide),
    LeanExe.ProofKit.Signed64Value.toInt_toInt64, hl, h32, raw]
  have hv : w.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  split_ifs <;> push_cast <;> omega

theorem bmod_exact {n : ℤ} (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) : n.bmod (2 ^ 64) = n :=
  Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

theorem toInt_65536 : (65536 : Int64).toInt = 65536 := by decide

theorem toInt_zero : (0 : Int64).toInt = 0 := by decide

theorem toInt_max0 (x : Int64) : (max x 0).toInt = max x.toInt 0 := by
  show (if x ≤ 0 then 0 else x).toInt = _
  by_cases h : x ≤ 0
  · have h' := Int64.le_iff_toInt_le.mp h
    rw [toInt_zero] at h'
    simp only [h, ↓reduceIte, toInt_zero]
    omega
  · have h' : ¬x.toInt ≤ 0 := fun h'' => h (Int64.le_iff_toInt_le.mpr (by rw [toInt_zero]; omega))
    simp only [h, ↓reduceIte]
    omega

/-- The integers of the programs' `Int64` values, when every input is the sign extension of a
word. -/
theorem toInt_mul_low (x y : UInt64) : (low32 x * low32 y).toInt = raw x * raw y := by
  have := product_bounds x y
  rw [Int64.toInt_mul, low32_toInt, low32_toInt]
  exact bmod_exact (by omega) (by omega)

theorem toInt_scale (x : Int64) (h1 : -2 ^ 32 ≤ x.toInt) (h2 : x.toInt ≤ 2 ^ 32) :
    (x * 65536).toInt = x.toInt * 65536 := by
  rw [Int64.toInt_mul, toInt_65536]
  exact bmod_exact (by omega) (by omega)

theorem toInt_scale_low (x : UInt64) : (low32 x * 65536).toInt = raw x * 65536 := by
  have := raw_bounds x
  rw [toInt_scale _ (by rw [low32_toInt]; omega) (by rw [low32_toInt]; omega), low32_toInt]

theorem toInt_affine (x y z : UInt64) :
    (low32 x * low32 y + low32 z * 65536).toInt = raw x * raw y + raw z * 65536 := by
  have := product_bounds x y
  have := raw_bounds z
  rw [Int64.toInt_add, toInt_mul_low, toInt_scale_low]
  exact bmod_exact (by omega) (by omega)

theorem toInt_relu (x : UInt64) : (max (low32 x) 0 * 65536).toInt = max (raw x) 0 * 65536 := by
  have := raw_bounds x
  have hm := toInt_max0 (low32 x)
  rw [low32_toInt] at hm
  rw [toInt_scale _ (by rw [hm]; omega) (by rw [hm]; omega), hm]

/-- The program's tests of the claim are the integer tests of `ReluTests`. -/
theorem relu_tests_iff (l u a b c d : UInt64) :
    (low32 a * low32 l + low32 b * 65536 ≤ max (low32 l) 0 * 65536 ∧
      low32 a * low32 u + low32 b * 65536 ≤ max (low32 u) 0 * 65536 ∧
      (low32 u < 0 ∨ 0 < low32 l ∨ low32 b ≤ 0) ∧
      max (low32 l) 0 * 65536 ≤ low32 c * low32 l + low32 d * 65536 ∧
      max (low32 u) 0 * 65536 ≤ low32 c * low32 u + low32 d * 65536) ↔
    ReluTests (raw l) (raw u) (raw a) (raw b) (raw c) (raw d) := by
  simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, toInt_affine, toInt_relu, toInt_zero,
    low32_toInt, ReluTests]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by rw [max_comm]; omega, by rw [max_comm]; omega, fun _ _ => by omega,
      by rw [max_comm]; omega, by rw [max_comm]; omega⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [max_comm] at h1 h2 h4 h5
    refine ⟨by omega, by omega, ?_, by omega, by omega⟩
    by_cases hu : raw u < 0
    · exact Or.inl hu
    · by_cases hl : 0 < raw l
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr (h3 (by omega) (by omega)))

theorem reluBounds_eq (l u a b c d : UInt64) :
    reluBounds l u a b c d = reluStatus l u a b c d := by
  unfold reluBounds reluStatus ReluWellFormed
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, fits_iff, and_assoc, or_assoc]
  by_cases hf : Fits l ∧ Fits u ∧ Fits a ∧ Fits b ∧ Fits c ∧ Fits d
  · obtain ⟨hl, hu, ha, hb, hc, hd⟩ := hf
    simp only [hl, hu, ha, hb, hc, hd, and_self, ↓reduceIte, true_and]
    by_cases hlu : raw l ≤ raw u
    · have hv : val l ≤ val u := (val_le_val l u).mpr hlu
      have hp : low32 l ≤ low32 u := by
        rw [Int64.le_iff_toInt_le, low32_toInt, low32_toInt]
        exact hlu
      rw [ite_eq_left hp, ite_eq_left hv]
      by_cases ht : ReluTests (raw l) (raw u) (raw a) (raw b) (raw c) (raw d)
      · rw [ite_eq_left ((relu_tests_iff l u a b c d).mpr ht),
          ite_eq_left ((reluClaim_iff hv).mpr ht)]
      · rw [ite_eq_right (fun h => ht ((relu_tests_iff l u a b c d).mp h)),
          ite_eq_right (fun h => ht ((reluClaim_iff hv).mp h))]
    · have hp : ¬low32 l ≤ low32 u := by
        rw [Int64.le_iff_toInt_le, low32_toInt, low32_toInt]
        exact hlu
      have hv : ¬val l ≤ val u := fun h => hlu ((val_le_val l u).mp h)
      rw [ite_eq_right hp, ite_eq_right hv]
  · have hs : ¬(Fits l ∧ Fits u ∧ Fits a ∧ Fits b ∧ Fits c ∧ Fits d ∧ val l ≤ val u) :=
      fun h => hf ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    rw [ite_eq_right hf, ite_eq_right hs]

/-- The program's test of compatibility is `|B - A| 2^16 ≤ M H` on the integers. -/
theorem compatible_test_iff (a b h m : UInt64) :
    ((low32 b - low32 a) * 65536 ≤ low32 m * low32 h ∧
        -(low32 m * low32 h) ≤ (low32 b - low32 a) * 65536) ↔
      |raw b - raw a| * 2 ^ 16 ≤ raw m * raw h := by
  have := raw_bounds a
  have := raw_bounds b
  have := product_bounds m h
  have hd : (low32 b - low32 a).toInt = raw b - raw a := by
    rw [Int64.toInt_sub, low32_toInt, low32_toInt]
    exact bmod_exact (by omega) (by omega)
  have hs : ((low32 b - low32 a) * 65536).toInt = (raw b - raw a) * 65536 := by
    rw [toInt_scale _ (by rw [hd]; omega) (by rw [hd]; omega), hd]
  have hn : (-(low32 m * low32 h)).toInt = -(raw m * raw h) := by
    rw [Int64.toInt_neg, toInt_mul_low]
    exact bmod_exact (by omega) (by omega)
  rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, hs, hn, toInt_mul_low]
  rcases abs_cases (raw b - raw a) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> omega

theorem toInt_sum_scale (a b : UInt64) :
    ((low32 a + low32 b) * 65536).toInt = (raw a + raw b) * 65536 := by
  have := raw_bounds a
  have := raw_bounds b
  have hs : (low32 a + low32 b).toInt = raw a + raw b := by
    rw [Int64.toInt_add, low32_toInt, low32_toInt]
    exact bmod_exact (by omega) (by omega)
  rw [toInt_scale _ (by rw [hs]; omega) (by rw [hs]; omega), hs]

theorem lower_word (a b h m : UInt64) :
    (low32 a + low32 b) * 65536 - low32 m * low32 h = Int64.ofInt (lowerNum a b h m) := by
  have := raw_bounds a
  have := raw_bounds b
  have := product_bounds m h
  have hb := lowerNum_bounds a b h m
  have e : lowerNum a b h m = (raw a + raw b) * 65536 - raw m * raw h := by
    unfold lowerNum
    ring
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_ofInt_of_le hb.1 hb.2, Int64.toInt_sub, toInt_sum_scale, toInt_mul_low, e]
  exact bmod_exact (by omega) (by omega)

theorem upper_word (a b h m : UInt64) :
    (low32 a + low32 b) * 65536 + low32 m * low32 h = Int64.ofInt (upperNum a b h m) := by
  have := raw_bounds a
  have := raw_bounds b
  have := product_bounds m h
  have hb := upperNum_bounds a b h m
  have e : upperNum a b h m = (raw a + raw b) * 65536 + raw m * raw h := by
    unfold upperNum
    ring
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_ofInt_of_le hb.1 hb.2, Int64.toInt_add, toInt_sum_scale, toInt_mul_low, e]
  exact bmod_exact (by omega) (by omega)

theorem lipschitzRange_eq (a b h m : UInt64) :
    lipschitzRange a b h m = rangeResult a b h m := by
  unfold lipschitzRange rangeResult RangeWellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, fits_iff, and_assoc]
  by_cases hf : Fits a ∧ Fits b ∧ Fits h ∧ Fits m
  · obtain ⟨ha, hb, hh, hm⟩ := hf
    simp only [ha, hb, hh, hm, and_self, ↓reduceIte, true_and]
    have hp : 0 ≤ low32 h ∧ 0 ≤ low32 m ↔ 0 ≤ raw h ∧ 0 ≤ raw m := by
      rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, toInt_zero, low32_toInt, low32_toInt]
    have hs : 0 ≤ val h ∧ 0 ≤ val m ↔ 0 ≤ raw h ∧ 0 ≤ raw m := by
      rw [val_nonneg, val_nonneg]
    by_cases hn : 0 ≤ raw h ∧ 0 ≤ raw m
    · have hw : RangeWellFormed a b h m :=
        ⟨ha, hb, hh, hm, (val_nonneg h).mpr hn.1, (val_nonneg m).mpr hn.2⟩
      rw [ite_eq_left (hp.mpr hn), ite_eq_left (hs.mpr hn)]
      have hc := (compatible_iff hw).trans (abs_val_iff a b h m)
      by_cases ht : |raw b - raw a| * 2 ^ 16 ≤ raw m * raw h
      · rw [ite_eq_left ((compatible_test_iff a b h m).mpr ht), ite_eq_left (hc.mpr ht),
          lower_word, upper_word]
      · rw [ite_eq_right (fun h' => ht ((compatible_test_iff a b h m).mp h')),
          ite_eq_right (fun h' => ht (hc.mp h'))]
    · rw [ite_eq_right (fun h' => hn (hp.mp h')), ite_eq_right (fun h' => hn (hs.mp h'))]
  · have hs : ¬(Fits a ∧ Fits b ∧ Fits h ∧ Fits m ∧ 0 ≤ val h ∧ 0 ≤ val m) :=
      fun h' => hf ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
    rw [ite_eq_right hf, ite_eq_right hs]

#print axioms reluBounds_eq
#print axioms lipschitzRange_eq

end Examples.ExactBounds
