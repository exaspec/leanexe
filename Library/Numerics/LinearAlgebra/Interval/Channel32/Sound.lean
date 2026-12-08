module

public import Library.Numerics.LinearAlgebra.Interval.Channel32.Proof

@[expose] public section

/-!
The statement of `chanAffine32` for the Lean function.  Output `e` is a rejection word exactly
when the checks of row `e / s` and box `e % s` fail (`chanAffine32_status`), and for an accepted
output `i s + k` the word's halves are finite binary32 ends that bracket the exact ends of
coordinate `i` on box `k`, contain that coordinate of `W z + b` for every `z` of the box, and lie
within `dist n S |bᵢ|` of the exact ends (`chanAffine32_sound`).
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32

open CodeLib.IEEE32 (value Finite)
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open LeanExe.ProofKit
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### The packed word -/

theorem pack_ends (a c : Float32) :
    lowEnd (a.toBits.toUInt64 + c.toBits.toUInt64 * 4294967296) = a ∧
      highEnd (a.toBits.toUInt64 + c.toBits.toUInt64 * 4294967296) = c := by
  have ha : a.toBits.toUInt64.toNat < 2 ^ 32 := by
    rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _
  have hc : c.toBits.toUInt64.toNat < 2 ^ 32 := by
    rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _
  have hw : (a.toBits.toUInt64 + c.toBits.toUInt64 * 4294967296).toNat =
      a.toBits.toUInt64.toNat + c.toBits.toUInt64.toNat * 4294967296 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    have : (4294967296 : UInt64).toNat = 4294967296 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlow : (a.toBits.toUInt64 + c.toBits.toUInt64 * 4294967296) % 4294967296 =
      a.toBits.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, hw]
    show (a.toBits.toUInt64.toNat + c.toBits.toUInt64.toNat * 4294967296) % 4294967296 = _
    omega
  have hhigh : (a.toBits.toUInt64 + c.toBits.toUInt64 * 4294967296) / 4294967296 =
      c.toBits.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, hw]
    show (a.toBits.toUInt64.toNat + c.toBits.toUInt64.toNat * 4294967296) / 4294967296 = _
    omega
  refine ⟨?_, ?_⟩
  · rw [lowEnd, hlow, UInt32.toUInt32_toUInt64]
    exact F32Bits.ofBits_toBits a
  · rw [highEnd, hhigh, UInt32.toUInt32_toUInt64]
    exact F32Bits.ofBits_toBits c


/-- A packed word with a finite lower end is neither rejection word. -/
theorem pack_ne {a c : Float32} (ha : Finite a.toBits) :
    a.toBits.toUInt64 + c.toBits.toUInt64 * 4294967296 ≠ rejected ∧
      a.toBits.toUInt64 + c.toBits.toUInt64 * 4294967296 ≠ beyond := by
  have hlow := (pack_ends a c).1
  have hr : ¬Finite (lowEnd rejected).toBits := by
    unfold lowEnd rejected; rw [F32Bits.toBits_ofBits]
    unfold CodeLib.IEEE32.Finite; decide +kernel
  have hb : ¬Finite (lowEnd beyond).toBits := by
    unfold lowEnd beyond; rw [F32Bits.toBits_ofBits]
    unfold CodeLib.IEEE32.Finite; decide +kernel
  refine ⟨fun h => hr ?_, fun h => hb ?_⟩
  · rw [← h, hlow]; exact ha
  · rw [← h, hlow]; exact ha

theorem rejected_ne_beyond : rejected ≠ beyond := by decide

/-! ### The checks -/

theorem idx_row {I n : UInt64} {i : ℕ} (hI : I.toNat = i) (hi : i < 2 ^ 32)
    (hn : n.toNat < 2 ^ 32) : ∀ j < n.toNat, (I * n + UInt64.ofNat j).toNat = i * n.toNat + j := by
  intro j hj
  have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
  have h1 : (i + 1) * n.toNat ≤ 2 ^ 32 * n.toNat := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 ^ 32 * n.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hn (by norm_num)
  have h3 : (i + 1) * n.toNat = i * n.toNat + n.toNat := Nat.succ_mul _ _
  have hlt : i * n.toNat + j < 2 ^ 64 := by
    have : (2 : ℕ) ^ 32 * 2 ^ 32 = 2 ^ 64 := by norm_num
    omega
  rw [UInt64.toNat_add, UInt64.toNat_mul, hI, hj',
    Nat.mod_eq_of_lt (show i * n.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt]

theorem idx_col {K s n : UInt64} {k : ℕ} (hK : K.toNat = k) (hk : k < s.toNat)
    (hs : s.toNat < 2 ^ 32) (hn : n.toNat < 2 ^ 32) :
    ∀ j < n.toNat, (UInt64.ofNat j * s + K).toNat = j * s.toNat + k := by
  intro j hj
  have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
  have h1 : (j + 1) * s.toNat ≤ 2 ^ 32 * s.toNat := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 ^ 32 * s.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hs (by norm_num)
  have h3 : (j + 1) * s.toNat = j * s.toNat + s.toNat := Nat.succ_mul _ _
  have hlt : j * s.toNat + k < 2 ^ 64 := by
    have : (2 : ℕ) ^ 32 * 2 ^ 32 = 2 ^ 64 := by norm_num
    omega
  rw [UInt64.toNat_add, UInt64.toNat_mul, hK, hj',
    Nat.mod_eq_of_lt (show j * s.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt]

/-- The input checks of row `i` and box `k`: finite elements with `lo ≤ hi`. -/
def RowValid (W lo hi : Array Float32) (n s i k : ℕ) : Prop :=
  ∀ j < n, Finite W[i * n + j]!.toBits ∧ Finite lo[j * s + k]!.toBits ∧
    Finite hi[j * s + k]!.toBits ∧ v32 lo[j * s + k]! ≤ v32 hi[j * s + k]!

/-- The limits of row `i` and box `k`: small elements. -/
def RowSmall (W lo hi : Array Float32) (n s i k : ℕ) : Prop :=
  ∀ j < n, Small W[i * n + j]! ∧ Small lo[j * s + k]! ∧ Small hi[j * s + k]!

theorem rowOk_of {W lo hi : Array Float32} {n s i k : ℕ} (hv : RowValid W lo hi n s i k)
    (hs : RowSmall W lo hi n s i k) : RowOk W lo hi n s i k := fun j hj =>
  ⟨(hs j hj).1, (hs j hj).2.1, (hs j hj).2.2, (hv j hj).2.2.2⟩

theorem valid_iff (W lo hi : Array Float32) (N S I K : UInt64) (i k : ℕ)
    (hI : ∀ j < N.toNat, (I * N + UInt64.ofNat j).toNat = i * N.toNat + j)
    (hK : ∀ j < N.toNat, (UInt64.ofNat j * S + K).toNat = j * S.toNat + k) :
    LeanExe.loop N true (fun j acc =>
        acc && (decide (W[(I * N + j).toNat]!.abs ≤ maxF) &&
          decide (lo[(j * S + K).toNat]!.abs ≤ maxF) &&
          decide (hi[(j * S + K).toNat]!.abs ≤ maxF) &&
          decide (lo[(j * S + K).toNat]! ≤ hi[(j * S + K).toNat]!))) = true ↔
      RowValid W lo hi N.toNat S.toNat i k := by
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall₂_congr fun j hj => ?_
  rw [hI j hj, hK j hj]
  simp only [Bool.and_eq_true, decide_eq_true_eq, finite_iff]
  constructor
  · rintro ⟨⟨⟨hw, hl⟩, hh⟩, hle⟩
    exact ⟨hw, hl, hh, (le_val hl hh).mp hle⟩
  · rintro ⟨hw, hl, hh, hle⟩
    exact ⟨⟨⟨hw, hl⟩, hh⟩, (le_val hl hh).mpr hle⟩

theorem small_iff (W lo hi : Array Float32) (N S I K : UInt64) (i k : ℕ)
    (hI : ∀ j < N.toNat, (I * N + UInt64.ofNat j).toNat = i * N.toNat + j)
    (hK : ∀ j < N.toNat, (UInt64.ofNat j * S + K).toNat = j * S.toNat + k) :
    LeanExe.loop N true (fun j acc =>
        acc && (decide (W[(I * N + j).toNat]!.abs ≤ zBound) &&
          decide (lo[(j * S + K).toNat]!.abs ≤ zBound) &&
          decide (hi[(j * S + K).toNat]!.abs ≤ zBound))) = true ↔
      RowSmall W lo hi N.toNat S.toNat i k := by
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall₂_congr fun j hj => ?_
  rw [hI j hj, hK j hj]
  simp only [Bool.and_eq_true, decide_eq_true_eq, check_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-! ### The element of an output -/

/-- The element of output `e`, written with its row `I` and box `K`. -/
theorem elem_eq (W b lo hi : Array Float32) (m n s t e : UInt64) :
    (chanAffine32 W b lo hi m n s t)[e.toNat]! = if e.toNat < t.toNat then
      (let I := e / s
      let K := e % s
      let bi := b[I.toNat]!
      let valid := LeanExe.loop n true fun j acc =>
        acc && (decide (W[(I * n + j).toNat]!.abs ≤ maxF) &&
          decide (lo[(j * s + K).toNat]!.abs ≤ maxF) &&
          decide (hi[(j * s + K).toNat]!.abs ≤ maxF) &&
          decide (lo[(j * s + K).toNat]! ≤ hi[(j * s + K).toNat]!))
      let small := LeanExe.loop n true fun j acc =>
        acc && (decide (W[(I * n + j).toNat]!.abs ≤ zBound) &&
          decide (lo[(j * s + K).toNat]!.abs ≤ zBound) &&
          decide (hi[(j * s + K).toNat]!.abs ≤ zBound))
      let sl := LeanExe.loop n 0.0 fun j acc =>
        acc + W[(I * n + j).toNat]! *
          (if 0.0 ≤ W[(I * n + j).toNat]! then lo[(j * s + K).toNat]! else hi[(j * s + K).toNat]!)
      let su := LeanExe.loop n 0.0 fun j acc =>
        acc + W[(I * n + j).toNat]! *
          (if 0.0 ≤ W[(I * n + j).toNat]! then hi[(j * s + K).toNat]! else lo[(j * s + K).toNat]!)
      let mg := LeanExe.loop n 0.0 fun j acc =>
        acc + W[(I * n + j).toNat]!.abs *
          (if lo[(j * s + K).toNat]!.abs ≤ hi[(j * s + K).toNat]!.abs then
            hi[(j * s + K).toNat]!.abs else lo[(j * s + K).toNat]!.abs)
      let r := (mg + bi.abs + tiny) * scale n
      if n < 4294967296 && m < 4294967296 && s < 4294967296 && t == m * s &&
          decide (bi.abs ≤ maxF) && valid then
        if n < 65536 && decide (bi.abs ≤ zBound) && small then
          ((sl + bi) - r).toBits.toUInt64 + ((su + bi) + r).toBits.toUInt64 * 4294967296
        else beyond
      else rejected)
    else default := by
  split_ifs with he
  · rw [chanAffine32, LeanExe.Dialect.build_get he, UInt64.ofNat_toNat]
  · rw [chanAffine32, LeanExe.Dialect.build_get_out he]

/-- The lower sum of output `(i, k)`. -/
def sumLo (W lo hi : Array Float32) (n s i k : ℕ) : Float32 :=
  (List.range n).foldl (fun acc c => acc + xw W n i c * ylo W lo hi n s i k c) 0.0

/-- The upper sum of output `(i, k)`. -/
def sumHi (W lo hi : Array Float32) (n s i k : ℕ) : Float32 :=
  (List.range n).foldl (fun acc c => acc + xw W n i c * yhi W lo hi n s i k c) 0.0

/-- The magnitude sum of output `(i, k)`. -/
def sumMag (W lo hi : Array Float32) (n s i k : ℕ) : Float32 :=
  (List.range n).foldl (fun acc c => acc + xa W n i c * ym lo hi n s k c) 0.0

/-- The packed ends of output `(i, k)`. -/
def packed (W b lo hi : Array Float32) (n : UInt64) (s i k : ℕ) : UInt64 :=
  ((sumLo W lo hi n.toNat s i k + b[i]!) -
      (sumMag W lo hi n.toNat s i k + b[i]!.abs + tiny) * scale n).toBits.toUInt64 +
    ((sumHi W lo hi n.toNat s i k + b[i]!) +
      (sumMag W lo hi n.toNat s i k + b[i]!.abs + tiny) * scale n).toBits.toUInt64 * 4294967296

open scoped Classical in
/-- The element of output `e < t` with `n`, `m`, and `s` below `2^32` and `t = m s`: the packed
ends when the input is valid and within the limits, `beyond` when it is valid and beyond them,
and `rejected` when it is not valid. -/
theorem elem_sized (W b lo hi : Array Float32) (m n s t : UInt64) {e : ℕ} (he : e < t.toNat)
    (hn : n.toNat < 2 ^ 32) (hm : m.toNat < 2 ^ 32) (hs : s.toNat < 2 ^ 32)
    (ht : t.toNat = m.toNat * s.toNat) :
    let i := e / s.toNat
    let k := e % s.toNat
    (chanAffine32 W b lo hi m n s t)[e]! =
      if Finite b[i]!.toBits ∧ RowValid W lo hi n.toNat s.toNat i k then
        (if n.toNat < 2 ^ 16 ∧ Small b[i]! ∧ RowSmall W lo hi n.toNat s.toNat i k then
          packed W b lo hi n s.toNat i k else beyond)
      else rejected := by
  intro i k
  have he64 : e < 2 ^ 64 := lt_trans he (UInt64.toNat_lt t)
  have hs0 : 0 < s.toNat := by
    rcases Nat.eq_zero_or_pos s.toNat with h0 | h0
    · rw [h0, Nat.mul_zero] at ht; omega
    · exact h0
  have hix : i < m.toNat := by
    show e / s.toNat < m.toNat
    rw [Nat.div_lt_iff_lt_mul hs0]; omega
  have hk : k < s.toNat := Nat.mod_lt _ hs0
  have hI : (UInt64.ofNat e / s).toNat = i := by
    rw [UInt64.toNat_div, ofNat_toNat he64]
  have hK : (UInt64.ofNat e % s).toNat = k := by
    rw [UInt64.toNat_mod, ofNat_toNat he64]
  have hrow := idx_row (n := n) hI (by omega) hn
  have hcol := idx_col (n := n) hK hk hs hn
  have h := elem_eq W b lo hi m n s t (UInt64.ofNat e)
  rw [ofNat_toNat he64, ite_eq_left he] at h
  rw [h]
  simp only []
  rw [loop_lo W lo hi n s _ _ i k hrow hcol, loop_hi W lo hi n s _ _ i k hrow hcol,
    loop_mag W lo hi n s _ _ i k hrow hcol, hI]
  have hms : (m * s).toNat = m.toNat * s.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)
  have hsz : (decide (n < 4294967296) && decide (m < 4294967296) && decide (s < 4294967296) &&
      (t == m * s)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact UInt64.lt_iff_toNat_lt.mpr (by simpa using hn)
    · exact UInt64.lt_iff_toNat_lt.mpr (by simpa using hm)
    · exact UInt64.lt_iff_toNat_lt.mpr (by simpa using hs)
    · exact UInt64.toNat_inj.mp (by rw [hms, ht])
  have hval := valid_iff W lo hi n s (UInt64.ofNat e / s) (UInt64.ofNat e % s) i k hrow hcol
  have hsml := small_iff W lo hi n s (UInt64.ofNat e / s) (UInt64.ofNat e % s) i k hrow hcol
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
  by_cases hv : Finite b[i]!.toBits ∧ RowValid W lo hi n.toNat s.toNat i k
  · rw [ite_eq_left hv, ite_eq_left (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hsz, (finite_iff _).mpr hv.1⟩, hval.mpr hv.2⟩)]
    by_cases hw : n.toNat < 2 ^ 16 ∧ Small b[i]! ∧ RowSmall W lo hi n.toNat s.toNat i k
    · rw [ite_eq_left hw, ite_eq_left]
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨UInt64.lt_iff_toNat_lt.mpr (by simpa using hw.1), (check_iff _).mpr hw.2.1⟩,
          hsml.mpr hw.2.2⟩
    · rw [ite_eq_right hw, ite_eq_right]
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hw ⟨by simpa using UInt64.lt_iff_toNat_lt.mp hc.1.1, (check_iff _).mp hc.1.2,
        hsml.mp hc.2⟩
  · rw [ite_eq_right hv, ite_eq_right]
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hv ⟨(finite_iff _).mp hc.1.2, hval.mp hc.2⟩

/-- **Soundness of an accepted output.**  When the checks of row `i` and box `k` pass, the word of
output `i s + k` holds finite binary32 ends that lie at or beyond the exact ends
`(W⁺ l + W⁻ u + b)ᵢ` and `(W⁺ u + W⁻ l + b)ᵢ` of the box `l ≤ z ≤ u`, contain coordinate `i` of
`W z + b` for every `z` of the box, and lie within `(n + 4) (Sᵢₖ + |bᵢ| + 2^-125) 2^-22` of the
exact ends, `Sᵢₖ = Σⱼ |Wᵢⱼ| max(|lⱼ|, |uⱼ|)`. -/
theorem chanAffine32_sound {W b lo hi : Array Float32} {m n s t : UInt64} {i k : ℕ}
    (hix : i < m.toNat) (hk : k < s.toNat)
    (hA : Accepts W b lo hi m.toNat n.toNat s.toNat t.toNat i k) :
    let w := (chanAffine32 W b lo hi m n s t)[i * s.toNat + k]!
    let M := mat32 m.toNat n.toNat W
    let c := vec32 m.toNat b
    let l := col32 s.toNat k n.toNat lo
    let u := col32 s.toNat k n.toNat hi
    Finite (lowEnd w).toBits ∧ Finite (highEnd w).toBits ∧
      v32 (lowEnd w) ≤ affLower M c l u ⟨i, hix⟩ ∧ affUpper M c l u ⟨i, hix⟩ ≤ v32 (highEnd w) ∧
      (∀ z ∈ Set.Icc l u, (M *ᵥ z + c) ⟨i, hix⟩ ∈ Set.Icc (v32 (lowEnd w)) (v32 (highEnd w))) ∧
      affLower M c l u ⟨i, hix⟩ - v32 (lowEnd w) ≤
        dist n.toNat (magnitude (M ⟨i, hix⟩) l u) |c ⟨i, hix⟩| ∧
      v32 (highEnd w) - affUpper M c l u ⟨i, hix⟩ ≤
        dist n.toNat (magnitude (M ⟨i, hix⟩) l u) |c ⟨i, hix⟩| := by
  intro w M c l u
  have hA' := hA
  obtain ⟨hn, hm, hs, ht, hb, hrow⟩ := hA'
  have he : i * s.toNat + k < t.toNat := by rw [ht]; nlinarith
  have hdiv : (i * s.toNat + k) / s.toNat = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
  have hmod : (i * s.toNat + k) % s.toNat = k := Nat.mul_add_mod_of_lt hk
  have h := elem_sized W b lo hi m n s t he (by omega) hm hs ht
  simp only [] at h
  rw [hdiv, hmod] at h
  rw [ite_eq_left ⟨hb.1, fun j hj => ⟨(hrow j hj).1.1, (hrow j hj).2.1.1, (hrow j hj).2.2.1.1,
      (hrow j hj).2.2.2⟩⟩,
    ite_eq_left ⟨hn, hb, fun j hj => ⟨(hrow j hj).1, (hrow j hj).2.1, (hrow j hj).2.2.1⟩⟩] at h
  have hw : w = packed W b lo hi n s.toNat i k := h
  obtain ⟨hl, hh⟩ := pack_ends ((sumLo W lo hi n.toNat s.toNat i k + b[i]!) -
      (sumMag W lo hi n.toNat s.toNat i k + b[i]!.abs + tiny) * scale n)
    ((sumHi W lo hi n.toNat s.toNat i k + b[i]!) +
      (sumMag W lo hi n.toNat s.toNat i k + b[i]!.abs + tiny) * scale n)
  rw [hw, packed, hl, hh]
  obtain ⟨hS0, hSb, hL, hU, fl, el, fu, eu, fm, em⟩ := row_sums hix hn hrow
  obtain ⟨fq, eq⟩ := scale_val hn
  obtain ⟨fL, sL, dL⟩ := lower_end hn hS0 hSb hL fl el fm em hb fq eq
  obtain ⟨fU, sU, dU⟩ := upper_end hn hS0 hSb hU fu eu fm em hb fq eq
  have hc : c ⟨i, hix⟩ = v32 b[i]! := rfl
  have aL := affLower_apply M c l u ⟨i, hix⟩
  have aU := affUpper_apply M c l u ⟨i, hix⟩
  rw [hc] at aL aU
  refine ⟨fL, fU, ?_, ?_, fun z hz => ?_, ?_, ?_⟩
  · rw [aL]; exact sL
  · rw [aU]; exact sU
  · have hm := affine_mem_box M c hz
    exact ⟨le_trans (by rw [aL]; exact sL) (hm.1 ⟨i, hix⟩),
      le_trans (hm.2 ⟨i, hix⟩) (by rw [aU]; exact sU)⟩
  · rw [aL, hc]; exact dL
  · rw [aU, hc]; exact dU

/-- **The statuses.**  Output `e < t` is `rejected` exactly when the input of row `e / s` and box
`e % s` is not valid, and `beyond` exactly when it is valid and beyond the limits. -/
theorem chanAffine32_status (W b lo hi : Array Float32) (m n s t : UInt64) {e : ℕ}
    (he : e < t.toNat) :
    ((chanAffine32 W b lo hi m n s t)[e]! = rejected ↔
        ¬Valid W b lo hi m.toNat n.toNat s.toNat t.toNat (e / s.toNat) (e % s.toNat)) ∧
      ((chanAffine32 W b lo hi m n s t)[e]! = beyond ↔
        Valid W b lo hi m.toNat n.toNat s.toNat t.toNat (e / s.toNat) (e % s.toNat) ∧
          ¬Within W b lo hi n.toNat s.toNat (e / s.toNat) (e % s.toNat)) := by
  have hrb := rejected_ne_beyond
  by_cases hsz : n.toNat < 2 ^ 32 ∧ m.toNat < 2 ^ 32 ∧ s.toNat < 2 ^ 32 ∧
      t.toNat = m.toNat * s.toNat
  · obtain ⟨hn, hm, hs, ht⟩ := hsz
    have hs0 : 0 < s.toNat := by
      rcases Nat.eq_zero_or_pos s.toNat with h0 | h0
      · rw [h0, Nat.mul_zero] at ht; omega
      · exact h0
    have hix : e / s.toNat < m.toNat := by rw [Nat.div_lt_iff_lt_mul hs0]; omega
    have hk : e % s.toNat < s.toNat := Nat.mod_lt _ hs0
    have h := elem_sized W b lo hi m n s t he hn hm hs ht
    have hV : Valid W b lo hi m.toNat n.toNat s.toNat t.toNat (e / s.toNat) (e % s.toNat) ↔
        Finite b[e / s.toNat]!.toBits ∧ RowValid W lo hi n.toNat s.toNat (e / s.toNat)
          (e % s.toNat) :=
      ⟨fun hv => ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩, fun hv => ⟨hn, hm, hs, ht, hv.1, hv.2⟩⟩
    have hW : Valid W b lo hi m.toNat n.toNat s.toNat t.toNat (e / s.toNat) (e % s.toNat) →
        (Within W b lo hi n.toNat s.toNat (e / s.toNat) (e % s.toNat) ↔
          n.toNat < 2 ^ 16 ∧ Small b[e / s.toNat]! ∧
            RowSmall W lo hi n.toNat s.toNat (e / s.toNat) (e % s.toNat)) := fun hv =>
      ⟨fun hw => ⟨hw.1, ⟨hv.2.2.2.2.1, hw.2.1⟩, fun j hj => ⟨⟨(hv.2.2.2.2.2 j hj).1,
          (hw.2.2 j hj).1⟩, ⟨(hv.2.2.2.2.2 j hj).2.1, (hw.2.2 j hj).2.1⟩,
          ⟨(hv.2.2.2.2.2 j hj).2.2.1, (hw.2.2 j hj).2.2⟩⟩⟩,
        fun hw => ⟨hw.1, hw.2.1.2, fun j hj => ⟨(hw.2.2 j hj).1.2, (hw.2.2 j hj).2.1.2,
          (hw.2.2 j hj).2.2.2⟩⟩⟩
    by_cases hv : Valid W b lo hi m.toNat n.toNat s.toNat t.toNat (e / s.toNat) (e % s.toNat)
    · rw [h, ite_eq_left (hV.mp hv)]
      by_cases hw : Within W b lo hi n.toNat s.toNat (e / s.toNat) (e % s.toNat)
      · rw [ite_eq_left ((hW hv).mp hw)]
        have hA := (accepts_iff W b lo hi m.toNat n.toNat s.toNat t.toNat _ _).mpr ⟨hv, hw⟩
        have hsnd := (chanAffine32_sound hix hk hA).1
        rw [Nat.div_add_mod' e s.toNat, h, ite_eq_left (hV.mp hv), ite_eq_left ((hW hv).mp hw), packed]
          at hsnd
        rw [(pack_ends _ _).1] at hsnd
        obtain ⟨n1, n2⟩ := pack_ne (c := (sumHi W lo hi n.toNat s.toNat (e / s.toNat)
          (e % s.toNat) + b[e / s.toNat]!) + (sumMag W lo hi n.toNat s.toNat (e / s.toNat)
          (e % s.toNat) + b[e / s.toNat]!.abs + tiny) * scale n) hsnd
        rw [packed]
        exact ⟨⟨fun hr => absurd hr n1, fun hn' => absurd hv hn'⟩,
          ⟨fun hb' => absurd hb' n2, fun h' => absurd hw h'.2⟩⟩
      · rw [ite_eq_right (fun h' => hw ((hW hv).mpr h'))]
        exact ⟨⟨fun hr => absurd hr.symm hrb, fun hn' => absurd hv hn'⟩,
          ⟨fun _ => ⟨hv, hw⟩, fun _ => rfl⟩⟩
    · rw [h, ite_eq_right (fun h' => hv (hV.mpr h'))]
      exact ⟨⟨fun _ => hv, fun _ => rfl⟩, ⟨fun hb' => absurd hb' hrb, fun h' => absurd h'.1 hv⟩⟩
  · have hnv : ¬Valid W b lo hi m.toNat n.toNat s.toNat t.toNat (e / s.toNat) (e % s.toNat) :=
      fun hv => hsz ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
    have hr : (chanAffine32 W b lo hi m n s t)[e]! = rejected := by
      have h := elem_eq W b lo hi m n s t (UInt64.ofNat e)
      have he64 : e < 2 ^ 64 := lt_trans he (UInt64.toNat_lt t)
      rw [ofNat_toNat he64, ite_eq_left he] at h
      rw [h]
      simp only []
      rw [ite_eq_right]
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨hn, hm⟩, hs⟩, ht⟩, -⟩, -⟩ := hc
      apply hsz
      have hn' : n.toNat < 2 ^ 32 := by simpa using UInt64.lt_iff_toNat_lt.mp hn
      have hm' : m.toNat < 2 ^ 32 := by simpa using UInt64.lt_iff_toNat_lt.mp hm
      have hs' : s.toNat < 2 ^ 32 := by simpa using UInt64.lt_iff_toNat_lt.mp hs
      have hms : (m * s).toNat = m.toNat * s.toNat := by
        rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)
      exact ⟨hn', hm', hs', by rw [ht, hms]⟩
    rw [hr]
    exact ⟨⟨fun _ => hnv, fun _ => rfl⟩, ⟨fun hb' => absurd hb' hrb, fun h' => absurd h'.1 hnv⟩⟩

/-- **The statement of the kernel's function.**  `chanAffine32` returns `t` words that meet
`Meets`: `rejected` exactly for the outputs whose input is not valid, `beyond` exactly for the
valid outputs beyond the limits, and for every accepted output `i s + k` the ends of
`chanAffine32_sound`. -/
theorem chanAffine32_spec (W b lo hi : Array Float32) (m n s t : UInt64) :
    Meets W b lo hi m.toNat n.toNat s.toNat t.toNat (chanAffine32 W b lo hi m n s t) := by
  intro _
  refine ⟨LeanExe.Dialect.build_size _ _, fun e he => chanAffine32_status W b lo hi m n s t he,
    fun i k hk hA => ?_⟩
  have he : i.val * s.toNat + k < t.toNat := by
    rw [hA.2.2.2.1]; nlinarith [i.isLt]
  exact ⟨he, chanAffine32_sound i.isLt hk hA⟩

end Library.Numerics.LinearAlgebra.Interval.Channel32
