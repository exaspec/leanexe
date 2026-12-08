module

public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Compiled
public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Accept
public import Verified.Master

@[expose] public section

/-!
The master theorem of the interval matrix product by error inflation: the export `intervalMatMul`
of `compiled.module`, called from a ready store on any arrays and dimensions, returns without a
trap, allocating at most 224 bytes on invalid input and `72 m p + 280` bytes otherwise, a matrix of
intervals with its magnitude and error matrices, whose status and entries
`intervalMatMul_master` relates to the specification of `Spec.lean`.  An array in memory has fewer
than `2^29` elements, which gives the size conditions of the entries, acceptance, and rejection
theorems.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MatMul

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (mat)
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

theorem intervalMatMul_export :
    ({ name := "intervalMatMul", funcIdx := 23 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem intervalMatMul_bound_le
    (x : Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.intervalMatMul.bound x ≤ 72 * (x.2.2.2.1.toNat * x.2.2.2.2.2.toNat) + 280 := by
  obtain ⟨A, lo, hi, m, k, p⟩ := x
  have hle : (m * p).toNat ≤ m.toNat * p.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  rw [compiled.intervalMatMul.bound_eq, compiled.collectMat.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

open scoped Classical in
/-- The allocation of `intervalMatMul`: 224 bytes on invalid input, `72 m p + 280` otherwise. -/
theorem intervalMatMul_alloc
    (x : Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.intervalMatMul.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidProd x.1 x.2.1 x.2.2.1 x.2.2.2.1.toNat x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 224
      else 72 * (x.2.2.2.1.toNat * x.2.2.2.2.2.toNat) + 280 := by
  split_ifs with h
  · obtain ⟨A, lo, hi, m, k, p⟩ := x
    obtain ⟨hA, hl, hh, hn⟩ := h
    have hv : validProd A lo hi m k p = false := by
      cases e : validProd A lo hi m k p
      · rfl
      · exact absurd ((validProd_iff hA hl hh).mp e) hn
    rw [compiled.intervalMatMul.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · exact intervalMatMul_bound_le x

/-- The statement of `intervalMatMul_master` for the native function, for arrays of fewer than
`2^29` elements. -/
theorem intervalMatMul_spec (A lo hi : Array Float) (m' k' p' : UInt64) (hA : A.size < 2 ^ 29)
    (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 29) :
    let r := intervalMatMul A lo hi m' k' p'
    let m := m'.toNat
    let k := k'.toNat
    let p := p'.toNat
    let M := mat m k A
    let L := mat k p lo
    let U := mat k p hi
    let γ := (k : ℝ) / (2 ^ 53 - k)
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidProd A lo hi m k p) ∧
    (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[] ∧ r.mag = #[] ∧ r.err = #[]) ∧
    (r.status = 0 → ValidProd A lo hi m k p ∧ r.lo.size = m * p ∧ r.hi.size = m * p ∧
      r.mag.size = m * p ∧ r.err.size = m * p ∧
      (∀ e < m * p, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits ∧ Finite r.mag[e]!.toBits ∧
        Finite r.err[e]!.toBits) ∧
      (∀ Z : Matrix (Fin k) (Fin p) ℝ, (∀ t c, L t c ≤ Z t c ∧ Z t c ≤ U t c) →
        ∀ i j, mat m p r.lo i j ≤ (M * Z) i j ∧ (M * Z) i j ≤ mat m p r.hi i j) ∧
      ∀ (i : Fin m) (j : Fin p),
        mat m p r.lo i j ≤ mat m p r.hi i j ∧
        mat m p r.lo i j ≤ prodLower M L U i j ∧ prodUpper M L U i j ≤ mat m p r.hi i j ∧
        |mat m p r.lo i j - prodLower M L U i j| ≤
          2 * γ * magnitude (M i) (Lᵀ j) (Uᵀ j) * (1 + 1 / 2 ^ 18) +
            magnitude (M i) (Lᵀ j) (Uᵀ j) / 2 ^ 50 + (k + 1) / 2 ^ 1071 ∧
        |mat m p r.hi i j - prodUpper M L U i j| ≤
          2 * γ * magnitude (M i) (Lᵀ j) (Uᵀ j) * (1 + 1 / 2 ^ 18) +
            magnitude (M i) (Lᵀ j) (Uᵀ j) / 2 ^ 50 + (k + 1) / 2 ^ 1071 ∧
        magnitude (M i) (Lᵀ j) (Uᵀ j) ≤ mat m p r.mag i j ∧
        mat m p r.mag i j ≤ magnitude (M i) (Lᵀ j) (Uᵀ j) +
          k * (magnitude (M i) (Lᵀ j) (Uᵀ j) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
        γ * mat m p r.mag i j + k / 2 ^ 1074 ≤ mat m p r.err i j ∧
        mat m p r.err i j ≤ (γ * mat m p r.mag i j + k / 2 ^ 1074) * (1 + 1 / 2 ^ 49) +
          mat m p r.mag i j / 2 ^ 1072 + 1 / 2 ^ 1071 ∧
        |mat m p r.lo i j - prodLower M L U i j| ≤
          2 * mat m p r.err i j + (|prodLower M L U i j| + 2 * mat m p r.err i j) / 2 ^ 51 +
            1 / 2 ^ 1074 ∧
        |mat m p r.hi i j - prodUpper M L U i j| ≤
          2 * mat m p r.err i j + (|prodUpper M L U i j| + 2 * mat m p r.err i j) / 2 ^ 51 +
            1 / 2 ^ 1074 ∧
        Finite (rowColSum false A lo hi k p i j).toBits ∧
        Finite (rowColSum true A lo hi k p i j).toBits ∧
        |value (rowColSum false A lo hi k p i j).toBits - prodLower M L U i j| ≤
          mat m p r.err i j ∧
        |value (rowColSum true A lo hi k p i j).toBits - prodUpper M L U i j| ≤
          mat m p r.err i j ∧
        (0 < k → r.lo[i.val * p + j.val]! =
            (outSub false (rowColSum false A lo hi k p i j) r.err[i.val * p + j.val]!).value ∧
          r.hi[i.val * p + j.val]! =
            (outAdd true (rowColSum true A lo hi k p i j) r.err[i.val * p + j.val]!).value)) ∧
    (r.status = 1 → ValidProd A lo hi m k p ∧
      ∃ (i : Fin m) (j : Fin p), 2 ^ 1021 * (1 - 1 / 2 ^ 20) < magnitude (M i) (Lᵀ j) (Uᵀ j)) ∧
    (ValidProd A lo hi m k p →
      (∀ (i : Fin m) (j : Fin p), magnitude (M i) (Lᵀ j) (Uᵀ j) ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20)) →
        r.status = 0) ∧
    (ValidProd A lo hi m k p →
      (∃ (i : Fin m) (j : Fin p), 2 ^ 1021 < magnitude (M i) (Lᵀ j) (Uᵀ j)) → r.status = 1) ∧
    (ValidProd A lo hi m k p → k = 0 → r.status = 0 ∧ ∀ e < m * p,
      value r.lo[e]!.toBits = 0 ∧ value r.hi[e]!.toBits = 0 ∧ value r.mag[e]!.toBits = 0 ∧
        value r.err[e]!.toBits = 0) := by
  intro r m k p M L U γ
  have hA64 : A.size < 2 ^ 64 := hA.trans (by norm_num)
  have hl64 : lo.size < 2 ^ 64 := hl.trans (by norm_num)
  have hh64 : hi.size < 2 ^ 64 := hh.trans (by norm_num)
  obtain ⟨hs, h3, hne⟩ := intervalMatMul_status A lo hi m' k' p'
  have h3' : r.status = 3 ↔ ¬ValidProd A lo hi m k p := by
    rw [h3, ← validProd_iff hA64 hl64 hh64]
    simp
  have hkp : ValidProd A lo hi m k p → 0 < p → k ≤ 2 ^ 29 := fun hV hp => by
    have e : lo.size = k * p := hV.2.2.2.2.1
    have : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    omega
  have hacc : ValidProd A lo hi m k p →
      (∀ (i : Fin m) (j : Fin p), magnitude (M i) (Lᵀ j) (Uᵀ j) ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20)) →
        r.status = 0 := fun hV hm => intervalMatMul_accepts (hkp hV) hV hm
  refine ⟨hs, h3', hne, fun h0 => ?_, fun h1 => ?_, hacc,
    fun hV hm => intervalMatMul_rejects hA64 hl64 hh64 hV hm, fun hV hk0 => intervalMatMul_zero hV hk0⟩
  · obtain ⟨hV, s1, s2, s3, s4, hf, hbox⟩ := intervalMatMul_sound hA64 hl64 hh64 h0
    refine ⟨hV, s1, s2, s3, s4, hf, hbox, fun i j => ?_⟩
    have hk := hkp hV (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
    obtain ⟨c1, c2, c3, c4, c5, c6, -, c8, c9, c10⟩ :=
      intervalMatMul_entries hA64 hl64 hh64 hk h0 i j
    obtain ⟨u1, u2, u3, u4, u5, -⟩ := intervalMatMul_sums hA64 hl64 hh64 hk h0 i j
    have hLU : ∀ t c, L t c ≤ L t c ∧ L t c ≤ U t c := fun t c =>
      ⟨le_rfl, (hV.2.2.2.2.2.2.2 (t.val * p + c.val) (idx_lt t.isLt c.isLt)).2.2⟩
    obtain ⟨o1, o2⟩ := hbox L hLU i j
    exact ⟨o1.trans o2, c1, c2, c3, c4, c5, c6, u3, c8, c9, c10, u1, u2, u4, u5,
      fun hpos => intervalMatMul_words hA64 hl64 hh64 hpos h0 i j⟩
  · have hV : ValidProd A lo hi m k p := by
      by_contra hn
      have := h3'.mpr hn
      rw [h1] at this
      exact absurd this (by decide)
    refine ⟨hV, ?_⟩
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have := hacc hV hall
    rw [h1] at this
    exact absurd this (by decide)

open scoped Classical in
/-- **The interval matrix product by error inflation.**  The export `intervalMatMul`, called on
arrays `A`, `lo`, and `hi` of binary64 words and words `m`, `k`, and `p`, returns without a trap,
allocating at most 224 bytes on invalid input of arrays below `2^64` elements, which every array in
memory is, and `72 m p + 280` bytes otherwise, a record `r` of a status 0, 1, or 3 and four arrays;
status 3 exactly when the input is not `ValidProd`, and empty arrays unless the status is 0.  Write
`M`, `L`, and `U` for the matrices that `A`, `lo`, and `hi` store by rows, `γ_k = k / (2^53 - k)`,
and `Sᵢⱼ = Σₜ |Mᵢₜ| max(|Lₜⱼ|, |Uₜⱼ|)`.  An accepted `r` comes from valid input and holds four arrays
of `m p` finite words, read by rows as the matrices of the lower ends, the upper ends, the
magnitude bounds `S̄`, and the error bounds `E`.  Every entry of `M Z` lies between the ends for
every `Z` with `L ≤ Z ≤ U`; each entry's ends are ordered, lie beyond the exact ends
`(M⁺ L + M⁻ U)ᵢⱼ` and `(M⁺ U + M⁻ L)ᵢⱼ`, and lie within
`2 γ_k Sᵢⱼ (1 + 2^-18) + Sᵢⱼ 2^-50 + (k + 1) 2^-1071` of them; `Sᵢⱼ ≤ S̄ᵢⱼ ≤ Sᵢⱼ + k (Sᵢⱼ 2^-49 +
2^-1071)`; `γ_k S̄ᵢⱼ + k 2^-1074 ≤ Eᵢⱼ ≤ (γ_k S̄ᵢⱼ + k 2^-1074)(1 + 2^-49) + S̄ᵢⱼ 2^-1072 + 2^-1071`;
each end lies within `2 Eᵢⱼ + (|exact end| + 2 Eᵢⱼ) 2^-51 + 2^-1074` of its exact end; the
left-to-right sums `rowColSum` of the selected products, rounded to nearest, are finite and within
`Eᵢⱼ` of the exact ends; and for `k ≥ 1` the lower end is the word of the library's
`outSub false` on the lower sum and `Eᵢⱼ`, and the upper end that of `outAdd true` on the upper sum
and `Eᵢⱼ`.  Status 1
comes from valid input with an entry of `Sᵢⱼ > 2^1021 (1 - 2^-20)`; valid input whose entries all
have `Sᵢⱼ ≤ 2^1021 (1 - 2^-20)` is accepted, and valid input with an entry of `Sᵢⱼ > 2^1021` has
status 1.  Valid input with `k = 0` gives status 0 and the value 0 in every word of the four
arrays. -/
theorem intervalMatMul_master :
    Verified.Master compiled.module compiled.tables "intervalMatMul"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidProd x.1 x.2.1 x.2.2.1 x.2.2.2.1.toNat x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 224
        else 72 * (x.2.2.2.1.toNat * x.2.2.2.2.2.toNat) + 280)
      (fun _ : Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64 => True)
      (fun x (r : IntervalMat) =>
        let A := x.1
        let lo := x.2.1
        let hi := x.2.2.1
        let m := x.2.2.2.1.toNat
        let k := x.2.2.2.2.1.toNat
        let p := x.2.2.2.2.2.toNat
        let M := mat m k A
        let L := mat k p lo
        let U := mat k p hi
        let γ := (k : ℝ) / (2 ^ 53 - k)
        (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
        (r.status = 3 ↔ ¬ValidProd A lo hi m k p) ∧
        (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[] ∧ r.mag = #[] ∧ r.err = #[]) ∧
        (r.status = 0 → ValidProd A lo hi m k p ∧ r.lo.size = m * p ∧ r.hi.size = m * p ∧
          r.mag.size = m * p ∧ r.err.size = m * p ∧
          (∀ e < m * p, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits ∧
            Finite r.mag[e]!.toBits ∧ Finite r.err[e]!.toBits) ∧
          (∀ Z : Matrix (Fin k) (Fin p) ℝ, (∀ t c, L t c ≤ Z t c ∧ Z t c ≤ U t c) →
            ∀ i j, mat m p r.lo i j ≤ (M * Z) i j ∧ (M * Z) i j ≤ mat m p r.hi i j) ∧
          ∀ (i : Fin m) (j : Fin p),
            mat m p r.lo i j ≤ mat m p r.hi i j ∧
            mat m p r.lo i j ≤ prodLower M L U i j ∧ prodUpper M L U i j ≤ mat m p r.hi i j ∧
            |mat m p r.lo i j - prodLower M L U i j| ≤
              2 * γ * magnitude (M i) (Lᵀ j) (Uᵀ j) * (1 + 1 / 2 ^ 18) +
                magnitude (M i) (Lᵀ j) (Uᵀ j) / 2 ^ 50 + (k + 1) / 2 ^ 1071 ∧
            |mat m p r.hi i j - prodUpper M L U i j| ≤
              2 * γ * magnitude (M i) (Lᵀ j) (Uᵀ j) * (1 + 1 / 2 ^ 18) +
                magnitude (M i) (Lᵀ j) (Uᵀ j) / 2 ^ 50 + (k + 1) / 2 ^ 1071 ∧
            magnitude (M i) (Lᵀ j) (Uᵀ j) ≤ mat m p r.mag i j ∧
            mat m p r.mag i j ≤ magnitude (M i) (Lᵀ j) (Uᵀ j) +
              k * (magnitude (M i) (Lᵀ j) (Uᵀ j) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
            γ * mat m p r.mag i j + k / 2 ^ 1074 ≤ mat m p r.err i j ∧
            mat m p r.err i j ≤ (γ * mat m p r.mag i j + k / 2 ^ 1074) * (1 + 1 / 2 ^ 49) +
              mat m p r.mag i j / 2 ^ 1072 + 1 / 2 ^ 1071 ∧
            |mat m p r.lo i j - prodLower M L U i j| ≤
              2 * mat m p r.err i j + (|prodLower M L U i j| + 2 * mat m p r.err i j) / 2 ^ 51 +
                1 / 2 ^ 1074 ∧
            |mat m p r.hi i j - prodUpper M L U i j| ≤
              2 * mat m p r.err i j + (|prodUpper M L U i j| + 2 * mat m p r.err i j) / 2 ^ 51 +
                1 / 2 ^ 1074 ∧
            Finite (rowColSum false A lo hi k p i j).toBits ∧
            Finite (rowColSum true A lo hi k p i j).toBits ∧
            |value (rowColSum false A lo hi k p i j).toBits - prodLower M L U i j| ≤
              mat m p r.err i j ∧
            |value (rowColSum true A lo hi k p i j).toBits - prodUpper M L U i j| ≤
              mat m p r.err i j ∧
            (0 < k → r.lo[i.val * p + j.val]! =
                (outSub false (rowColSum false A lo hi k p i j) r.err[i.val * p + j.val]!).value ∧
              r.hi[i.val * p + j.val]! =
                (outAdd true (rowColSum true A lo hi k p i j) r.err[i.val * p + j.val]!).value)) ∧
        (r.status = 1 → ValidProd A lo hi m k p ∧
          ∃ (i : Fin m) (j : Fin p), 2 ^ 1021 * (1 - 1 / 2 ^ 20) < magnitude (M i) (Lᵀ j) (Uᵀ j)) ∧
        (ValidProd A lo hi m k p →
          (∀ (i : Fin m) (j : Fin p), magnitude (M i) (Lᵀ j) (Uᵀ j) ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20)) →
            r.status = 0) ∧
        (ValidProd A lo hi m k p →
          (∃ (i : Fin m) (j : Fin p), 2 ^ 1021 < magnitude (M i) (Lᵀ j) (Uᵀ j)) →
            r.status = 1) ∧
        (ValidProd A lo hi m k p → k = 0 → r.status = 0 ∧ ∀ e < m * p,
          value r.lo[e]!.toBits = 0 ∧ value r.hi[e]!.toBits = 0 ∧ value r.mag[e]!.toBits = 0 ∧
            value r.err[e]!.toBits = 0)) :=
  .of_trapFree (.ofA compiled.intervalMatMul.trapFree) nofun intervalMatMul_export
    (fun x _ _ _ h => h.mono (intervalMatMul_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (intervalMatMul_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩, _⟩⟩⟩ _ =>
      intervalMatMul_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32)

#print axioms intervalMatMul_master
#print axioms intervalMatMul_sound
#print axioms intervalMatMul_entries
#print axioms intervalMatMul_accepts
#print axioms intervalMatMul_rejects
#print axioms image_prod_entry

end Library.Numerics.LinearAlgebra.Inflated.MatMul
