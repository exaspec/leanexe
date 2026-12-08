module

public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Proof

@[expose] public section

/-!
Distances, the computed magnitude and error matrices, acceptance, and rejection of the interval
matrix product by error inflation.  Each accepted entry is the error-inflated dot product's
`dotCore` on row `i` and column `j`, so `dotCore_near` gives its distance from the exact ends;
`magBound_ge` and `magBound_close` bound its magnitude field between `Sᵢⱼ` and
`Sᵢⱼ + k (Sᵢⱼ 2^-49 + 2^-1071)`; `budget_ge` and `budget_close` bound its error field from below
by `γ_k Sᵢⱼ + k 2^-1074` and from above; and `errBound_covers` with the outward steps of `outSub`
and `outAdd` places each end within `2 Eᵢⱼ` plus one rounding of the exact end (`widen_arith`), so
the result is the sums rounded to nearest widened by the error matrix.  `entry_facts` gathers these
for one entry, and the map's theorems follow through `entries_get` and `collectMat_spec`.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MatMul

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (rowArr rowArr_get rowArr_size row row_size
  vec_row mat)
open LeanExe.ProofKit
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### One rounding -/

/-- An accepted difference, moved one step outward, lies within `|d| 2^-51 + 2^-1074` of the
exact difference `d`. -/
theorem outSub_near {up : Bool} {a b : Float} (h : (outSub up a b).status = 0) :
    |value (outSub up a b).value.toBits - (value a.toBits - value b.toBits)| ≤
      |value a.toBits - value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  have o := outSub_outward up a b
  obtain ⟨⟨fa, fb⟩, fm, -⟩ := o.1.mp h
  obtain ⟨ev, -⟩ := o.2 h
  have em := Library.Numerics.Polynomial.Rounding.sub_rel fa fb fm
  rw [unitRoundoff_eq] at em
  set d := value a.toBits - value b.toBits
  set q := value (Wasm.IEEE64.sub a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |d| := by
    have := abs_sub_abs_le_abs_sub q d
    linarith
  have dn : |value (F64Outward.neighbor up (Wasm.IEEE64.sub a.toBits b.toBits)) - q| ≤
      |q| / 2 ^ 52 + 1 / 2 ^ 1074 := by
    cases up
    · exact Library.Numerics.Polynomial.nextDown_dist fm
    · exact Library.Numerics.Polynomial.nextUp_dist fm
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.sub a.toBits b.toBits))) q d
  have hd0 := abs_nonneg d
  linarith

/-- **The widening by the error bound**, over plain reals.  A value `y` within `2 e` of the exact
end `L`, rounded and moved outward to `v`, lies within `2 e + (|L| + 2 e) 2^-51 + 2^-1074` of
`L`. -/
theorem widen_arith {L y e v : ℝ} (hy : |y - L| ≤ 2 * e)
    (hv : |v - y| ≤ |y| / 2 ^ 51 + 1 / 2 ^ 1074) :
    |v - L| ≤ 2 * e + (|L| + 2 * e) / 2 ^ 51 + 1 / 2 ^ 1074 := by
  have h1 : |v - L| ≤ |v - y| + |y - L| := abs_sub_le v y L
  have h2 : |y| ≤ |L| + 2 * e := by
    have := abs_sub_abs_le_abs_sub y L
    linarith
  have h3 : |y| / 2 ^ 51 ≤ (|L| + 2 * e) / 2 ^ 51 := div_le_div_of_nonneg_right h2 (by positivity)
  linarith

/-! ### One entry -/

/-- **The facts of one accepted entry.**  Its ends bracket the exact ends `L` and `U` and lie within
the error-inflated dot product's distance of them; its magnitude field `S̄` lies between `S` and
`S + k (S 2^-49 + 2^-1071)`; its error field `E` is at least `γ_k S + k 2^-1074` and at most the
bound of `budget_close`; and each end lies within `2 E + (|L| + 2 E) 2^-51 + 2^-1074` of its exact
end. -/
theorem entry_facts {A lo hi : Array Float} {m k p i j : ℕ} (hV : ValidProd A lo hi m k p)
    (hix : i < m) (hj : j < p) (hk : k ≤ 2 ^ 29)
    (hs : (entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0) :
    let x := entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)
    let S := magSum (row A k i) (colArr lo j p k) (colArr hi j p k) k
    let L := lowSum (row A k i) (colArr lo j p k) (colArr hi j p k) k
    let U := highSum (row A k i) (colArr lo j p k) (colArr hi j p k) k
    let γ := (k : ℝ) / (2 ^ 53 - k)
    let mg := value x.mag.toBits
    let er := value x.err.toBits
    value x.lo.toBits ≤ L ∧ U ≤ value x.hi.toBits ∧
      |value x.lo.toBits - L| ≤ 2 * γ * S * (1 + 1 / 2 ^ 18) + S / 2 ^ 50 + (k + 1) / 2 ^ 1071 ∧
      |value x.hi.toBits - U| ≤ 2 * γ * S * (1 + 1 / 2 ^ 18) + S / 2 ^ 50 + (k + 1) / 2 ^ 1071 ∧
      S ≤ mg ∧ mg ≤ S + k * (S / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      γ * S + k / 2 ^ 1074 ≤ er ∧
      er ≤ (γ * mg + k / 2 ^ 1074) * (1 + 1 / 2 ^ 49) + mg / 2 ^ 1072 + 1 / 2 ^ 1071 ∧
      |value x.lo.toBits - L| ≤ 2 * er + (|L| + 2 * er) / 2 ^ 51 + 1 / 2 ^ 1074 ∧
      |value x.hi.toBits - U| ≤ 2 * er + (|U| + 2 * er) / 2 ^ 51 + 1 / 2 ^ 1074 := by
  intro x S L U γ mg er
  have hVe := valid_entry hV hix hj
  have hk64 : (row A k i).size < 2 ^ 64 := by
    rw [row_size]; exact lt_of_le_of_lt hk (by norm_num)
  have s1 : (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0 := by
    rw [← entryCore_status]; exact hs
  obtain ⟨el, eh⟩ := entryCore_ends (row A k i) (colArr lo j p k) (colArr hi j p k)
  obtain ⟨-, -, b1, b2⟩ := dotCore_ends hVe hk64 s1
  obtain ⟨d1, d2⟩ := dotCore_near (by rw [row_size]; exact hk) hVe s1
  rw [row_size] at b1 b2 d1 d2
  have xl : value x.lo.toBits = value (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).lo.toBits := by
    rw [show x.lo = _ from el]
  have xh : value x.hi.toBits = value (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).hi.toBits := by
    rw [show x.hi = _ from eh]
  rw [xl, xh]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    have hz := entryCore_zero (w := row A 0 i) (lo := colArr lo j p 0) (hi := colArr hi j p 0)
      (by rw [row_size])
    have hd : dotCore (row A 0 i) (colArr lo j p 0) (colArr hi j p 0) = ⟨0, 0.0, 0.0⟩ := by
      rcases dotCore_cases hk64 s1 with ⟨-, he0⟩ | ⟨hpos, -⟩
      · exact he0
      · rw [row_size] at hpos; omega
    simp only [x, S, L, U, mg, er, γ, hz, hd, magSum, lowSum, highSum, Finset.range_zero,
      Finset.sum_empty, zero_lit_value.2, Nat.cast_zero]
    norm_num
  -- `1 ≤ k`
  have hk52 : (row A k i).size < 2 ^ 52 := by rw [row_size]; omega
  rcases dotCore_cases hk64 s1 with ⟨hz, -⟩ | ⟨-, hn, hms, hml, hes, hl, hh, he⟩
  · rw [row_size] at hz; omega
  obtain ⟨em, ee⟩ := entryCore_bounds hk64 (by rw [row_size]; exact hpos) hs
  have hf : ∀ t < (row A k i).size, Finite (row A k i)[t]!.toBits ∧
      Finite (colArr lo j p k)[t]!.toBits ∧ Finite (colArr hi j p k)[t]!.toBits :=
    fun t ht => ⟨(hVe.2.2 t ht).1, (hVe.2.2 t ht).2.1, (hVe.2.2 t ht).2.2.1⟩
  obtain ⟨fm, hSm⟩ := magBound_ge hk64 (fun t ht => ⟨(hf t ht).2.1, (hf t ht).2.2⟩) hms
  rw [row_size] at hSm
  have hmg : mg = value (magBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value.toBits := by
    simp only [mg, x, em]
  have her : er = value (errBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value.toBits := by
    simp only [er, x, ee]
  have hm21 := hml fm
  have hS0 : 0 ≤ S := magSum_nonneg _ _ _ k
  obtain ⟨-, -, dm⟩ := magBound_close (by rw [row_size]; exact hk) hf
    (by rw [row_size]; exact hSm.trans hm21)
  rw [row_size] at dm
  have hnt : ((row A k i).size.toUInt64).toNat = k := by rw [toNat_toUInt64 hk64, row_size]
  obtain ⟨-, be⟩ := budget_ge (by rw [hnt]; omega) (hS0.trans hSm) hes
  obtain ⟨-, -, bc⟩ := budget_close (n := (row A k i).size.toUInt64)
    (m := (magBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value) (by rw [hnt]; omega)
    (by rw [hnt]; exact hk) fm (hS0.trans hSm) hm21
  rw [hnt] at be bc
  have hkr : (k : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hk
  have hγ0 : 0 ≤ γ := gamma_nonneg hkr (Nat.cast_nonneg k)
  have hγS := mul_le_mul_of_nonneg_left hSm hγ0
  obtain ⟨-, -, cl⟩ := errBound_covers false hVe hk52 hms hm21 hes
  obtain ⟨-, -, ch⟩ := errBound_covers true hVe hk52 hms hm21 hes
  rw [row_size, selSum_false] at cl
  rw [row_size, selSum_true] at ch
  have hE0 : 0 ≤ value (errBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value.toBits :=
    (abs_nonneg _).trans cl
  unfold lowEnd at hl
  unfold highEnd at hh
  have n1 := outSub_near hl
  have n2 := outAdd_near hh
  have v1 : value (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).lo.toBits =
      value (outSub false (selDot false (row A k i) (colArr lo j p k) (colArr hi j p k))
        (errBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value).value.toBits := by
    rw [he]; rfl
  have v2 : value (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).hi.toBits =
      value (outAdd true (selDot true (row A k i) (colArr lo j p k) (colArr hi j p k))
        (errBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value).value.toBits := by
    rw [he]; rfl
  refine ⟨b1, b2, d1, d2, by rw [hmg]; exact hSm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmg]; linarith [(abs_sub_le_iff.mp dm).1]
  · rw [her]
    show (k : ℝ) / (2 ^ 53 - k) * S + k / 2 ^ 1074 ≤ _
    have : (k : ℝ) / (2 ^ 53 - k) * S ≤ (k : ℝ) / (2 ^ 53 - k) *
        value (magBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value.toBits := hγS
    unfold errBound
    linarith
  · rw [her, hmg]
    unfold errBound
    exact bc
  · rw [her, v1]
    refine widen_arith ?_ n1
    have := abs_sub_le_iff.mp cl
    rw [abs_le]
    constructor <;> linarith
  · rw [her, v2]
    refine widen_arith ?_ n2
    have := abs_sub_le_iff.mp ch
    rw [abs_le]
    constructor <;> linarith

/-- An entry of valid input with `S ≤ 2^1021 (1 - 2^-20)` and `k ≤ 2^29` is accepted. -/
theorem entry_accepts {A lo hi : Array Float} {m k p i j : ℕ} (hV : ValidProd A lo hi m k p)
    (hix : i < m) (hj : j < p) (hk : k ≤ 2 ^ 29)
    (hm : magSum (row A k i) (colArr lo j p k) (colArr hi j p k) k ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20)) :
    (entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0 := by
  rw [entryCore_status]
  exact dotCore_accepts (by rw [row_size]; exact hk) (valid_entry hV hix hj) (by rw [row_size]; exact hm)

/-- An accepted entry has `S ≤ 2^1021`. -/
theorem entry_mag {A lo hi : Array Float} {m k p i j : ℕ} (hV : ValidProd A lo hi m k p)
    (hix : i < m) (hj : j < p)
    (hs : (entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0) :
    magSum (row A k i) (colArr lo j p k) (colArr hi j p k) k ≤ 2 ^ 1021 := by
  have hk64 : (row A k i).size < 2 ^ 64 := by rw [row_size]; exact lt_trans hV.2.1 (by norm_num)
  rw [entryCore_status] at hs
  have := dotCore_mag hk64 (valid_entry hV hix hj) hs
  rwa [row_size] at this

/-! ### The entries' sums as the specification -/

theorem entry_lowSum {A lo hi : Array Float} {m k p i j : ℕ} (hix : i < m) (hj : j < p) :
    lowSum (row A k i) (colArr lo j p k) (colArr hi j p k) k =
      prodLower (mat m k A) (mat k p lo) (mat k p hi) ⟨i, hix⟩ ⟨j, hj⟩ := by
  rw [prodLower_apply, ← vec_row hix, ← vec_col hj, ← vec_col hj]
  have := lowerEnd_eq (row A k i) (colArr lo j p k) (colArr hi j p k)
  rw [row_size] at this
  exact this.symm

theorem entry_highSum {A lo hi : Array Float} {m k p i j : ℕ} (hix : i < m) (hj : j < p) :
    highSum (row A k i) (colArr lo j p k) (colArr hi j p k) k =
      prodUpper (mat m k A) (mat k p lo) (mat k p hi) ⟨i, hix⟩ ⟨j, hj⟩ := by
  rw [prodUpper_apply, ← vec_row hix, ← vec_col hj, ← vec_col hj]
  have := upperEnd_eq (row A k i) (colArr lo j p k) (colArr hi j p k)
  rw [row_size] at this
  exact this.symm

theorem entry_magSum {A lo hi : Array Float} {m k p i j : ℕ} (hix : i < m) (hj : j < p) :
    magSum (row A k i) (colArr lo j p k) (colArr hi j p k) k =
      magnitude (mat m k A ⟨i, hix⟩) ((mat k p lo)ᵀ ⟨j, hj⟩) ((mat k p hi)ᵀ ⟨j, hj⟩) := by
  rw [← vec_row hix, ← vec_col hj, ← vec_col hj]
  have := magnitude_eq (row A k i) (colArr lo j p k) (colArr hi j p k)
  rw [row_size] at this
  exact this.symm

/-! ### The product -/

theorem idx_lt {i j m p : ℕ} (hi : i < m) (hj : j < p) : i * p + j < m * p :=
  calc i * p + j < i * p + p := by omega
    _ = (i + 1) * p := by ring
    _ ≤ m * p := Nat.mul_le_mul_right _ hi

theorem validProd_of {A lo hi : Array Float} {m k p : UInt64}
    (h : (intervalMatMul A lo hi m k p).status ≠ 3) : validProd A lo hi m k p = true := by
  by_contra hv
  exact h ((intervalMatMul_status A lo hi m k p).2.1.mpr (by simpa using hv))

/-- The accepted result as the entries. -/
theorem accepted_entries {A lo hi : Array Float} {m k p : UInt64} (hA : A.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (h : (intervalMatMul A lo hi m k p).status = 0) :
    ValidProd A lo hi m.toNat k.toNat p.toNat ∧ ∀ i < m.toNat, ∀ j < p.toNat,
      let x := entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat) (colArr hi j p.toNat k.toNat)
      x.status = 0 ∧ (intervalMatMul A lo hi m k p).lo[i * p.toNat + j]! = x.lo ∧
        (intervalMatMul A lo hi m k p).hi[i * p.toNat + j]! = x.hi ∧
        (intervalMatMul A lo hi m k p).mag[i * p.toNat + j]! = x.mag ∧
        (intervalMatMul A lo hi m k p).err[i * p.toNat + j]! = x.err := by
  have hv := validProd_of (A := A) (lo := lo) (hi := hi) (m := m) (k := k) (p := p) (by rw [h]; decide)
  have hV := (validProd_iff hA hl hh).mp hv
  have hmp := mul_toNat hV.1 hV.2.2.1
  have hr : intervalMatMul A lo hi m k p = collectMat (entries A lo hi m k p) (m * p) := by
    rw [intervalMatMul_eq, ite_eq_left hv]
  rw [hr] at h ⊢
  obtain ⟨hacc, -, hshape, -⟩ := collectMat_spec (entries A lo hi m k p) (m * p)
  have hall := hacc.mp h
  obtain ⟨-, -, -, -, hget⟩ := hshape h
  rw [hmp] at hall hget
  refine ⟨hV, fun i hix j hj => ?_⟩
  have hidx := idx_lt hix hj
  obtain ⟨g1, g2, g3, g4⟩ := hget _ hidx
  have hs := hall _ hidx
  rw [entries_get hV hix hj] at g1 g2 g3 g4 hs
  exact ⟨hs, g1, g2, g3, g4⟩

/-- **The entries of an accepted product.**  For `k ≤ 2^29`, every entry `(i, j)` of an accepted
result has ends at or beyond the exact ends `(M⁺ L + M⁻ U)ᵢⱼ` and `(M⁺ U + M⁻ L)ᵢⱼ` and within
the error-inflated dot product's distance of them; a magnitude field between `Sᵢⱼ` and
`Sᵢⱼ + k (Sᵢⱼ 2^-49 + 2^-1071)`; an error field at least `γ_k Sᵢⱼ + k 2^-1074` and at most the
bound of `budget_close`; and ends within `2 Eᵢⱼ + (|exact end| + 2 Eᵢⱼ) 2^-51 + 2^-1074` of the
exact ends. -/
theorem intervalMatMul_entries {A lo hi : Array Float} {m k p : UInt64} (hA : A.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (hk : k.toNat ≤ 2 ^ 29)
    (h : (intervalMatMul A lo hi m k p).status = 0) (i : Fin m.toNat) (j : Fin p.toNat) :
    let r := intervalMatMul A lo hi m k p
    let M := mat m.toNat k.toNat A
    let L := mat k.toNat p.toNat lo
    let U := mat k.toNat p.toNat hi
    let S := magnitude (M i) (Lᵀ j) (Uᵀ j)
    let γ := (k.toNat : ℝ) / (2 ^ 53 - k.toNat)
    let lo' := mat m.toNat p.toNat r.lo i j
    let hi' := mat m.toNat p.toNat r.hi i j
    let mg := mat m.toNat p.toNat r.mag i j
    let er := mat m.toNat p.toNat r.err i j
    lo' ≤ prodLower M L U i j ∧ prodUpper M L U i j ≤ hi' ∧
      |lo' - prodLower M L U i j| ≤
        2 * γ * S * (1 + 1 / 2 ^ 18) + S / 2 ^ 50 + (k.toNat + 1) / 2 ^ 1071 ∧
      |hi' - prodUpper M L U i j| ≤
        2 * γ * S * (1 + 1 / 2 ^ 18) + S / 2 ^ 50 + (k.toNat + 1) / 2 ^ 1071 ∧
      S ≤ mg ∧ mg ≤ S + k.toNat * (S / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      γ * S + k.toNat / 2 ^ 1074 ≤ er ∧
      er ≤ (γ * mg + k.toNat / 2 ^ 1074) * (1 + 1 / 2 ^ 49) + mg / 2 ^ 1072 + 1 / 2 ^ 1071 ∧
      |lo' - prodLower M L U i j| ≤
        2 * er + (|prodLower M L U i j| + 2 * er) / 2 ^ 51 + 1 / 2 ^ 1074 ∧
      |hi' - prodUpper M L U i j| ≤
        2 * er + (|prodUpper M L U i j| + 2 * er) / 2 ^ 51 + 1 / 2 ^ 1074 := by
  intro r M L U S γ lo' hi' mg er
  obtain ⟨hV, hent⟩ := accepted_entries hA hl hh h
  obtain ⟨hs, g1, g2, g3, g4⟩ := hent i i.isLt j j.isLt
  have F := entry_facts hV i.isLt j.isLt hk hs
  rw [entry_lowSum i.isLt j.isLt, entry_highSum i.isLt j.isLt, entry_magSum i.isLt j.isLt] at F
  have e1 : lo' = value (entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat)).lo.toBits := by
    show value r.lo[i.val * p.toNat + j.val]!.toBits = _
    rw [g1]
  have e2 : hi' = value (entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat)).hi.toBits := by
    show value r.hi[i.val * p.toNat + j.val]!.toBits = _
    rw [g2]
  have e3 : mg = value (entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat)).mag.toBits := by
    show value r.mag[i.val * p.toNat + j.val]!.toBits = _
    rw [g3]
  have e4 : er = value (entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat)).err.toBits := by
    show value r.err[i.val * p.toNat + j.val]!.toBits = _
    rw [g4]
  rw [e1, e2, e3, e4]
  exact F

/-- **Acceptance.**  Valid input whose entries all have `Sᵢⱼ ≤ 2^1021 (1 - 2^-20)`, with
`k ≤ 2^29` when `p > 0`, is accepted. -/
theorem intervalMatMul_accepts {A lo hi : Array Float} {m k p : UInt64}
    (hk : 0 < p.toNat → k.toNat ≤ 2 ^ 29) (hV : ValidProd A lo hi m.toNat k.toNat p.toNat)
    (hm : ∀ (i : Fin m.toNat) (j : Fin p.toNat),
      magnitude (mat m.toNat k.toNat A i) ((mat k.toNat p.toNat lo)ᵀ j) ((mat k.toNat p.toNat hi)ᵀ j) ≤
        2 ^ 1021 * (1 - 1 / 2 ^ 20)) :
    (intervalMatMul A lo hi m k p).status = 0 := by
  obtain ⟨hm32, hk32, hp32, hAs, hls, hhs, -⟩ := id hV
  have hA : A.size < 2 ^ 64 := by rw [hAs]; nlinarith
  have hl : lo.size < 2 ^ 64 := by rw [hls]; nlinarith
  have hh : hi.size < 2 ^ 64 := by rw [hhs]; nlinarith
  have hv : validProd A lo hi m k p = true := (validProd_iff hA hl hh).mpr hV
  rw [intervalMatMul_eq, ite_eq_left hv]
  refine (collectMat_spec _ _).1.mpr fun e he => ?_
  rw [mul_toNat hm32 hp32] at he
  obtain ⟨hix, hj, hee⟩ := index_split he
  rw [hee, entries_get hV hix hj]
  have := hm ⟨_, hix⟩ ⟨_, hj⟩
  rw [← entry_magSum hix hj] at this
  exact entry_accepts hV hix hj (hk (by omega)) this

/-- **Rejection above the premise of `dot_bound`.**  Valid input with an entry of `Sᵢⱼ > 2^1021`
has status 1. -/
theorem intervalMatMul_rejects {A lo hi : Array Float} {m k p : UInt64} (hA : A.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (hV : ValidProd A lo hi m.toNat k.toNat p.toNat)
    (hm : ∃ (i : Fin m.toNat) (j : Fin p.toNat), 2 ^ 1021 <
      magnitude (mat m.toNat k.toNat A i) ((mat k.toNat p.toNat lo)ᵀ j) ((mat k.toNat p.toNat hi)ᵀ j)) :
    (intervalMatMul A lo hi m k p).status = 1 := by
  rcases (intervalMatMul_status A lo hi m k p).1 with h0 | h1 | h3
  · obtain ⟨i, j, hgt⟩ := hm
    obtain ⟨-, hent⟩ := accepted_entries hA hl hh h0
    have hs := (hent i i.isLt j j.isLt).1
    have := entry_mag hV i.isLt j.isLt hs
    rw [entry_magSum i.isLt j.isLt] at this
    exact absurd this (not_le.mpr hgt)
  · exact h1
  · have := (intervalMatMul_status A lo hi m k p).2.1.mp h3
    rw [(validProd_iff hA hl hh).mpr hV] at this
    exact absurd this (by decide)

/-! ### The ordered sums and the error matrix -/

/-- The specification's left-to-right sum of an entry is the error-inflated dot product's `selDot`
on the row and the columns. -/
theorem rowColSum_eq (up : Bool) (A lo hi : Array Float) {k p i j : ℕ} (hk : k < 2 ^ 64) :
    rowColSum up A lo hi k p i j = selDot up (row A k i) (colArr lo j p k) (colArr hi j p k) := by
  have h1 : selDot up (row A k i) (colArr lo j p k) (colArr hi j p k) =
      (List.range (row A k i).size.toUInt64.toNat).foldl
        (fun acc t => acc + (row A k i)[t]! *
          selEnd up (row A k i)[t]! (colArr lo j p k)[t]! (colArr hi j p k)[t]!) 0.0 :=
    Library.Numerics.Reductions.Binary64.loop_toNat _ _
      (fun t acc => acc + (row A k i)[t]! *
        selEnd up (row A k i)[t]! (colArr lo j p k)[t]! (colArr hi j p k)[t]!)
  rw [h1, row_size, toNat_toUInt64 hk]
  unfold rowColSum
  refine List.foldl_ext _ _ _ fun acc t ht => ?_
  have ht' := List.mem_range.mp ht
  rw [row, rowArr_get A _ ht', colArr_get lo ht', colArr_get hi ht']
  rfl

/-- **The sums and the error bound of one accepted entry.**  The two sums rounded to nearest are
finite and within the entry's error bound `E` of the exact ends; `E` is at least
`γ_k S̄ + k 2^-1074` for the entry's magnitude bound `S̄`; and the ends are the sums moved by `E`,
each rounded outward once. -/
theorem entry_sums {A lo hi : Array Float} {m k p i j : ℕ} (hV : ValidProd A lo hi m k p)
    (hix : i < m) (hj : j < p) (hk : k ≤ 2 ^ 29)
    (hs : (entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0) :
    let x := entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)
    let sl := value (selDot false (row A k i) (colArr lo j p k) (colArr hi j p k)).toBits
    let sh := value (selDot true (row A k i) (colArr lo j p k) (colArr hi j p k)).toBits
    let L := lowSum (row A k i) (colArr lo j p k) (colArr hi j p k) k
    let U := highSum (row A k i) (colArr lo j p k) (colArr hi j p k) k
    let mg := value x.mag.toBits
    let er := value x.err.toBits
    Finite (selDot false (row A k i) (colArr lo j p k) (colArr hi j p k)).toBits ∧
      Finite (selDot true (row A k i) (colArr lo j p k) (colArr hi j p k)).toBits ∧
      (k : ℝ) / (2 ^ 53 - k) * mg + k / 2 ^ 1074 ≤ er ∧
      |sl - L| ≤ er ∧ |sh - U| ≤ er ∧
      value x.lo.toBits ≤ sl - er ∧ sl - er - value x.lo.toBits ≤ |sl - er| / 2 ^ 51 + 1 / 2 ^ 1074 ∧
      sh + er ≤ value x.hi.toBits ∧
      value x.hi.toBits - (sh + er) ≤ |sh + er| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  intro x sl sh L U mg er
  have hVe := valid_entry hV hix hj
  have hk64 : (row A k i).size < 2 ^ 64 := by
    rw [row_size]; exact lt_of_le_of_lt hk (by norm_num)
  have s1 : (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0 := by
    rw [← entryCore_status]; exact hs
  obtain ⟨el, eh⟩ := entryCore_ends (row A k i) (colArr lo j p k) (colArr hi j p k)
  have xl : value x.lo.toBits =
      value (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).lo.toBits := by
    rw [show x.lo = _ from el]
  have xh : value x.hi.toBits =
      value (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).hi.toBits := by
    rw [show x.hi = _ from eh]
  rw [xl, xh]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    have hz := entryCore_zero (w := row A 0 i) (lo := colArr lo j p 0) (hi := colArr hi j p 0)
      (by rw [row_size])
    have hd : dotCore (row A 0 i) (colArr lo j p 0) (colArr hi j p 0) = ⟨0, 0.0, 0.0⟩ := by
      rcases dotCore_cases hk64 s1 with ⟨-, he0⟩ | ⟨hp, -⟩
      · exact he0
      · rw [row_size] at hp; omega
    have z1 : selDot false (row A 0 i) (colArr lo j p 0) (colArr hi j p 0) = 0.0 := by
      rw [← rowColSum_eq false A lo hi (by norm_num)]; rfl
    have z2 : selDot true (row A 0 i) (colArr lo j p 0) (colArr hi j p 0) = 0.0 := by
      rw [← rowColSum_eq true A lo hi (by norm_num)]; rfl
    simp only [sl, sh, L, U, mg, er, x, hz, hd, z1, z2, lowSum, highSum, Finset.range_zero,
      Finset.sum_empty, zero_lit_value.2, Nat.cast_zero]
    refine ⟨zero_lit_value.1, zero_lit_value.1, ?_⟩
    norm_num
  have hk52 : (row A k i).size < 2 ^ 52 := by rw [row_size]; omega
  rcases dotCore_cases hk64 s1 with ⟨hz, -⟩ | ⟨-, hn, hms, hml, hes, hl, hh, he⟩
  · rw [row_size] at hz; omega
  obtain ⟨em, ee⟩ := entryCore_bounds hk64 (by rw [row_size]; exact hpos) hs
  obtain ⟨fm, hSm⟩ := magBound_ge hk64
    (fun t ht => ⟨(hVe.2.2 t ht).2.1, (hVe.2.2 t ht).2.2.1⟩) hms
  have hS0 := magSum_nonneg (row A k i) (colArr lo j p k) (colArr hi j p k) (row A k i).size
  have hnt : ((row A k i).size.toUInt64).toNat = k := by rw [toNat_toUInt64 hk64, row_size]
  obtain ⟨-, be⟩ := budget_ge (by rw [hnt]; omega) (hS0.trans hSm) hes
  rw [hnt] at be
  obtain ⟨f1, -, cl⟩ := errBound_covers false hVe hk52 (hms) (hml fm) hes
  obtain ⟨f2, -, ch⟩ := errBound_covers true hVe hk52 hms (hml fm) hes
  rw [row_size, selSum_false] at cl
  rw [row_size, selSum_true] at ch
  have hmg : mg = value (magBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value.toBits := by
    simp only [mg, x, em]
  have her : er = value (errBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value.toBits := by
    simp only [er, x, ee]
  unfold lowEnd at hl
  unfold highEnd at hh
  obtain ⟨-, -, sl'⟩ := outSub_accepted hl
  obtain ⟨-, bl⟩ := lower sl'
  obtain ⟨-, -, sh'⟩ := outAdd_accepted hh
  obtain ⟨-, bh⟩ := upper sh'
  have n1 := outSub_near hl
  have n2 := outAdd_near hh
  have v1 : value (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).lo.toBits =
      value (outSub false (selDot false (row A k i) (colArr lo j p k) (colArr hi j p k))
        (errBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value).value.toBits := by
    rw [he]; rfl
  have v2 : value (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).hi.toBits =
      value (outAdd true (selDot true (row A k i) (colArr lo j p k) (colArr hi j p k))
        (errBound (row A k i) (colArr lo j p k) (colArr hi j p k)).value).value.toBits := by
    rw [he]; rfl
  rw [v1, v2, her, hmg]
  refine ⟨f1, f2, by unfold errBound; exact be, cl, ch, bl, ?_, bh, ?_⟩
  · have := (abs_sub_le_iff.mp n1).2
    linarith
  · have := (abs_sub_le_iff.mp n2).1
    linarith

/-- **The ordered sums and the error matrix of an accepted product.**  For `k ≤ 2^29`, every entry
`(i, j)` of an accepted result has error word `Eᵢⱼ ≥ γ_k S̄ᵢⱼ + k 2^-1074` for its magnitude word
`S̄ᵢⱼ`; the specification's left-to-right sums `rowColSum`, rounded to nearest, are finite and
within `Eᵢⱼ` of the exact ends; and the ends are those sums moved by `Eᵢⱼ`, each rounded outward
once. -/
theorem intervalMatMul_sums {A lo hi : Array Float} {m k p : UInt64} (hA : A.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (hk : k.toNat ≤ 2 ^ 29)
    (h : (intervalMatMul A lo hi m k p).status = 0) (i : Fin m.toNat) (j : Fin p.toNat) :
    let r := intervalMatMul A lo hi m k p
    let M := mat m.toNat k.toNat A
    let L := mat k.toNat p.toNat lo
    let U := mat k.toNat p.toNat hi
    let γ := (k.toNat : ℝ) / (2 ^ 53 - k.toNat)
    let sl := rowColSum false A lo hi k.toNat p.toNat i j
    let sh := rowColSum true A lo hi k.toNat p.toNat i j
    let lo' := mat m.toNat p.toNat r.lo i j
    let hi' := mat m.toNat p.toNat r.hi i j
    let mg := mat m.toNat p.toNat r.mag i j
    let er := mat m.toNat p.toNat r.err i j
    Finite sl.toBits ∧ Finite sh.toBits ∧ γ * mg + k.toNat / 2 ^ 1074 ≤ er ∧
      |value sl.toBits - prodLower M L U i j| ≤ er ∧ |value sh.toBits - prodUpper M L U i j| ≤ er ∧
      lo' ≤ value sl.toBits - er ∧
      value sl.toBits - er - lo' ≤ |value sl.toBits - er| / 2 ^ 51 + 1 / 2 ^ 1074 ∧
      value sh.toBits + er ≤ hi' ∧
      hi' - (value sh.toBits + er) ≤ |value sh.toBits + er| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  intro r M L U γ sl sh lo' hi' mg er
  obtain ⟨hV, hent⟩ := accepted_entries hA hl hh h
  obtain ⟨hs, g1, g2, g3, g4⟩ := hent i i.isLt j j.isLt
  have F := entry_sums hV i.isLt j.isLt hk hs
  rw [entry_lowSum i.isLt j.isLt, entry_highSum i.isLt j.isLt] at F
  have k64 : k.toNat < 2 ^ 64 := k.toNat_lt
  have e0 : sl = selDot false (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat) := rowColSum_eq false A lo hi k64
  have e0' : sh = selDot true (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat) := rowColSum_eq true A lo hi k64
  have e1 : lo' = value (entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat)).lo.toBits := by
    show value r.lo[i.val * p.toNat + j.val]!.toBits = _
    rw [g1]
  have e2 : hi' = value (entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat)).hi.toBits := by
    show value r.hi[i.val * p.toNat + j.val]!.toBits = _
    rw [g2]
  have e3 : mg = value (entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat)).mag.toBits := by
    show value r.mag[i.val * p.toNat + j.val]!.toBits = _
    rw [g3]
  have e4 : er = value (entryCore (row A k.toNat i) (colArr lo j p.toNat k.toNat)
      (colArr hi j p.toNat k.toNat)).err.toBits := by
    show value r.err[i.val * p.toNat + j.val]!.toBits = _
    rw [g4]
  rw [e0, e0', e1, e2, e3, e4]
  exact F

/-- **No inner terms.**  Valid input with `k = 0` is accepted, and every word of its four arrays has
the value 0. -/
theorem intervalMatMul_zero {A lo hi : Array Float} {m k p : UInt64}
    (hV : ValidProd A lo hi m.toNat k.toNat p.toNat) (hk : k.toNat = 0) :
    (intervalMatMul A lo hi m k p).status = 0 ∧ ∀ e < m.toNat * p.toNat,
      value (intervalMatMul A lo hi m k p).lo[e]!.toBits = 0 ∧
        value (intervalMatMul A lo hi m k p).hi[e]!.toBits = 0 ∧
        value (intervalMatMul A lo hi m k p).mag[e]!.toBits = 0 ∧
        value (intervalMatMul A lo hi m k p).err[e]!.toBits = 0 := by
  obtain ⟨hm32, hk32, hp32, hAs, hls, hhs, -⟩ := id hV
  have hA : A.size < 2 ^ 64 := by rw [hAs]; nlinarith
  have hl : lo.size < 2 ^ 64 := by rw [hls]; nlinarith
  have hh : hi.size < 2 ^ 64 := by rw [hhs]; nlinarith
  have h0 : (intervalMatMul A lo hi m k p).status = 0 :=
    intervalMatMul_accepts (fun _ => by omega) hV fun i j => by
      have : magnitude (mat m.toNat k.toNat A i) ((mat k.toNat p.toNat lo)ᵀ j)
          ((mat k.toNat p.toNat hi)ᵀ j) = 0 := by
        unfold magnitude
        rw [Finset.sum_eq_zero]
        intro t _
        exact absurd t.isLt (by omega)
      rw [this]
      norm_num
  refine ⟨h0, fun e he => ?_⟩
  obtain ⟨-, hent⟩ := accepted_entries hA hl hh h0
  obtain ⟨hix, hj, hee⟩ := index_split he
  obtain ⟨-, g1, g2, g3, g4⟩ := hent _ hix _ hj
  have hz := entryCore_zero (w := row A k.toNat (e / p.toNat))
    (lo := colArr lo (e % p.toNat) p.toNat k.toNat) (hi := colArr hi (e % p.toNat) p.toNat k.toNat)
    (by rw [row_size, hk])
  rw [hee, g1, g2, g3, g4, hz]
  exact ⟨zero_lit_value.2, zero_lit_value.2, zero_lit_value.2, zero_lit_value.2⟩

/-- **The words of an accepted entry.**  For `1 ≤ k`, its lower end is the library's `outSub`
rounding downward the lower sum minus its error word, and its upper end the library's `outAdd`
rounding upward the upper sum plus its error word. -/
theorem entry_words {A lo hi : Array Float} {k p i j : ℕ} (hk64 : k < 2 ^ 64) (hpos : 0 < k)
    (hs : (entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0) :
    let x := entryCore (row A k i) (colArr lo j p k) (colArr hi j p k)
    x.lo = (outSub false (selDot false (row A k i) (colArr lo j p k) (colArr hi j p k)) x.err).value ∧
      x.hi = (outAdd true (selDot true (row A k i) (colArr lo j p k) (colArr hi j p k)) x.err).value := by
  intro x
  have hw : (row A k i).size < 2 ^ 64 := by rw [row_size]; exact hk64
  have s1 : (dotCore (row A k i) (colArr lo j p k) (colArr hi j p k)).status = 0 := by
    rw [← entryCore_status]; exact hs
  obtain ⟨el, eh⟩ := entryCore_ends (row A k i) (colArr lo j p k) (colArr hi j p k)
  obtain ⟨-, ee⟩ := entryCore_bounds hw (by rw [row_size]; exact hpos) hs
  rcases dotCore_cases hw s1 with ⟨hz, -⟩ | ⟨-, -, -, -, -, -, -, he⟩
  · rw [row_size] at hz; omega
  show (entryCore _ _ _).lo = _ ∧ (entryCore _ _ _).hi = _
  rw [el, eh, ee, he]
  exact ⟨rfl, rfl⟩

/-- **The words of an accepted product.**  For `1 ≤ k`, entry `(i, j)` of an accepted result has
the lower end `outSub false (rowColSum false …) Eᵢⱼ` and the upper end
`outAdd true (rowColSum true …) Eᵢⱼ`, with the library's checked operations and the error word of
the result. -/
theorem intervalMatMul_words {A lo hi : Array Float} {m k p : UInt64} (hA : A.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (hpos : 0 < k.toNat)
    (h : (intervalMatMul A lo hi m k p).status = 0) (i : Fin m.toNat) (j : Fin p.toNat) :
    let r := intervalMatMul A lo hi m k p
    r.lo[i.val * p.toNat + j.val]! = (outSub false (rowColSum false A lo hi k.toNat p.toNat i j)
        r.err[i.val * p.toNat + j.val]!).value ∧
      r.hi[i.val * p.toNat + j.val]! = (outAdd true (rowColSum true A lo hi k.toNat p.toNat i j)
        r.err[i.val * p.toNat + j.val]!).value := by
  intro r
  obtain ⟨-, hent⟩ := accepted_entries hA hl hh h
  obtain ⟨hs, g1, g2, -, g4⟩ := hent i i.isLt j j.isLt
  obtain ⟨w1, w2⟩ := entry_words k.toNat_lt hpos hs
  show (intervalMatMul A lo hi m k p).lo[_]! = _ ∧ (intervalMatMul A lo hi m k p).hi[_]! = _
  rw [g1, g2, g4, rowColSum_eq false A lo hi k.toNat_lt, rowColSum_eq true A lo hi k.toNat_lt]
  exact ⟨w1, w2⟩

end Library.Numerics.LinearAlgebra.Inflated.MatMul
