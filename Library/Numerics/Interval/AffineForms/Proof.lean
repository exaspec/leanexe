module

public import Library.Numerics.Interval.AffineForms.Checks
public import Library.Numerics.Interval.AffineForms.RealProof

@[expose] public section

/-!
The soundness, distance, and acceptance of `formAffine`.  The theorems of the interval affine maps
place the exact centers and coefficients in the accepted intervals `C` and `G` within the maps'
distances (`center_facts`, `coef_facts`); the floats `mid` of these intervals lie in them, the
bounds of the offsets exceed their distances from the exact values (`offset_sound`), and row `j` of
the residual map sums `|Wⱼₖ| rₖ`, the center's bound, and the coefficients' bounds times the
half-widths (`residual_sum`).  The interval matrix-vector map rounds this sum upward, and
`represents_affine` turns the three facts into the relation of the result.
-/

namespace Library.Numerics.Interval.AffineForms

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### The arrays of the program -/

theorem mids_size (I : IntervalVec) (k : UInt64) : (mids I k).size = k.toNat :=
  LeanExe.Dialect.build_size _ _

theorem mids_get {I : IntervalVec} {k : UInt64} {e : ℕ} (he : e < k.toNat) :
    (mids I k)[e]! = mid I.lo[e]! I.hi[e]! := by
  unfold mids
  rw [LeanExe.Dialect.build_get he, ofNat_toNat (he.trans k.toNat_lt)]

theorem offsets_get {I : IntervalVec} {x : Array Float} {k : UInt64} {e : ℕ} (he : e < k.toNat) :
    (offsets I x k)[e]! = offset I.lo[e]! I.hi[e]! x[e]! := by
  unfold offsets
  rw [LeanExe.Dialect.build_get he, ofNat_toNat (he.trans k.toNat_lt)]

theorem allAccepted_iff {D : Array Interval} {k : UInt64} :
    allAccepted D k = true ↔ ∀ e < k.toNat, D[e]!.status = 0 := by
  unfold allAccepted
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall₂_congr fun e he => ?_
  rw [ofNat_toNat (he.trans k.toNat_lt), beq_iff_eq]

theorem zeros_size (k : UInt64) : (zeros k).size = k.toNat := LeanExe.Dialect.build_size _ _

theorem zeros_get {k : UInt64} {e : ℕ} (he : e < k.toNat) : (zeros k)[e]! = 0.0 := by
  unfold zeros
  rw [LeanExe.Dialect.build_get he]

theorem vec_zeros (k : UInt64) : vec k.toNat (zeros k) = 0 := by
  funext j
  simp only [vec, zeros_get j.isLt, zero_lit_value.2, Pi.zero_apply]

theorem zeros_finite {k : UInt64} : ∀ e < k.toNat, Finite (zeros k)[e]!.toBits := fun e he => by
  rw [zeros_get he]; exact zero_lit_value.1

/-! ### The shape of the result -/

/-- The result of `formAffineOf` is accepted with the centers `mids C m`, the coefficients
`mids G (p m)`, and the upper ends of the residual map, or is status 1 with empty arrays. -/
theorem formAffineOf_cases (W r h : Array Float) (C G : IntervalVec) (m n p : UInt64) :
    let DC := offsets C (mids C m) m
    let DG := offsets G (mids G (p * m)) (p * m)
    let v := resValues r h n p
    let R := intervalMatVec (resWeights W DC DG m n p) v v m (n + 1 + p)
    (allAccepted DC m = true ∧ allAccepted DG (p * m) = true ∧ R.status = 0 ∧
        formAffineOf W r h C G m n p = ⟨0, mids C m, mids G (p * m), R.hi⟩) ∨
      formAffineOf W r h C G m n p = ⟨1, #[], #[], #[]⟩ := by
  intro DC DG v R
  unfold formAffineOf
  dsimp only
  by_cases h1 : (allAccepted DC m && allAccepted DG (p * m)) = true
  · rw [ite_eq_left h1]
    rw [Bool.and_eq_true] at h1
    by_cases h2 : (R.status == 0) = true
    · exact Or.inl ⟨h1.1, h1.2, beq_iff_eq.mp h2, by rw [ite_eq_left h2]⟩
    · exact Or.inr (by rw [ite_eq_right h2])
  · exact Or.inr (by rw [ite_eq_right h1])

/-- The result of `formAffine` on valid input whose intervals `C` and `G` are accepted. -/
theorem formAffine_eq_of {W b c g r h : Array Float} {m n p : UInt64}
    (hv : validFormAffine W b c g r h m n p = true)
    (hC : (intervalAffine W b c c m n).status = 0)
    (hG : (intervalAffineBatch W (zeros m) g g m n p).status = 0) :
    formAffine W b c g r h m n p = formAffineOf W r h (intervalAffine W b c c m n)
      (intervalAffineBatch W (zeros m) g g m n p) m n p := by
  unfold formAffine
  rw [ite_eq_left hv]
  dsimp only
  rw [ite_eq_left (by simp [hC, hG])]

/-- The statuses of `formAffine`: 0, 1, or 3, with 3 exactly for input that fails the check and
empty arrays unless 0. -/
theorem formAffine_status (W b c g r h : Array Float) (m n p : UInt64) :
    ((formAffine W b c g r h m n p).status = 0 ∨ (formAffine W b c g r h m n p).status = 1 ∨
        (formAffine W b c g r h m n p).status = 3) ∧
      ((formAffine W b c g r h m n p).status = 3 ↔ validFormAffine W b c g r h m n p = false) ∧
      ((formAffine W b c g r h m n p).status ≠ 0 →
        (formAffine W b c g r h m n p).c = #[] ∧ (formAffine W b c g r h m n p).g = #[] ∧
          (formAffine W b c g r h m n p).r = #[]) := by
  by_cases hv : validFormAffine W b c g r h m n p = true
  · have hne : (formAffine W b c g r h m n p).status = 0 ∨
        formAffine W b c g r h m n p = ⟨1, #[], #[], #[]⟩ := by
      unfold formAffine
      rw [ite_eq_left hv]
      dsimp only
      by_cases hs : ((intervalAffine W b c c m n).status == 0 &&
          (intervalAffineBatch W (zeros m) g g m n p).status == 0) = true
      · rw [ite_eq_left hs]
        rcases formAffineOf_cases W r h (intervalAffine W b c c m n)
          (intervalAffineBatch W (zeros m) g g m n p) m n p with ⟨-, -, -, e⟩ | e
        · exact Or.inl (by rw [e])
        · exact Or.inr e
      · exact Or.inr (by rw [ite_eq_right hs])
    rw [hv]
    rcases hne with h0 | e
    · rw [h0]; simp
    · rw [e]; simp
  · have e : formAffine W b c g r h m n p = ⟨3, #[], #[], #[]⟩ := by
      unfold formAffine; rw [ite_eq_right hv]
    rw [e]
    simp only [Bool.not_eq_true] at hv
    simp [hv]

/-! ### Sums over the rows of the residual and radius maps -/

theorem mulVec_range (m N : ℕ) (A v : Array Float) (j : Fin m) :
    (mat m N A *ᵥ vec N v) j =
      ∑ q ∈ Finset.range N, value A[j.val * N + q]!.toBits * value v[q]!.toBits := by
  simp only [Matrix.mulVec, dotProduct, mat, vec]
  exact Fin.sum_univ_eq_sum_range (fun q => value A[j.val * N + q]!.toBits * value v[q]!.toBits) N

theorem magnitude_range (m N : ℕ) (A v : Array Float) (j : Fin m) :
    magnitude (mat m N A j) (vec N v) (vec N v) =
      ∑ q ∈ Finset.range N, |value A[j.val * N + q]!.toBits| * |value v[q]!.toBits| := by
  simp only [magnitude, mat, vec, max_self]
  exact Fin.sum_univ_eq_sum_range
    (fun q => |value A[j.val * N + q]!.toBits| * |value v[q]!.toBits|) N

theorem sum_split (F : ℕ → ℝ) (n p : ℕ) :
    ∑ q ∈ Finset.range (n + 1 + p), F q =
      ∑ k ∈ Finset.range n, F k + F n + ∑ i ∈ Finset.range p, F (n + 1 + i) := by
  rw [Finset.sum_range_add, Finset.sum_range_succ]

/-! ### The intervals of the exact centers and coefficients -/

theorem lowerEnd_self {n : ℕ} (w z : Fin n → ℝ) : lowerEnd w z z = ∑ k, w k * z k := by
  simp only [lowerEnd, ite_self]

theorem upperEnd_self {n : ℕ} (w z : Fin n → ℝ) : upperEnd w z z = ∑ k, w k * z k := by
  simp only [upperEnd, ite_self]

theorem magnitude_self {n : ℕ} (w z : Fin n → ℝ) :
    magnitude w z z = ∑ k, |w k| * |z k| := by
  simp only [magnitude, max_self]

/-- The accepted intervals of the centers: finite ends around the exact center of each output,
each within `centerDist` of it. -/
theorem center_facts {W b c g r h : Array Float} {m n p : UInt64}
    (hV : ValidFormAffine W b c g r h m.toNat n.toNat p.toNat)
    (hC : (intervalAffine W b c c m n).status = 0) :
    let C := intervalAffine W b c c m n
    C.lo.size = m.toNat ∧ C.hi.size = m.toNat ∧ ∀ j : Fin m.toNat,
      Finite C.lo[j.val]!.toBits ∧ Finite C.hi[j.val]!.toBits ∧
      value C.lo[j.val]!.toBits ≤ centerOf W b c m.toNat n.toNat j ∧
      centerOf W b c m.toNat n.toNat j ≤ value C.hi[j.val]!.toBits ∧
      |value C.lo[j.val]!.toBits - centerOf W b c m.toNat n.toNat j| ≤
        centerDist W b c m.toNat n.toNat j ∧
      |value C.hi[j.val]!.toBits - centerOf W b c m.toNat n.toNat j| ≤
        centerDist W b c m.toNat n.toNat j := by
  intro C
  obtain ⟨hm29, hWs, hbs, -, -, hnp, hcs, -⟩ := hV
  have hn : n.toNat < 2 ^ 29 := by omega
  have hw : W.size < 2 ^ 64 := by rw [hWs]; nlinarith
  have hb : b.size < 2 ^ 64 := by omega
  have hc : c.size < 2 ^ 64 := by omega
  obtain ⟨-, s1, s2, hfin, hbox⟩ := intervalAffine_sound hw hb hc hc hC
  have hm := hbox _ ⟨le_rfl, le_rfl⟩
  refine ⟨s1, s2, fun j => ?_⟩
  have he : (mat m.toNat n.toNat W *ᵥ vec n.toNat c + vec m.toNat b) j =
      centerOf W b c m.toNat n.toNat j := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, centerOf]
  obtain ⟨dl, dh⟩ := intervalAffine_near hw hb hc hc hn hC j
  rw [affLower_apply, lowerEnd_self, magnitude_self] at dl
  rw [affUpper_apply, upperEnd_self, magnitude_self] at dh
  have hl := hm.1 j
  have hh := hm.2 j
  rw [he] at hl hh
  exact ⟨(hfin j j.isLt).1, (hfin j j.isLt).2, hl, hh, dl, dh⟩

/-- The accepted intervals of the coefficients: finite ends around the exact coefficient of each
variable `i` in each output `j`, at index `i m + j`, each within `coefDist` of it. -/
theorem coef_facts {W b c g r h : Array Float} {m n p : UInt64}
    (hV : ValidFormAffine W b c g r h m.toNat n.toNat p.toNat) (hg29 : g.size < 2 ^ 29)
    (hG : (intervalAffineBatch W (zeros m) g g m n p).status = 0) :
    let G := intervalAffineBatch W (zeros m) g g m n p
    G.lo.size = p.toNat * m.toNat ∧ G.hi.size = p.toNat * m.toNat ∧
    ∀ (j : Fin m.toNat) (i : Fin p.toNat),
      Finite G.lo[i.val * m.toNat + j.val]!.toBits ∧ Finite G.hi[i.val * m.toNat + j.val]!.toBits ∧
      value G.lo[i.val * m.toNat + j.val]!.toBits ≤ coefOf W g m.toNat n.toNat p.toNat j i ∧
      coefOf W g m.toNat n.toNat p.toNat j i ≤ value G.hi[i.val * m.toNat + j.val]!.toBits ∧
      |value G.lo[i.val * m.toNat + j.val]!.toBits - coefOf W g m.toNat n.toNat p.toNat j i| ≤
        coefDist W g m.toNat n.toNat p.toNat j i ∧
      |value G.hi[i.val * m.toNat + j.val]!.toBits - coefOf W g m.toNat n.toNat p.toNat j i| ≤
        coefDist W g m.toNat n.toNat p.toNat j i := by
  intro G
  obtain ⟨hm29, hWs, -, -, -, hnp, -⟩ := hV
  have hw : W.size < 2 ^ 64 := by rw [hWs]; nlinarith
  have hz : (zeros m).size < 2 ^ 64 := by rw [zeros_size]; omega
  obtain ⟨-, s1, s2, hfin, H⟩ := intervalAffineBatch_sound hw hz hg29 (hg29.trans (by norm_num)) hG
  refine ⟨s1, s2, fun j i => ?_⟩
  have hidx : i.val * m.toNat + j.val < p.toNat * m.toNat := by
    have := i.isLt; have := j.isLt; nlinarith
  obtain ⟨hbox, hnear⟩ := H i i.isLt
  have hm := hbox _ ⟨le_rfl, le_rfl⟩
  have he : (mat m.toNat n.toNat W *ᵥ slice n.toNat i g + vec m.toNat (zeros m)) j =
      coefOf W g m.toNat n.toNat p.toNat j i := by
    simp only [vec_zeros, add_zero, Matrix.mulVec, dotProduct, coefOf, coef, slice]
  have hl := hm.1 j
  have hh := hm.2 j
  rw [he] at hl hh
  obtain ⟨dl, dh⟩ := hnear j
  rw [affLower_apply, lowerEnd_self, magnitude_self, vec_zeros, Pi.zero_apply, abs_zero, add_zero,
    add_zero] at dl
  rw [affUpper_apply, upperEnd_self, magnitude_self, vec_zeros, Pi.zero_apply, abs_zero, add_zero,
    add_zero] at dh
  have e2 : ∑ k, mat m.toNat n.toNat W j k * slice n.toNat i g k =
      coefOf W g m.toNat n.toNat p.toNat j i := by simp only [coefOf, coef, slice]
  have e3 : ∑ k, |mat m.toNat n.toNat W j k| * |slice n.toNat i g k| =
      ∑ k, |mat m.toNat n.toNat W j k| * |coef n.toNat p.toNat g k i| := by
    simp only [coef, slice]
  rw [e2, e3] at dl dh
  simp only [slice] at hl hh dl dh
  exact ⟨(hfin _ hidx).1, (hfin _ hidx).2, hl, hh, dl, dh⟩

/-! ### The residual map -/

/-- Row `j` of the residual map at the values, through a function `φ` of each weight and value:
`Σₖ φ |Wⱼₖ| φ rₖ` plus `φ` of the bound of `DC[j]` times `φ 1` plus `φ` of the bound of
`DG[i m + j]` times `φ hᵢ` over `i`. -/
theorem residual_sum (φ : ℝ → ℝ) {W r h : Array Float} {DC DG : Array Interval} {m n p : UInt64}
    (hm : m.toNat < 2 ^ 29) (hn : n.toNat < 2 ^ 29) (hp : p.toNat < 2 ^ 29)
    (hfW : ∀ k < m.toNat * n.toNat, Finite W[k]!.toBits) (j : Fin m.toNat) :
    ∑ q ∈ Finset.range (n.toNat + 1 + p.toNat),
        φ (value (resWeights W DC DG m n p)[j.val * (n.toNat + 1 + p.toNat) + q]!.toBits) *
          φ (value (resValues r h n p)[q]!.toBits) =
      ∑ k, φ |mat m.toNat n.toNat W j k| * φ (vec n.toNat r k) +
        φ (value (bound DC[j.val]!).toBits) * φ 1 +
        ∑ i : Fin p.toNat, φ (value (bound DG[i.val * m.toNat + j.val]!).toBits) *
          φ (vec p.toNat h i) := by
  rw [sum_split]
  have hj := j.isLt
  congr 1
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.isLt
    rw [resWeights_get hm hn hp hj (by omega), resValues_get hn hp (by omega),
      ite_eq_left hk, ite_eq_left hk]
    have hidx : j.val * n.toNat + k.val < m.toNat * n.toNat := by nlinarith
    rw [(absF_value (hfW _ hidx)).2]
    rfl
  · rw [resWeights_get hm hn hp hj (by omega), resValues_get hn hp (by omega),
      ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
      one_value.2]
  · rw [← Fin.sum_univ_eq_sum_range (fun i => φ (value (resWeights W DC DG m n p)[j.val *
      (n.toNat + 1 + p.toNat) + (n.toNat + 1 + i)]!.toBits) *
        φ (value (resValues r h n p)[n.toNat + 1 + i]!.toBits))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    have h1 : ¬n.toNat + 1 + i.val < n.toNat := by omega
    have h2 : n.toNat + 1 + i.val ≠ n.toNat := by omega
    have h3 : n.toNat + 1 + i.val - n.toNat - 1 = i.val := by omega
    rw [resWeights_get hm hn hp hj (by omega), resValues_get hn hp (by omega), ite_eq_right h1,
      ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, h3]
    rfl

/-- A float `x` of `[lo, hi]`, whose ends lie within `D` of `X`, lies within `D` of `X`. -/
theorem abs_sub_le_of_mem {lo hi x X D : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) (dl : |lo - X| ≤ D)
    (dh : |hi - X| ≤ D) : |x - X| ≤ D := by
  rw [abs_le] at dl dh ⊢
  constructor <;> linarith

/-- The bound of the offset of a float of an interval whose ends lie within `D ≥ 2^-1071` of a
real `X` is at most `3 D`. -/
theorem bound_le_three {lo hi x : Float} {X D : ℝ} (hs : (offset lo hi x).status = 0)
    (h1 : value lo.toBits ≤ value x.toBits) (h2 : value x.toBits ≤ value hi.toBits)
    (dl : |value lo.toBits - X| ≤ D) (dh : |value hi.toBits - X| ≤ D) (hD : 1 / 2 ^ 1071 ≤ D) :
    value (bound (offset lo hi x)).toBits ≤ 3 * D := by
  have hb := offset_near hs h1 h2
  have hw : value hi.toBits - value lo.toBits ≤ 2 * D := by
    rw [abs_le] at dl dh; linarith
  have hw0 : 0 ≤ value hi.toBits - value lo.toBits := by linarith
  have : (value hi.toBits - value lo.toBits) * (1 / 2 ^ 51) ≤ 2 * D * (1 / 2 ^ 51) :=
    mul_le_mul_of_nonneg_right hw (by norm_num)
  nlinarith

theorem centerDist_ge (W b c : Array Float) (m n : ℕ) (j : Fin m) :
    1 / 2 ^ 1071 ≤ centerDist W b c m n j := by
  unfold centerDist
  have : (0 : ℝ) ≤ (∑ k, |mat m n W j k| * |vec n c k| + |vec m b j|) / 2 ^ 49 := by positivity
  have h1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ _)]
  nlinarith

theorem coefDist_ge (W g : Array Float) (m n p : ℕ) (j : Fin m) (i : Fin p) :
    1 / 2 ^ 1071 ≤ coefDist W g m n p j i := by
  unfold coefDist
  have : (0 : ℝ) ≤ (∑ k, |mat m n W j k| * |coef n p g k i|) / 2 ^ 49 := by positivity
  have h1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ _)]
  nlinarith

/-! ### Soundness and distance -/

/-- An upper end within `N (s 2^-49 + 2^-1071)` of a sum `0 ≤ s ≤ B`, for `N ≤ 2^29`, is at most
`B (1 + 2^-20) + 2^-1042`. -/
theorem residual_le {x s B N : ℝ} (hs : 0 ≤ s) (hB : s ≤ B) (hN : N ≤ 2 ^ 29)
    (h : |x - s| ≤ N * (s / 2 ^ 49 + 1 / 2 ^ 1071)) : x ≤ B * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 1042 := by
  have h3 : N * (s / 2 ^ 49 + 1 / 2 ^ 1071) ≤ 2 ^ 29 * (s / 2 ^ 49 + 1 / 2 ^ 1071) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  rw [abs_le] at h
  nlinarith

/-- **Soundness and distance of `formAffine`.**  An accepted result comes from valid input, has `m`
finite centers, `p m` finite coefficients, and `m` finite residual radii at least 0; its forms
represent `t ↦ W F(t) + b` whenever the input forms represent `F`; its centers and coefficients lie
within `centerDist` and `coefDist` of the exact ones; and its residual radii are at most
`budget (1 + 2^-20) + 2^-1042`. -/
theorem formAffine_sound {W b c g r h : Array Float} {m n p : UInt64} (hw : W.size < 2 ^ 64)
    (hb : b.size < 2 ^ 64) (hc : c.size < 2 ^ 64) (hg : g.size < 2 ^ 29) (hr : r.size < 2 ^ 64)
    (hh : h.size < 2 ^ 64) (hs : (formAffine W b c g r h m n p).status = 0) :
    let out := formAffine W b c g r h m n p
    ValidFormAffine W b c g r h m.toNat n.toNat p.toNat ∧ out.c.size = m.toNat ∧
      out.g.size = p.toNat * m.toNat ∧ out.r.size = m.toNat ∧
      (∀ j < m.toNat, Finite out.c[j]!.toBits ∧ Finite out.r[j]!.toBits ∧
        0 ≤ value out.r[j]!.toBits) ∧
      (∀ e < p.toNat * m.toNat, Finite out.g[e]!.toBits) ∧
      (∀ F, RepresentsVec c g r h n.toNat p.toNat F →
        RepresentsVec out.c out.g out.r h m.toNat p.toNat (affineImage W b m.toNat n.toNat F)) ∧
      ∀ j : Fin m.toNat,
        |vec m.toNat out.c j - centerOf W b c m.toNat n.toNat j| ≤
          centerDist W b c m.toNat n.toNat j ∧
        (∀ i : Fin p.toNat, |coef m.toNat p.toNat out.g j i - coefOf W g m.toNat n.toNat p.toNat j i| ≤
          coefDist W g m.toNat n.toNat p.toNat j i) ∧
        vec m.toNat out.r j ≤ budget W b c g r h m.toNat n.toNat p.toNat j * (1 + 1 / 2 ^ 20) +
          1 / 2 ^ 1042 := by
  intro out
  have hv : validFormAffine W b c g r h m n p = true := by
    by_contra hv
    have h3 := (formAffine_status W b c g r h m n p).2.1.mpr (by simpa using hv)
    rw [hs] at h3
    exact absurd h3 (by decide)
  have hV := (validFormAffine_iff hw hb hc (hg.trans (by norm_num)) hr hh).mp hv
  obtain ⟨hm29, hWs, hbs, hfW, hfb, hnp, hcs, hgs, hrs, hhs, hcr, hfg, hfh⟩ := hV
  have hn : n.toNat < 2 ^ 29 := by omega
  have hp : p.toNat < 2 ^ 29 := by omega
  set C := intervalAffine W b c c m n with hCdef
  set G := intervalAffineBatch W (zeros m) g g m n p with hGdef
  have hCG : C.status = 0 ∧ G.status = 0 := by
    by_contra hne
    have e : formAffine W b c g r h m n p = ⟨1, #[], #[], #[]⟩ := by
      unfold formAffine
      rw [ite_eq_left hv]
      dsimp only
      rw [ite_eq_right (by simpa [← hCdef, ← hGdef] using hne)]
    rw [e] at hs
    exact absurd hs (by decide)
  obtain ⟨hC, hG⟩ := hCG
  have hout : out = formAffineOf W r h C G m n p := formAffine_eq_of hv hC hG
  set cc := mids C m with hcc
  set gc := mids G (p * m) with hgc
  set DC := offsets C cc m with hDC
  set DG := offsets G gc (p * m) with hDG
  set v := resValues r h n p with hvdef
  set A := resWeights W DC DG m n p with hAdef
  set R := intervalMatVec A v v m (n + 1 + p) with hRdef
  have hpm : (p * m).toNat = p.toNat * m.toNat := mul29 hp hm29
  have hN : (n + 1 + p).toNat = n.toNat + 1 + p.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  rcases formAffineOf_cases W r h C G m n p with ⟨hDCa, hDGa, hR, e⟩ | e
  swap
  · rw [formAffine_eq_of hv hC hG, e] at hs; exact absurd hs (by decide)
  rw [e] at hout
  rw [hout]
  have hV : ValidFormAffine W b c g r h m.toNat n.toNat p.toNat :=
    ⟨hm29, hWs, hbs, hfW, hfb, hnp, hcs, hgs, hrs, hhs, hcr, hfg, hfh⟩
  obtain ⟨Cls, Chs, Cf⟩ := center_facts hV hC
  obtain ⟨Gls, Ghs, Gf⟩ := coef_facts hV hg hG
  rw [allAccepted_iff] at hDCa hDGa
  rw [hpm] at hDGa
  -- the centers
  have cfact : ∀ j : Fin m.toNat, Finite cc[j.val]!.toBits ∧
      value C.lo[j.val]!.toBits ≤ value cc[j.val]!.toBits ∧
      value cc[j.val]!.toBits ≤ value C.hi[j.val]!.toBits ∧
      DC[j.val]! = offset C.lo[j.val]! C.hi[j.val]! cc[j.val]! := fun j => by
    obtain ⟨fl, fh, hl, hh', -, -⟩ := Cf j
    rw [hcc, mids_get j.isLt]
    exact ⟨(mid_mem fl fh (hl.trans hh')).1, (mid_mem fl fh (hl.trans hh')).2.1,
      (mid_mem fl fh (hl.trans hh')).2.2, by rw [hDC, offsets_get j.isLt, hcc, mids_get j.isLt]⟩
  -- the coefficients
  have gfact : ∀ (j : Fin m.toNat) (i : Fin p.toNat),
      Finite gc[i.val * m.toNat + j.val]!.toBits ∧
      value G.lo[i.val * m.toNat + j.val]!.toBits ≤ value gc[i.val * m.toNat + j.val]!.toBits ∧
      value gc[i.val * m.toNat + j.val]!.toBits ≤ value G.hi[i.val * m.toNat + j.val]!.toBits ∧
      DG[i.val * m.toNat + j.val]! = offset G.lo[i.val * m.toNat + j.val]!
        G.hi[i.val * m.toNat + j.val]! gc[i.val * m.toNat + j.val]! := fun j i => by
    have hidx : i.val * m.toNat + j.val < (p * m).toNat := by
      rw [hpm]; have := i.isLt; have := j.isLt; nlinarith
    obtain ⟨fl, fh, hl, hh', -, -⟩ := Gf j i
    rw [hgc, mids_get hidx]
    exact ⟨(mid_mem fl fh (hl.trans hh')).1, (mid_mem fl fh (hl.trans hh')).2.1,
      (mid_mem fl fh (hl.trans hh')).2.2, by rw [hDG, offsets_get hidx, hgc, mids_get hidx]⟩
  -- the bounds of the offsets
  have ecfact : ∀ j : Fin m.toNat, Finite (bound DC[j.val]!).toBits ∧
      |centerOf W b c m.toNat n.toNat j - value cc[j.val]!.toBits| ≤
        value (bound DC[j.val]!).toBits ∧
      value (bound DC[j.val]!).toBits ≤ 3 * centerDist W b c m.toNat n.toNat j := fun j => by
    obtain ⟨-, -, hl, hh', dl, dh⟩ := Cf j
    obtain ⟨-, m1, m2, eD⟩ := cfact j
    have hsD := hDCa j j.isLt
    rw [eD] at hsD ⊢
    obtain ⟨-, -, -, -, fb, hy⟩ := offset_sound hsD
    have hD : 1 / 2 ^ 1071 ≤ centerDist W b c m.toNat n.toNat j := by
      unfold centerDist
      have : (0 : ℝ) ≤ (∑ k, |mat m.toNat n.toNat W j k| * |vec n.toNat c k| +
          |vec m.toNat b j|) / 2 ^ 49 := by positivity
      have h1 : (1 : ℝ) ≤ n.toNat + 1 := by linarith [(Nat.cast_nonneg n.toNat : (0 : ℝ) ≤ _)]
      nlinarith
    exact ⟨fb, hy _ hl hh', bound_le_three hsD m1 m2 dl dh hD⟩
  have egfact : ∀ (j : Fin m.toNat) (i : Fin p.toNat),
      Finite (bound DG[i.val * m.toNat + j.val]!).toBits ∧
      |coefOf W g m.toNat n.toNat p.toNat j i - value gc[i.val * m.toNat + j.val]!.toBits| ≤
        value (bound DG[i.val * m.toNat + j.val]!).toBits ∧
      value (bound DG[i.val * m.toNat + j.val]!).toBits ≤
        3 * coefDist W g m.toNat n.toNat p.toNat j i := fun j i => by
    obtain ⟨-, -, hl, hh', dl, dh⟩ := Gf j i
    obtain ⟨-, m1, m2, eD⟩ := gfact j i
    have hidx : i.val * m.toNat + j.val < p.toNat * m.toNat := by
      have := i.isLt; have := j.isLt; nlinarith
    have hsD := hDGa _ hidx
    rw [eD] at hsD ⊢
    obtain ⟨-, -, -, -, fb, hy⟩ := offset_sound hsD
    have hD : 1 / 2 ^ 1071 ≤ coefDist W g m.toNat n.toNat p.toNat j i := by
      unfold coefDist
      have : (0 : ℝ) ≤ (∑ k, |mat m.toNat n.toNat W j k| * |coef n.toNat p.toNat g k i|) /
          2 ^ 49 := by positivity
      have h1 : (1 : ℝ) ≤ n.toNat + 1 := by linarith [(Nat.cast_nonneg n.toNat : (0 : ℝ) ≤ _)]
      nlinarith
    exact ⟨fb, hy _ hl hh', bound_le_three hsD m1 m2 dl dh hD⟩
  -- the residual map
  have hmN : (m * (n + 1 + p)).toNat = m.toNat * (n.toNat + 1 + p.toNat) := by
    rw [UInt64.toNat_mul, hN]; exact Nat.mod_eq_of_lt (by nlinarith)
  have hAs : A.size < 2 ^ 64 := by
    rw [hAdef, resWeights, LeanExe.Dialect.build_size, hmN]; nlinarith
  have hvs : v.size < 2 ^ 64 := by
    rw [hvdef, resValues, LeanExe.Dialect.build_size, hN]; omega
  obtain ⟨-, -, Rhs, Rf, Rbox⟩ := intervalMatVec_sound hAs hvs hvs hR
  have hRb := Rbox _ ⟨le_rfl, le_rfl⟩
  have hNle : (n + 1 + p).toNat ≤ 2 ^ 29 := by rw [hN]; omega
  set S : Fin m.toNat → ℝ := fun j => ∑ k, |mat m.toNat n.toNat W j k| * vec n.toNat r k +
    value (bound DC[j.val]!).toBits * 1 +
    ∑ i : Fin p.toNat, value (bound DG[i.val * m.toNat + j.val]!).toBits * vec p.toNat h i with hSdef
  have hsum : ∀ j, (mat m.toNat (n + 1 + p).toNat A *ᵥ vec (n + 1 + p).toNat v) j = S j := by
    intro j
    rw [mulVec_range, hN]
    exact residual_sum (fun x => x) hm29 hn hp hfW j
  have hmag : ∀ j, magnitude (mat m.toNat (n + 1 + p).toNat A j) (vec (n + 1 + p).toNat v)
      (vec (n + 1 + p).toNat v) = S j := by
    intro j
    rw [magnitude_range, hN, residual_sum (fun x => |x|) hm29 hn hp hfW j]
    simp only [abs_abs, abs_one, hSdef]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [vec]
      rw [abs_of_nonneg (hcr k k.isLt).2.2]
    · rw [abs_of_nonneg ((abs_nonneg _).trans (ecfact j).2.1)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [vec]
      rw [abs_of_nonneg ((abs_nonneg _).trans (egfact j i).2.1),
        abs_of_nonneg (hfh i i.isLt).2]
  have hS0 : ∀ j, 0 ≤ S j := fun j => by
    have h1 : 0 ≤ ∑ k, |mat m.toNat n.toNat W j k| * vec n.toNat r k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hcr k k.isLt).2.2
    have h2 : 0 ≤ value (bound DC[j.val]!).toBits * 1 := by
      rw [mul_one]; exact (abs_nonneg _).trans (ecfact j).2.1
    have h3 : 0 ≤ ∑ i : Fin p.toNat, value (bound DG[i.val * m.toNat + j.val]!).toBits *
        vec p.toNat h i :=
      Finset.sum_nonneg fun i _ => mul_nonneg ((abs_nonneg _).trans (egfact j i).2.1)
        (hfh i i.isLt).2
    simp only [hSdef]
    linarith
  have hSR : ∀ j, S j ≤ vec m.toNat R.hi j := fun j => by rw [← hsum j]; exact hRb.2 j
  have hSb : ∀ j, S j ≤ budget W b c g r h m.toNat n.toNat p.toNat j := fun j => by
    simp only [hSdef, budget, propagated, mul_one]
    have h2 := (ecfact j).2.2
    have h3 : ∑ i : Fin p.toNat, value (bound DG[i.val * m.toNat + j.val]!).toBits *
        vec p.toNat h i ≤ ∑ i, 3 * coefDist W g m.toNat n.toNat p.toNat j i * vec p.toNat h i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (egfact j i).2.2 (hfh i i.isLt).2
    linarith
  dsimp only
  refine ⟨hV, mids_size _ _, by rw [mids_size, hpm], Rhs, fun j hj => ?_, fun e he => ?_,
    fun F hF j => ?_, fun j => ⟨?_, fun i => ?_, ?_⟩⟩
  · obtain ⟨fc, -, -, -⟩ := cfact ⟨j, hj⟩
    refine ⟨fc, (Rf j hj).2, ?_⟩
    exact (hS0 ⟨j, hj⟩).trans (hSR ⟨j, hj⟩)
  · have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at he; omega
    have hi : e / m.toNat < p.toNat := (Nat.div_lt_iff_lt_mul hm0).mpr he
    have hj : e % m.toNat < m.toNat := Nat.mod_lt _ hm0
    have he' : e = e / m.toNat * m.toNat + e % m.toNat := (Nat.div_add_mod' e m.toNat).symm
    rw [he']
    exact (gfact ⟨e % m.toNat, hj⟩ ⟨e / m.toNat, hi⟩).1
  · refine represents_affine (w := mat m.toNat n.toNat W j) (b := vec m.toNat b j)
      (c := vec n.toNat c) (g := coef n.toNat p.toNat g) (r := vec n.toNat r) hF
      (ec := value (bound DC[j.val]!).toBits)
      (eg := fun i => value (bound DG[i.val * m.toNat + j.val]!).toBits) ?_ (fun i => ?_) ?_
    · rw [abs_sub_comm]; exact (ecfact j).2.1
    · rw [abs_sub_comm]; exact (egfact j i).2.1
    · have := hSR j
      simp only [hSdef, mul_one] at this
      exact this
  · obtain ⟨-, -, hl, hh', dl, dh⟩ := Cf j
    obtain ⟨-, m1, m2, -⟩ := cfact j
    exact abs_sub_le_of_mem m1 m2 dl dh
  · obtain ⟨-, -, hl, hh', dl, dh⟩ := Gf j i
    obtain ⟨-, m1, m2, -⟩ := gfact j i
    exact abs_sub_le_of_mem m1 m2 dl dh
  · obtain ⟨-, dh⟩ := intervalMatVec_near hAs hvs hvs hNle hR j
    rw [affUpper_apply, upperEnd_self, Pi.zero_apply, add_zero, hmag j] at dh
    have e1 : ∑ k, mat m.toNat (n + 1 + p).toNat A j k * vec (n + 1 + p).toNat v k = S j :=
      hsum j
    rw [e1] at dh
    exact residual_le (hS0 j) (hSb j) (by exact_mod_cast hNle) dh

/-! ### Acceptance -/

theorem resWeights_finite {W : Array Float} {DC DG : Array Interval} {m n p : UInt64}
    (hm : m.toNat < 2 ^ 29) (hn : n.toNat < 2 ^ 29) (hp : p.toNat < 2 ^ 29)
    (hfW : ∀ k < m.toNat * n.toNat, Finite W[k]!.toBits)
    (hDC : ∀ j < m.toNat, Finite (bound DC[j]!).toBits)
    (hDG : ∀ e < p.toNat * m.toNat, Finite (bound DG[e]!).toBits) :
    ∀ k < m.toNat * (n.toNat + 1 + p.toNat), Finite (resWeights W DC DG m n p)[k]!.toBits := by
  intro k hk
  set N := n.toNat + 1 + p.toNat
  have hN0 : 0 < N := by omega
  have hj : k / N < m.toNat := (Nat.div_lt_iff_lt_mul hN0).mpr hk
  have hq : k % N < N := Nat.mod_lt _ hN0
  have hk' : k = k / N * N + k % N := (Nat.div_add_mod' k N).symm
  rw [hk', resWeights_get hm hn hp hj hq]
  split_ifs with h1 h2
  · exact (absF_value (hfW _ (by nlinarith))).1
  · exact hDC _ hj
  · exact hDG _ (by
      have : k % N - n.toNat - 1 < p.toNat := by omega
      nlinarith)

theorem resValues_valid {r h : Array Float} {n p : UInt64} (hn : n.toNat < 2 ^ 29)
    (hp : p.toNat < 2 ^ 29) (hfr : ∀ k < n.toNat, Finite r[k]!.toBits)
    (hfh : ∀ i < p.toNat, Finite h[i]!.toBits) :
    ∀ q < n.toNat + 1 + p.toNat, Finite (resValues r h n p)[q]!.toBits := by
  intro q hq
  rw [resValues_get hn hp hq]
  split_ifs with h1 h2
  · exact hfr q h1
  · exact one_value.1
  · exact hfh _ (by omega)

/-- **Acceptance of `formAffine`.**  Valid input, with `g` of fewer than `2^29` elements, whose
rows have center and coefficient magnitudes and budgets at most `2^897` is accepted. -/
theorem formAffine_accepts {W b c g r h : Array Float} {m n p : UInt64} (hg : g.size < 2 ^ 29)
    (hV : ValidFormAffine W b c g r h m.toNat n.toNat p.toNat)
    (hmag : ∀ j : Fin m.toNat,
      ∑ k, |mat m.toNat n.toNat W j k| * |vec n.toNat c k| + |vec m.toNat b j| ≤ 2 ^ 897 ∧
      (∀ i : Fin p.toNat, ∑ k, |mat m.toNat n.toNat W j k| * |coef n.toNat p.toNat g k i| ≤
        2 ^ 897) ∧
      budget W b c g r h m.toNat n.toNat p.toNat j ≤ 2 ^ 897) :
    (formAffine W b c g r h m n p).status = 0 := by
  have hV' := hV
  obtain ⟨hm29, hWs, hbs, hfW, hfb, hnp, hcs, hgs, hrs, hhs, hcr, hfg, hfh⟩ := hV'
  have hn : n.toNat < 2 ^ 29 := by omega
  have hp : p.toNat < 2 ^ 29 := by omega
  have hw : W.size < 2 ^ 64 := by rw [hWs]; nlinarith
  have hv : validFormAffine W b c g r h m n p = true :=
    (validFormAffine_iff hw (by omega) (by omega) (by omega) (by omega) (by omega)).mpr hV
  have hC : (intervalAffine W b c c m n).status = 0 := by
    refine intervalAffine_accepts hn ⟨⟨by omega, by omega, hWs, hcs, hcs, hfW, fun k hk =>
      ⟨(hcr k hk).1, (hcr k hk).1, le_rfl⟩⟩, hbs, hfb⟩ fun j => ?_
    rw [magnitude_self]
    linarith [(hmag j).1]
  have hG : (intervalAffineBatch W (zeros m) g g m n p).status = 0 := by
    refine intervalAffineBatch_accepts hg ⟨by omega, by omega, by omega, hWs, zeros_size m, hgs,
      hgs, hfW, fun i hi => zeros_finite i hi, fun e he => ⟨hfg e he, hfg e he, le_rfl⟩⟩
      fun i hi j => ?_
    rw [magnitude_self, vec_zeros, Pi.zero_apply, abs_zero, add_zero]
    have := (hmag j).2.1 ⟨i, hi⟩
    simp only [coef, slice] at this ⊢
    linarith
  rw [formAffine_eq_of hv hC hG]
  obtain ⟨Cls, Chs, Cf⟩ := center_facts hV hC
  obtain ⟨Gls, Ghs, Gf⟩ := coef_facts hV hg hG
  have hpm : (p * m).toNat = p.toNat * m.toNat := mul29 hp hm29
  have hN : (n + 1 + p).toNat = n.toNat + 1 + p.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  set C := intervalAffine W b c c m n with hCdef
  set G := intervalAffineBatch W (zeros m) g g m n p with hGdef
  set cc := mids C m with hcc
  set gc := mids G (p * m) with hgc
  set DC := offsets C cc m with hDC
  set DG := offsets G gc (p * m) with hDG
  set v := resValues r h n p with hvdef
  set A := resWeights W DC DG m n p with hAdef
  -- the offsets are accepted
  have hD : ∀ (X : ℝ) (lo hi : Float) (D : ℝ), Finite lo.toBits → Finite hi.toBits →
      value lo.toBits ≤ X → X ≤ value hi.toBits → |value lo.toBits - X| ≤ D →
      |value hi.toBits - X| ≤ D → D ≤ 2 ^ 898 → (offset lo hi (mid lo hi)).status = 0 := by
    intro X lo hi D fl fh h1 h2 dl dh hD
    obtain ⟨fm, m1, m2⟩ := mid_mem fl fh (h1.trans h2)
    refine offset_accepts fl fh fm m1 m2 ?_
    rw [abs_le] at dl dh
    linarith
  have cDist : ∀ j : Fin m.toNat, centerDist W b c m.toNat n.toNat j ≤ 2 ^ 898 := fun j => by
    unfold centerDist
    have h1 := (hmag j).1
    have h2 : ((n.toNat : ℝ) + 1) ≤ 2 ^ 29 := by
      exact_mod_cast (show n.toNat + 1 ≤ 2 ^ 29 by omega)
    have h3 : (∑ k, |mat m.toNat n.toNat W j k| * |vec n.toNat c k| + |vec m.toNat b j|) / 2 ^ 49 +
        1 / 2 ^ 1071 ≤ 2 ^ 849 := by
      have : (∑ k, |mat m.toNat n.toNat W j k| * |vec n.toNat c k| + |vec m.toNat b j|) / 2 ^ 49 ≤
          2 ^ 897 / 2 ^ 49 := div_le_div_of_nonneg_right h1 (by norm_num)
      have e : (2 : ℝ) ^ 897 / 2 ^ 49 = 2 ^ 848 := by norm_num
      have e2 : (1 : ℝ) / 2 ^ 1071 ≤ 2 ^ 848 := by norm_num
      linarith
    have h4 : (0 : ℝ) ≤ (∑ k, |mat m.toNat n.toNat W j k| * |vec n.toNat c k| +
        |vec m.toNat b j|) / 2 ^ 49 + 1 / 2 ^ 1071 := by positivity
    calc _ ≤ (2 : ℝ) ^ 29 * 2 ^ 849 := mul_le_mul h2 h3 h4 (by norm_num)
      _ ≤ 2 ^ 898 := by norm_num
  have gDist : ∀ (j : Fin m.toNat) (i : Fin p.toNat),
      coefDist W g m.toNat n.toNat p.toNat j i ≤ 2 ^ 898 := fun j i => by
    unfold coefDist
    have h1 := (hmag j).2.1 i
    have h2 : ((n.toNat : ℝ) + 1) ≤ 2 ^ 29 := by
      exact_mod_cast (show n.toNat + 1 ≤ 2 ^ 29 by omega)
    have h3 : (∑ k, |mat m.toNat n.toNat W j k| * |coef n.toNat p.toNat g k i|) / 2 ^ 49 +
        1 / 2 ^ 1071 ≤ 2 ^ 849 := by
      have : (∑ k, |mat m.toNat n.toNat W j k| * |coef n.toNat p.toNat g k i|) / 2 ^ 49 ≤
          2 ^ 897 / 2 ^ 49 := div_le_div_of_nonneg_right h1 (by norm_num)
      have e : (2 : ℝ) ^ 897 / 2 ^ 49 = 2 ^ 848 := by norm_num
      have e2 : (1 : ℝ) / 2 ^ 1071 ≤ 2 ^ 848 := by norm_num
      linarith
    have h4 : (0 : ℝ) ≤ (∑ k, |mat m.toNat n.toNat W j k| * |coef n.toNat p.toNat g k i|) /
        2 ^ 49 + 1 / 2 ^ 1071 := by positivity
    calc _ ≤ (2 : ℝ) ^ 29 * 2 ^ 849 := mul_le_mul h2 h3 h4 (by norm_num)
      _ ≤ 2 ^ 898 := by norm_num
  have hDCa : ∀ j < m.toNat, DC[j]!.status = 0 := fun j hj => by
    obtain ⟨fl, fh, h1, h2, dl, dh⟩ := Cf ⟨j, hj⟩
    rw [hDC, offsets_get hj, hcc, mids_get hj]
    exact hD _ _ _ _ fl fh h1 h2 dl dh (cDist ⟨j, hj⟩)
  have hDGa : ∀ e < p.toNat * m.toNat, DG[e]!.status = 0 := fun e he => by
    have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at he; omega
    have hi : e / m.toNat < p.toNat := (Nat.div_lt_iff_lt_mul hm0).mpr he
    have hj : e % m.toNat < m.toNat := Nat.mod_lt _ hm0
    have he' : e = e / m.toNat * m.toNat + e % m.toNat := (Nat.div_add_mod' e m.toNat).symm
    obtain ⟨fl, fh, h1, h2, dl, dh⟩ := Gf ⟨e % m.toNat, hj⟩ ⟨e / m.toNat, hi⟩
    have he2 : e < (p * m).toNat := by rw [hpm]; exact he
    rw [hDG, offsets_get he2, hgc, mids_get he2, he']
    exact hD _ _ _ _ fl fh h1 h2 dl dh (gDist _ _)
  -- the bounds of the offsets
  have ecb : ∀ j : Fin m.toNat, Finite (bound DC[j.val]!).toBits ∧
      0 ≤ value (bound DC[j.val]!).toBits ∧
      value (bound DC[j.val]!).toBits ≤ 3 * centerDist W b c m.toNat n.toNat j := fun j => by
    obtain ⟨fl, fh, h1, h2, dl, dh⟩ := Cf j
    obtain ⟨fm, m1, m2⟩ := mid_mem fl fh (h1.trans h2)
    have hs := hDCa j j.isLt
    rw [hDC, offsets_get j.isLt, hcc, mids_get j.isLt] at hs ⊢
    obtain ⟨-, -, -, -, fb, hy⟩ := offset_sound hs
    exact ⟨fb, (abs_nonneg _).trans (hy _ h1 h2), bound_le_three hs m1 m2 dl dh
      (centerDist_ge _ _ _ _ _ j)⟩
  have egb : ∀ (j : Fin m.toNat) (i : Fin p.toNat),
      Finite (bound DG[i.val * m.toNat + j.val]!).toBits ∧
      0 ≤ value (bound DG[i.val * m.toNat + j.val]!).toBits ∧
      value (bound DG[i.val * m.toNat + j.val]!).toBits ≤
        3 * coefDist W g m.toNat n.toNat p.toNat j i := fun j i => by
    obtain ⟨fl, fh, h1, h2, dl, dh⟩ := Gf j i
    obtain ⟨fm, m1, m2⟩ := mid_mem fl fh (h1.trans h2)
    have hidx : i.val * m.toNat + j.val < p.toNat * m.toNat := by
      have := i.isLt; have := j.isLt; nlinarith
    have hidx' : i.val * m.toNat + j.val < (p * m).toNat := by rw [hpm]; exact hidx
    have hs := hDGa _ hidx
    rw [hDG, offsets_get hidx', hgc, mids_get hidx'] at hs ⊢
    obtain ⟨-, -, -, -, fb, hy⟩ := offset_sound hs
    exact ⟨fb, (abs_nonneg _).trans (hy _ h1 h2), bound_le_three hs m1 m2 dl dh
      (coefDist_ge _ _ _ _ _ j i)⟩
  -- the residual map is accepted
  have hmN : (m * (n + 1 + p)).toNat = m.toNat * (n.toNat + 1 + p.toNat) := by
    rw [UInt64.toNat_mul, hN]; exact Nat.mod_eq_of_lt (by nlinarith)
  have hNle : (n + 1 + p).toNat ≤ 2 ^ 29 := by rw [hN]; omega
  have hVM : ValidMatVec A v v m.toNat (n + 1 + p).toNat := by
    have hfv := resValues_valid (r := r) (h := h) hn hp (fun k hk => (hcr k hk).2.1)
      (fun i hi => (hfh i hi).1)
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, fun q hq => ?_⟩
    · rw [hAdef, resWeights, LeanExe.Dialect.build_size, hmN, hN]
    · rw [hvdef, resValues, LeanExe.Dialect.build_size]
    · rw [hvdef, resValues, LeanExe.Dialect.build_size]
    · rw [hN]
      refine resWeights_finite hm29 hn hp hfW (fun j hj => (ecb ⟨j, hj⟩).1) fun e he => ?_
      have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, Nat.mul_zero] at he; omega
      have hi : e / m.toNat < p.toNat := (Nat.div_lt_iff_lt_mul hm0).mpr he
      have hj : e % m.toNat < m.toNat := Nat.mod_lt _ hm0
      have he' : e = e / m.toNat * m.toNat + e % m.toNat := (Nat.div_add_mod' e m.toNat).symm
      rw [he']
      exact (egb ⟨e % m.toNat, hj⟩ ⟨e / m.toNat, hi⟩).1
    · rw [hN] at hq
      exact ⟨hfv q hq, hfv q hq, le_rfl⟩
  have hR : (intervalMatVec A v v m (n + 1 + p)).status = 0 := by
    refine intervalMatVec_accepts hNle hVM fun j => ?_
    rw [magnitude_range, hN, residual_sum (fun x => |x|) hm29 hn hp hfW j]
    simp only [abs_abs, abs_one, mul_one]
    have h1 : ∑ k, |mat m.toNat n.toNat W j k| * |vec n.toNat r k| =
        propagated W r m.toNat n.toNat j := by
      unfold propagated
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [vec]
      rw [abs_of_nonneg (hcr k k.isLt).2.2]
    have h2 : |value (bound DC[j.val]!).toBits| ≤ 3 * centerDist W b c m.toNat n.toNat j := by
      rw [abs_of_nonneg (ecb j).2.1]; exact (ecb j).2.2
    have h3 : ∑ i : Fin p.toNat, |value (bound DG[i.val * m.toNat + j.val]!).toBits| *
        |vec p.toNat h i| ≤ ∑ i, 3 * coefDist W g m.toNat n.toNat p.toNat j i * vec p.toNat h i :=
      Finset.sum_le_sum fun i _ => by
        rw [abs_of_nonneg (egb j i).2.1]
        simp only [vec]
        rw [abs_of_nonneg (hfh i i.isLt).2]
        exact mul_le_mul_of_nonneg_right (egb j i).2.2 (hfh i i.isLt).2
    have hb := (hmag j).2.2
    unfold budget at hb
    linarith
  unfold formAffineOf
  dsimp only
  rw [ite_eq_left (by
    rw [Bool.and_eq_true, allAccepted_iff, allAccepted_iff, hpm]
    exact ⟨hDCa, hDGa⟩)]
  rw [ite_eq_left (by rw [beq_iff_eq]; exact hR)]

end Library.Numerics.Interval.AffineForms
