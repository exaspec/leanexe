module

public import Library.Numerics.Trajectory.Program
public import Library.Numerics.Polynomial.IntervalProof
public import Library.Numerics.Reductions.Binary64
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
Enclosures of the interval polynomials of the checker.  `PolyEncloses a P` states that each
coefficient of the interval polynomial `a` encloses the coefficient of the real polynomial `P`,
and that `P` has no coefficient past the end of `a`.  The product, the sum with a constant, the
difference, the polynomial of floats, its derivative, and Horner's rule on interval polynomials
keep the relation, each by `Encloses` of the interval operations.  `compose` encloses the Horner
form `composePoly f P` of `F(P)`, whose value at `x` is `F(P(x))`, and `evalI` encloses `P(x)`
for every `x` that the interval encloses.
-/

namespace Library.Numerics.Trajectory

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Polynomial LeanExe.Dialect

/-- Each coefficient of `a` encloses the coefficient of `P`, and `P` has no coefficient past the
end of `a`. -/
def PolyEncloses (a : Array Interval) (P : Polynomial ℝ) : Prop :=
  (∀ i < a.size, Encloses a[i]! (P.coeff i)) ∧ ∀ i, a.size ≤ i → P.coeff i = 0

theorem eq_zero_of_size_zero {a : Array Interval} {P : Polynomial ℝ} (h : PolyEncloses a P)
    (h0 : a.size = 0) : P = 0 :=
  AddMonoidAlgebra.ext (DFunLike.ext _ _ fun i => by
    show P.coeff i = (0 : Polynomial ℝ).coeff i
    rw [h.2 i (by omega), Polynomial.coeff_zero])

/-! ### Words -/

theorem ofNat_toNat {k : ℕ} (hk : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)

theorem add_one_toNat {k : ℕ} (hk : k + 1 < 2 ^ 64) : (UInt64.ofNat k + 1).toNat = k + 1 := by
  rw [UInt64.toNat_add, ofNat_toNat (by omega)]
  simp only [UInt64.toNat_one]
  exact Nat.mod_eq_of_lt (by simpa [UInt64.size] using hk)

theorem sizes_toNat {N M : ℕ} (h : N + M < 2 ^ 64) (h1 : 1 ≤ N) :
    (N.toUInt64 + M.toUInt64 - 1).toNat = N + M - 1 := by
  have hN := size_toNat (N := N) (by omega)
  have hM := size_toNat (N := M) (by omega)
  have hs : (N.toUInt64 + M.toUInt64).toNat = N + M := by
    rw [UInt64.toNat_add, hN, hM]
    exact Nat.mod_eq_of_lt (by simpa [UInt64.size] using h)
  rw [UInt64.toNat_sub_of_le, hs]
  · simp
  · rw [UInt64.le_iff_toNat_le, hs]; simp; omega

/-! ### Coefficients -/

theorem coeffAt_encloses {a : Array Interval} {P : Polynomial ℝ} (h : PolyEncloses a P)
    (hs : a.size < 2 ^ 64) (j : UInt64) : Encloses (coeffAt a j) (P.coeff j.toNat) := by
  unfold coeffAt
  by_cases hj : j < a.size.toUInt64
  · rw [ite_eq_left hj]
    rw [UInt64.lt_iff_toNat_lt, size_toNat hs] at hj
    exact h.1 _ hj
  · rw [ite_eq_right hj]
    rw [UInt64.lt_iff_toNat_lt, size_toNat hs] at hj
    rw [h.2 _ (by omega)]
    exact point_zero_encloses

/-- The coefficient `j` of a product of polynomials with no coefficients past `na` and `nb`, as
the sum that `polyMul` computes. -/
theorem coeff_mul_window (P Q : Polynomial ℝ) {na nb : ℕ} (hP : ∀ i, na ≤ i → P.coeff i = 0)
    (hQ : ∀ i, nb ≤ i → Q.coeff i = 0) (j : ℕ) :
    (P * Q).coeff j = ∑ i ∈ Finset.range na,
      if i ≤ j ∧ j - i < nb then P.coeff i * Q.coeff (j - i) else 0 := by
  set g : ℕ → ℝ := fun i =>
    if i ≤ j ∧ j - i < nb ∧ i < na then P.coeff i * Q.coeff (j - i) else 0 with hg
  have hL : (P * Q).coeff j = ∑ i ∈ Finset.range (na + j + 1), g i := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => P.coeff i * Q.coeff k)]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans
      (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi => ?_)
    · have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [hg]
      by_cases hc : j - i < nb ∧ i < na
      · rw [ite_eq_left ⟨hi', hc⟩]
      · rw [ite_eq_right fun h => hc ⟨h.2.1, h.2.2⟩]
        rcases not_and_or.mp hc with h | h
        · rw [hQ _ (not_lt.mp h), mul_zero]
        · rw [hP _ (not_lt.mp h), zero_mul]
    · simp only [hg]
      rw [ite_eq_right]
      intro h
      exact hi (Finset.mem_range.mpr (by omega))
  have hR : (∑ i ∈ Finset.range na,
      if i ≤ j ∧ j - i < nb then P.coeff i * Q.coeff (j - i) else 0) =
        ∑ i ∈ Finset.range (na + j + 1), g i := by
    refine (Finset.sum_congr rfl fun i hi => ?_).trans
      (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi => ?_)
    · have hi' := Finset.mem_range.mp hi
      simp only [hg]
      by_cases hc : i ≤ j ∧ j - i < nb
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2, hi'⟩]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, h.2.1⟩]
    · simp only [hg]
      rw [ite_eq_right]
      intro h
      exact hi (Finset.mem_range.mpr h.2.2)
  rw [hL, hR]

/-! ### Products -/

theorem polyMul_size_le (a b : Array Interval) (hs : a.size + b.size < 2 ^ 64) :
    (polyMul a b).size ≤ a.size + b.size := by
  unfold polyMul
  dsimp only
  split
  · simp
  · rw [build_size]
    by_cases ha : a.size = 0
    · simp_all
    · rw [sizes_toNat hs (by omega)]; omega

theorem polyMul_encloses {a b : Array Interval} {P Q : Polynomial ℝ}
    (ha : PolyEncloses a P) (hb : PolyEncloses b Q) (hs : a.size + b.size < 2 ^ 64) :
    PolyEncloses (polyMul a b) (P * Q) := by
  have has : a.size < 2 ^ 64 := by omega
  have hbs : b.size < 2 ^ 64 := by omega
  unfold polyMul
  dsimp only
  by_cases h0 : a.size = 0 ∨ b.size = 0
  · have hz : (a.size.toUInt64 == 0 || b.size.toUInt64 == 0) = true := by
      rcases h0 with h | h <;> simp [h]
    rw [ite_eq_left hz]
    have hPQ : P * Q = 0 := by
      rcases h0 with h | h
      · rw [eq_zero_of_size_zero ha h, zero_mul]
      · rw [eq_zero_of_size_zero hb h, mul_zero]
    rw [hPQ]
    exact ⟨fun i hi => absurd hi (by simp), fun i _ => Polynomial.coeff_zero i⟩
  have hna : 1 ≤ a.size := by omega
  have hnb : 1 ≤ b.size := by omega
  have hz : (a.size.toUInt64 == 0 || b.size.toUInt64 == 0) = false := by
    rw [size_ne_zero has hna, size_ne_zero hbs hnb]; rfl
  rw [ite_eq_right (by rw [hz]; decide)]
  have hN := sizes_toNat hs hna
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [build_size, hN] at hj
    rw [build_get (by rw [hN]; exact hj)]
    have hjw : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
    have key := loop_induction (n := a.size.toUInt64) (init := point 0.0)
      (f := fun i acc =>
        if (i ≤ UInt64.ofNat j && UInt64.ofNat j - i < b.size.toUInt64) = true then
          add acc (mul a[i.toNat]! b[(UInt64.ofNat j - i).toNat]!) else acc)
      (fun k acc => Encloses acc (∑ i ∈ Finset.range k,
        if i ≤ j ∧ j - i < b.size then P.coeff i * Q.coeff (j - i) else 0))
      (by rw [Finset.sum_range_zero]; exact point_zero_encloses)
      (fun k acc hk hacc => by
        rw [size_toNat has] at hk
        have hkw : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
        rw [Finset.sum_range_succ]
        by_cases hc : k ≤ j ∧ j - k < b.size
        · have hle : UInt64.ofNat k ≤ UInt64.ofNat j := by
            rw [UInt64.le_iff_toNat_le, hkw, hjw]; exact hc.1
          have hsub : (UInt64.ofNat j - UInt64.ofNat k).toNat = j - k := by
            rw [UInt64.toNat_sub_of_le _ _ hle, hkw, hjw]
          have hcond : (UInt64.ofNat k ≤ UInt64.ofNat j &&
              UInt64.ofNat j - UInt64.ofNat k < b.size.toUInt64) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨hle, ?_⟩
            rw [UInt64.lt_iff_toNat_lt, hsub, size_toNat hbs]; exact hc.2
          simp only [hcond, ite_true, ite_eq_left hc]
          rw [hkw, hsub]
          exact encloses_add hacc (encloses_mul (ha.1 k hk) (hb.1 (j - k) hc.2))
        · have hcond : (UInt64.ofNat k ≤ UInt64.ofNat j &&
              UInt64.ofNat j - UInt64.ofNat k < b.size.toUInt64) = false := by
            rw [Bool.eq_false_iff]
            intro h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            apply hc
            have h1 : k ≤ j := by
              have := h.1; rw [UInt64.le_iff_toNat_le, hkw, hjw] at this; exact this
            refine ⟨h1, ?_⟩
            have := h.2
            rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ h.1, hkw, hjw,
              size_toNat hbs] at this
            exact this
          simp only [hcond, Bool.false_eq_true, ite_false, ite_eq_right hc, add_zero]
          exact hacc)
    rw [size_toNat has] at key
    rw [coeff_mul_window P Q ha.2 hb.2 j]
    exact key
  · rw [build_size, hN] at hj
    rw [coeff_mul_window P Q ha.2 hb.2 j]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [ite_eq_right]
    omega

/-! ### Constants, differences, and polynomials of floats -/

theorem addConst_encloses {a : Array Interval} {P : Polynomial ℝ} {c : Interval} {x : ℝ}
    (ha : PolyEncloses a P) (hc : Encloses c x) (hs : a.size < 2 ^ 64) :
    PolyEncloses (addConst a c) (P + Polynomial.C x) := by
  unfold addConst
  by_cases h0 : a.size = 0
  · have hz : (a.size.toUInt64 == 0) = true := by simp [h0]
    rw [ite_eq_left hz, eq_zero_of_size_zero ha h0, zero_add]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi0 : i = 0 := by simpa using hi
      subst hi0
      simpa using hc
    · simp only [List.size_toArray, List.length_cons, List.length_nil] at hi
      rw [Polynomial.coeff_C, ite_eq_right (by omega)]
  · have hz : (a.size.toUInt64 == 0) = false := size_ne_zero hs (by omega)
    rw [ite_eq_right (by rw [hz]; decide)]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [build_size, size_toNat hs] at hi
      rw [build_get (by rw [size_toNat hs]; exact hi)]
      have hiw : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
      rw [Polynomial.coeff_add, Polynomial.coeff_C]
      by_cases hi0 : i = 0
      · subst hi0
        have : (UInt64.ofNat 0 == 0) = true := rfl
        simp only [this, ite_true]
        rw [hiw]
        exact encloses_add (ha.1 0 hi) hc
      · have : (UInt64.ofNat i == 0) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          apply hi0
          have := congrArg UInt64.toNat h
          rwa [hiw] at this
        simp only [this, Bool.false_eq_true, ite_false, ite_eq_right hi0, add_zero]
        rw [hiw]
        exact ha.1 i hi
    · rw [build_size, size_toNat hs] at hi
      rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega), ha.2 i hi, add_zero]

theorem addConst_size_le (a : Array Interval) (c : Interval) (hs : a.size < 2 ^ 64) :
    (addConst a c).size ≤ a.size + 1 := by
  unfold addConst
  split
  · simp
  · rw [build_size, size_toNat hs]; omega

theorem polySub_encloses {a b : Array Interval} {P Q : Polynomial ℝ}
    (ha : PolyEncloses a P) (hb : PolyEncloses b Q) (has : a.size < 2 ^ 64)
    (hbs : b.size < 2 ^ 64) : PolyEncloses (polySub a b) (P - Q) := by
  unfold polySub
  have hm : (max a.size.toUInt64 b.size.toUInt64).toNat = max a.size b.size := by
    rw [show max a.size.toUInt64 b.size.toUInt64 =
      if a.size.toUInt64 ≤ b.size.toUInt64 then b.size.toUInt64 else a.size.toUInt64 from rfl]
    by_cases h : a.size ≤ b.size
    · rw [ite_eq_left (by rw [UInt64.le_iff_toNat_le, size_toNat has, size_toNat hbs]; exact h),
        size_toNat hbs, max_eq_right h]
    · rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le, size_toNat has, size_toNat hbs]; exact h),
        size_toNat has, max_eq_left (by omega)]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [build_size, hm] at hj
    rw [build_get (by rw [hm]; exact hj), Polynomial.coeff_sub]
    have hjw : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
    have h1 := coeffAt_encloses ha has (UInt64.ofNat j)
    have h2 := coeffAt_encloses hb hbs (UInt64.ofNat j)
    rw [hjw] at h1 h2
    exact encloses_sub h1 h2
  · rw [build_size, hm] at hj
    rw [Polynomial.coeff_sub, ha.2 j (by omega), hb.2 j (by omega), sub_zero]

theorem poly_coeff (a : Array Float) (i : ℕ) :
    (poly a).coeff i = if i < a.size then value a[i]!.toBits else 0 := by
  unfold poly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem pointsI_encloses (a : Array Float) (hs : a.size < 2 ^ 64) :
    PolyEncloses (pointsI a) (poly a) := by
  unfold pointsI
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [build_size, size_toNat hs] at hi
    rw [build_get (by rw [size_toNat hs]; exact hi), poly_coeff, ite_eq_left hi,
      ofNat_toNat (by omega)]
    exact encloses_point _
  · rw [build_size, size_toNat hs] at hi
    rw [poly_coeff, ite_eq_right (by omega)]

theorem derivI_encloses (a : Array Float) (hs : a.size < 2 ^ 53) :
    PolyEncloses (derivI a) (poly a).derivative := by
  unfold derivI
  by_cases h0 : a.size = 0
  · have hz : (a.size.toUInt64 == 0) = true := by simp [h0]
    rw [ite_eq_left hz]
    refine ⟨fun i hi => absurd hi (by simp), fun i _ => ?_⟩
    rw [Polynomial.coeff_derivative, poly_coeff, ite_eq_right (by omega), zero_mul]
  · have has : a.size < 2 ^ 64 := by omega
    have hz : (a.size.toUInt64 == 0) = false := size_ne_zero has (by omega)
    rw [ite_eq_right (by rw [hz]; decide)]
    have h1 := toNat_sub_one has (by omega)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [build_size, h1] at hi
      rw [build_get (by rw [h1]; exact hi), Polynomial.coeff_derivative, poly_coeff,
        ite_eq_left (by omega)]
      have hw := add_one_toNat (k := i) (by omega)
      rw [hw]
      have hf := Library.Numerics.Reductions.Binary64.toFloat_exact (UInt64.ofNat i + 1)
        (by rw [hw]; omega)
      have hv : value (UInt64.ofNat i + 1).toFloat.toBits = ((i : ℝ) + 1) := by
        have := hf.2
        rw [hw] at this
        push_cast at this
        linarith [abs_nonneg (value (UInt64.ofNat i + 1).toFloat.toBits - ((i : ℝ) + 1)),
          abs_sub_le_iff.mp this]
      have := encloses_mul (encloses_point a[i + 1]!) (encloses_point (UInt64.ofNat i + 1).toFloat)
      rwa [hv] at this
    · rw [build_size, h1] at hi
      rw [Polynomial.coeff_derivative, poly_coeff, ite_eq_right (by omega), zero_mul]

/-! ### Composition -/

/-- Horner's rule on polynomials for `F(P)`: `q ← q P + f[n - 1 - k]` from `q = f[n]`. -/
noncomputable def hpoly (f : Array Float) (P : Polynomial ℝ) (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.C (value f[n]!.toBits)
  | k + 1 => hpoly f P n k * P + Polynomial.C (value f[n - 1 - k]!.toBits)

/-- The Horner form of `F(P)` for the polynomial `F` of the floats `f`. -/
noncomputable def composePoly (f : Array Float) (P : Polynomial ℝ) : Polynomial ℝ :=
  if f.size = 0 then 0 else hpoly f P (f.size - 1) (f.size - 1)

theorem eval_hpoly (f : Array Float) (P : Polynomial ℝ) (n : ℕ) (x : ℝ) :
    ∀ k ≤ n, (hpoly f P n k).eval x = hseq (coeffs f) n (P.eval x) k := by
  intro k
  induction k with
  | zero => intro _; rw [hseq_zero]; simp [hpoly]
  | succ k ih =>
    intro hk
    rw [hseq_succ _ _ _ (by omega), ← ih (by omega)]
    simp only [hpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring

theorem eval_composePoly (f : Array Float) (P : Polynomial ℝ) (x : ℝ) :
    (composePoly f P).eval x = (poly f).eval (P.eval x) := by
  unfold composePoly
  by_cases h0 : f.size = 0
  · rw [ite_eq_left h0]
    simp [poly, h0]
  · rw [ite_eq_right h0, eval_hpoly f P _ x _ le_rfl, hseq_poly f (by omega)]

theorem compose_encloses (f : Array Float) {p : Array Interval} {P : Polynomial ℝ}
    (hp : PolyEncloses p P) (hfs : f.size < 2 ^ 29) (hps : p.size < 2 ^ 29) :
    PolyEncloses (compose f p) (composePoly f P) ∧
      (compose f p).size ≤ f.size * (p.size + 1) := by
  have hfs' : f.size < 2 ^ 64 := by omega
  unfold compose composePoly
  dsimp only
  by_cases h0 : f.size = 0
  · have hz : (f.size.toUInt64 == 0) = true := by simp [h0]
    rw [ite_eq_left hz, ite_eq_left h0]
    exact ⟨⟨fun i hi => absurd hi (by simp), fun i _ => Polynomial.coeff_zero i⟩, by simp⟩
  have hz : (f.size.toUInt64 == 0) = false := size_ne_zero hfs' (by omega)
  rw [ite_eq_right (by rw [hz]; decide), ite_eq_right h0]
  have h1 := toNat_sub_one hfs' (by omega)
  have key := loop_induction (n := f.size.toUInt64 - 1)
    (init := #[point f[(f.size.toUInt64 - 1).toNat]!])
    (f := fun i q => addConst (polyMul q p) (point f[(f.size.toUInt64 - 2 - i).toNat]!))
    (fun k q => k ≤ f.size - 1 →
      PolyEncloses q (hpoly f P (f.size - 1) k) ∧ q.size ≤ (k + 1) * (p.size + 1))
    (fun _ => by
      rw [h1]
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, by simp⟩
      · have hi0 : i = 0 := by simpa using hi
        subst hi0
        simp only [hpoly, Polynomial.coeff_C_zero, List.getElem!_toArray, List.getElem!_cons_zero]
        exact encloses_point _
      · simp only [List.size_toArray, List.length_cons, List.length_nil] at hi
        simp only [hpoly, Polynomial.coeff_C, ite_eq_right (show i ≠ 0 by omega)])
    (fun k q hk hq hk' => by
      rw [h1] at hk
      obtain ⟨hq1, hq2⟩ := hq (by omega)
      have hqs : q.size ≤ f.size * (p.size + 1) := hq2.trans (Nat.mul_le_mul_right _ (by omega))
      have hbound : f.size * (p.size + 1) < 2 ^ 59 := by
        calc f.size * (p.size + 1) ≤ 2 ^ 29 * 2 ^ 29 := Nat.mul_le_mul (by omega) (by omega)
          _ < 2 ^ 59 := by norm_num
      have hm := polyMul_encloses hq1 hp (by omega)
      have hms := polyMul_size_le q p (by omega)
      rw [toNat_sub_two hfs' (by omega)]
      refine ⟨?_, ?_⟩
      · have := addConst_encloses hm (encloses_point f[f.size - 2 - k]!) (by omega)
        simp only [hpoly]
        rwa [show f.size - 1 - 1 - k = f.size - 2 - k by omega]
      · have := addConst_size_le (polyMul q p) (point f[f.size - 2 - k]!) (by omega)
        nlinarith)
  have e : hpoly f P (f.size - 1) (f.size.toUInt64 - 1).toNat =
      hpoly f P (f.size - 1) (f.size - 1) := by rw [h1]
  rw [← e]
  obtain ⟨k1, k2⟩ := key h1.le
  exact ⟨k1, k2.trans (le_of_eq (by rw [h1, Nat.sub_add_cancel (by omega)]))⟩

/-! ### Evaluation -/

/-- The state of `evalI` after `k` steps over `a[0], …, a[n]`. -/
def eIstate (a : Array Interval) (X : Interval) (n : ℕ) : ℕ → Interval
  | 0 => a[n]!
  | k + 1 => add (mul X (eIstate a X n k)) a[n - 1 - k]!

theorem evalI_eq (a : Array Interval) (X : Interval) (h0 : 0 < a.size) (h : a.size < 2 ^ 64) :
    evalI a X = eIstate a X (a.size - 1) (a.size - 1) := by
  have hne := size_ne_zero h h0
  have h1 := toNat_sub_one h h0
  simp only [evalI, hne, Bool.false_eq_true, ite_false]
  rw [h1]
  have hl := loop_induction (n := a.size.toUInt64 - 1) (init := a[a.size - 1]!)
    (f := fun i acc => add (mul X acc) a[(a.size.toUInt64 - 2 - i).toNat]!)
    (fun k s => s = eIstate a X (a.size - 1) k) rfl (fun k s hk hs => by
      rw [h1] at hk
      subst hs
      simp only [eIstate]
      rw [toNat_sub_two h (by omega), show a.size - 2 - k = a.size - 1 - 1 - k by omega])
  rw [h1] at hl
  exact hl

theorem evalI_encloses {a : Array Interval} {P : Polynomial ℝ} (ha : PolyEncloses a P)
    (hs : a.size < 2 ^ 64) {X : Interval} {x : ℝ} (hX : Encloses X x) :
    Encloses (evalI a X) (P.eval x) := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    simp only [evalI, hz, beq_self_eq_true, ite_true]
    rw [eq_zero_of_size_zero ha h0, Polynomial.eval_zero]
    exact point_zero_encloses
  rw [evalI_eq a X h0 hs]
  have hstate : ∀ k ≤ a.size - 1,
      Encloses (eIstate a X (a.size - 1) k) (hseq (fun i => P.coeff i) (a.size - 1) x k) := by
    intro k
    induction k with
    | zero => intro _; rw [hseq_zero]; exact ha.1 _ (by omega)
    | succ k ih =>
      intro hk
      rw [hseq_succ _ _ _ (by omega)]
      exact encloses_add (encloses_mul hX (ih (by omega))) (ha.1 _ (by omega))
  have hev : P.eval x = hseq (fun i => P.coeff i) (a.size - 1) x (a.size - 1) := by
    rw [hseq_full, Nat.sub_add_cancel h0]
    refine Polynomial.eval_eq_sum_range' ?_ x
    have : P.natDegree ≤ a.size - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ha.2 N (by omega)
    omega
  rw [hev]
  exact hstate _ le_rfl

end Library.Numerics.Trajectory
