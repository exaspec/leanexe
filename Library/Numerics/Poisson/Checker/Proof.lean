module

public import Library.Numerics.Poisson.Checker.Spec
public import Library.Numerics.Poisson.Checker.Accept
public import Library.Numerics.Interval.Cells.Proof
public import LeanExe.ProofKit.F64UpperWord

@[expose] public section

/-!
The native checker against `CheckSpec`.  The intervals that `residualCoeff` builds enclose the
coefficients of the residual `-v'' - a` (`coeffs_enclose`), so the interval of `nodeI` encloses the
residual at a node (`nodeI_encloses`) and a nonnegative `slopeOn` bounds its derivative on a cell
(`slopeOn_bound`), both by `hornerC_residual`.  With these, the residual meets the certificate
`Fits` of the cell family on the checker's mesh (`fits_polynomial`), so `regionBound_sound`
encloses it on `[x₀, xₙ] = [0, L]` and `slope_sound` bounds its magnitude.  A nonnegative `gap`
bounds a boundary error by the polynomial family's `hornerI_encloses`, `finish` bounds
`δ + L² ε / 8` from above, and from these bounds `polynomial_certificate` of the Poisson family
bounds the distance to the exact solution (`poissonCheck_sound`).  The coefficient arrays have
fewer than `2^52` elements, so that the conversions of the factors `k + 2` and `k + 1` are exact,
and the mesh fewer than `2^63`.
-/

namespace Library.Numerics.Poisson.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Cells
open LeanExe.Dialect
open Library.Numerics.Polynomial (poly encloses_point Bounded point_bounded)
open _root_.Polynomial

set_option exponentiation.threshold 4096

/-! ### Literals -/

theorem two_value : Finite (2.0 : Float).toBits ∧ value (2.0 : Float).toBits = 2 := by
  have hb : (2.0 : Float).toBits = 0x4000000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4000000000000000 = 2 ^ 1075 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

theorem eighth_value : Finite (0.125 : Float).toBits ∧ value (0.125 : Float).toBits = 1 / 8 := by
  have hb : (0.125 : Float).toBits = 0x3FC0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FC0000000000000 = 2 ^ 1071 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

/-! ### Slope bounds, node intervals, and boundary errors -/

/-- A nonnegative `slope d` comes from an accepted `d` with finite ordered ends. -/
theorem proper_of_slope {d : Interval} (h : (0.0 : Float) ≤ Cells.slope d) : Proper d := by
  by_contra hp
  have hs : Cells.slope d = -1.0 := by
    unfold Cells.slope
    rw [ite_eq_right fun hc => hp ((proper_iff d).mp hc)]
  rw [hs] at h
  exact absurd h (by decide +kernel)

theorem slope_bound {d : Interval} (h : (0.0 : Float) ≤ Cells.slope d) :
    Finite (Cells.slope d).toBits ∧ 0 ≤ value (Cells.slope d).toBits ∧
      ∀ y, Encloses d y → |y| ≤ value (Cells.slope d).toBits := by
  have hp := proper_of_slope h
  obtain ⟨hf, -, hy⟩ := (slope_sound d).1 hp
  exact ⟨hf, (zero_le_iff hf).mp h, fun y hy' => hy y (hy' hp.1)⟩

/-- The coefficient intervals of the program enclose the residual's coefficients. -/
theorem coeffs_enclose {a v : Array Float} (ha : a.size < 2 ^ 52) (hv : v.size < 2 ^ 52) :
    CoeffsEnclose (LeanExe.build (residualSize a v) fun k => residualCoeff a v k) a v ∧
      (LeanExe.build (residualSize a v) fun k => residualCoeff a v k).size < 2 ^ 53 := by
  have sa : a.size.toUInt64.toNat = a.size := size_word (by omega)
  have sv : v.size.toUInt64.toNat = v.size := size_word (by omega)
  have hm : (residualSize a v).toNat = max a.size (v.size - 2) := by
    unfold residualSize
    by_cases h : a.size.toUInt64 + 2 < v.size.toUInt64
    · rw [ite_eq_left h]
      have h' : a.size + 2 < v.size := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, sa, sv] at h
        simp only [UInt64.reduceToNat] at h
        omega
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, sv]; simp; omega), sv]
      simp only [UInt64.reduceToNat]
      omega
    · rw [ite_eq_right h, sa]
      have h' : ¬a.size + 2 < v.size := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, sa, sv] at h
        simp only [UInt64.reduceToNat] at h
        omega
      omega
  have hsz : (LeanExe.build (residualSize a v) fun k => residualCoeff a v k).size =
      max a.size (v.size - 2) := by
    rw [build_size, hm]
  refine ⟨⟨by rw [hsz]; omega, by rw [hsz]; omega, fun i hi => ?_⟩, by rw [hsz]; omega⟩
  rw [hsz] at hi
  rw [build_get (by rw [hm]; exact hi)]
  exact residualCoeff_encloses a v (by omega) (by omega) (by omega)

/-- The interval of `nodeI` encloses the residual at the node. -/
theorem nodeI_encloses {R : Array Interval} {a v : Array Float} (hR : CoeffsEnclose R a v)
    (hs : R.size < 2 ^ 64) (t : Float) :
    Encloses (nodeI R t) ((residual a v).eval (value t.toBits)) :=
  (hornerC_residual hR hs (point t) (encloses_point t)).1

/-- A nonnegative `slopeOn R l r` is finite and bounds the derivative of the residual on
`[l, r]`. -/
theorem slopeOn_bound {R : Array Interval} {a v : Array Float} (hR : CoeffsEnclose R a v)
    (hs : R.size < 2 ^ 64) {l r : Float} (h : (0.0 : Float) ≤ slopeOn R l r) :
    Finite (slopeOn R l r).toBits ∧ 0 ≤ value (slopeOn R l r).toBits ∧
      ∀ t, value l.toBits ≤ t → t ≤ value r.toBits →
        |(residual a v).derivative.eval t| ≤ value (slopeOn R l r).toBits := by
  obtain ⟨hf, h0, hy⟩ := slope_bound h
  refine ⟨hf, h0, fun t h1 h2 => hy _ ?_⟩
  have hX : Encloses (make l r) t := fun hs => (make_sound hs).2.2.2 t h1 h2
  exact (hornerC_residual hR hs (make l r) hX).2

/-- A nonnegative `gap v t g` is finite and bounds `|v(t) - g|`. -/
theorem gap_bound {v : Array Float} (hv : v.size < 2 ^ 64) {t g : Float}
    (h : (0.0 : Float) ≤ gap v t g) :
    Finite (gap v t g).toBits ∧
      |(poly v).eval (value t.toBits) - value g.toBits| ≤ value (gap v t g).toBits := by
  obtain ⟨hf, -, hy⟩ := slope_bound h
  exact ⟨hf, hy _ (encloses_sub (Library.Numerics.Polynomial.hornerI_encloses v (point t) hv
    (encloses_point t)) (encloses_point g))⟩

/-! ### The input check -/

theorem coeffsOk_iff {a : Array Float} (h : a.size < 2 ^ 63) :
    coeffsOk a = true ↔ ∀ i < a.size, Finite a[i]!.toBits := by
  unfold coeffsOk
  rw [loop_and_iff, size_word h]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [idx (by omega), finite_iff]

/-- A nondecreasing finite sequence of node values rises from its first to its last. -/
theorem val_mono {x : Array Float} {n : ℕ} (hx : ∀ i, i + 1 ≤ n → val x i ≤ val x (i + 1)) :
    ∀ j ≤ n, val x 0 ≤ val x j := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih => intro hj; exact (ih (by omega)).trans (hx j hj)

theorem meshOk_iff {x : Array Float} {L : Float} (hx : x.size < 2 ^ 63) (hL : Finite L.toBits) :
    meshOk x L = true ↔
      2 ≤ x.size ∧ (∀ j < x.size, Finite x[j]!.toBits) ∧
        (∀ i, i + 1 < x.size → val x i ≤ val x (i + 1)) ∧ val x 0 = 0 ∧
        val x (x.size - 1) = value L.toBits := by
  have hs := size_word hx
  have h2 : ((2 : UInt64) ≤ x.size.toUInt64) ↔ 2 ≤ x.size := by
    rw [UInt64.le_iff_toNat_le, hs]; rfl
  unfold meshOk
  dsimp only
  by_cases hn : (2 : UInt64) ≤ x.size.toUInt64
  swap
  · rw [ite_eq_right hn]
    exact ⟨fun h => absurd h (by decide), fun h => absurd (h2.mpr h.1) hn⟩
  rw [ite_eq_left hn]
  simp only [Bool.and_eq_true]
  simp only [finite_iff]
  simp only [UInt64.toNat_zero]
  constructor
  · rintro ⟨⟨⟨f0, e0⟩, eL⟩, hl⟩
    have hn' := h2.mp hn
    have h1 : (x.size.toUInt64 - 1).toNat = x.size - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega), hs]; rfl
    rw [loop_and_iff, h1] at hl
    have step : ∀ k < x.size - 1, Finite x[k + 1]!.toBits ∧ x[k]! ≤ x[k + 1]! := by
      intro k hk
      have := hl k hk
      simp only [Bool.and_eq_true] at this
      simp only [finite_iff] at this
      simp only [decide_eq_true_eq] at this
      rw [idx1 (by omega), idx (by omega)] at this
      exact this
    have fin : ∀ j < x.size, Finite x[j]!.toBits := by
      intro j hj
      rcases j with _ | j
      · exact f0
      · exact (step j (by omega)).1
    refine ⟨hn', fin, fun i hi => ?_, ?_, ?_⟩
    · exact (le_iff_value (fin i (by omega)) (fin (i + 1) hi)).mp (step i (by omega)).2
    · have := (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ f0 zero_lit_value.1).mp e0
      unfold val
      rw [this, zero_lit_value.2]
    · rw [h1] at eL
      exact (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ (fin _ (by omega)) hL).mp eL
  · rintro ⟨hn', fin, mono, e0, eL⟩
    have h1 : (x.size.toUInt64 - 1).toNat = x.size - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega), hs]; rfl
    refine ⟨⟨⟨fin 0 (by omega), ?_⟩, ?_⟩, ?_⟩
    · refine (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ (fin 0 (by omega))
        zero_lit_value.1).mpr ?_
      rw [zero_lit_value.2]
      exact e0
    · rw [h1]
      exact (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ (fin _ (by omega)) hL).mpr eL
    · rw [loop_and_iff, h1]
      intro k hk
      simp only [Bool.and_eq_true]
      simp only [finite_iff]
      simp only [decide_eq_true_eq]
      rw [idx1 (by omega), idx (by omega)]
      exact ⟨fin (k + 1) (by omega),
        (le_iff_value (fin k (by omega)) (fin (k + 1) (by omega))).mpr (mono k (by omega))⟩

/-- The program's input check is `Valid`. -/
theorem inputOk_iff {a v x : Array Float} {L g₀ g₁ tol : Float} (ha : a.size < 2 ^ 63)
    (hv : v.size < 2 ^ 63) (hx : x.size < 2 ^ 63) :
    inputOk a v x L g₀ g₁ tol = true ↔ Valid a v x L g₀ g₁ tol := by
  unfold inputOk Valid
  simp only [Bool.and_eq_true]
  simp only [finite_iff, coeffsOk_iff ha, coeffsOk_iff hv]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨fL, pL⟩, f0⟩, f1⟩, ft⟩, ca⟩, cv⟩, m⟩
    have pL' : 0 < value L.toBits := by
      have := (lt_iff_value zero_lit_value.1 fL).mp (by simpa using pL)
      rwa [zero_lit_value.2] at this
    obtain ⟨m1, m2, m3, m4, m5⟩ := (meshOk_iff hx fL).mp m
    exact ⟨fL, pL', f0, f1, ft, ca, cv, m1, m2, m3, m4, m5⟩
  · rintro ⟨fL, pL, f0, f1, ft, ca, cv, m1, m2, m3, m4, m5⟩
    refine ⟨⟨⟨⟨⟨⟨⟨fL, ?_⟩, f0⟩, f1⟩, ft⟩, ca⟩, cv⟩, (meshOk_iff hx fL).mpr ⟨m1, m2, m3, m4, m5⟩⟩
    have : (0.0 : Float) < L :=
      (lt_iff_value zero_lit_value.1 fL).mpr (by rw [zero_lit_value.2]; exact pL)
    simpa using this

/-! ### The bound and the verdict -/

theorem residual_eval_poly (a v : Array Float) (t : ℝ) :
    (residual a v).eval t = -(poly v).derivative.derivative.eval t - (poly a).eval t := by
  simp [residual]

/-- A report of status 3 meets the relation for valid input. -/
theorem spec_three {a v x : Array Float} {L g₀ g₁ tol : Float} (hV : Valid a v x L g₀ g₁ tol)
    (hnm : ¬ModerateInput a v L g₀ g₁) : CheckSpec a v x L g₀ g₁ tol ⟨3, 0.0, 0.0, 0.0⟩ :=
  ⟨Or.inr (Or.inr (Or.inr rfl)), ⟨fun h => absurd h (by decide), fun h => absurd hV h⟩,
    fun h => by rcases h with h | h <;> exact absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ hm => absurd hm hnm,
    fun _ hm => absurd hm hnm⟩

/-- The four steps of `finish` are accepted for `L ≤ 2^100`, `ε ≤ 2^600`, and `δ ≤ 2^850`. -/
theorem finish_accepts {L eps delta : Float} (fL : Finite L.toBits) (pL : 0 < value L.toBits)
    (hL : value L.toBits ≤ 2 ^ 100) (fe : Finite eps.toBits) (he0 : 0 ≤ value eps.toBits)
    (he : value eps.toBits ≤ 2 ^ 600) (fd : Finite delta.toBits) (hd0 : 0 ≤ value delta.toBits)
    (hd : value delta.toBits ≤ 2 ^ 850) :
    ((outMul true eps 0.125).status == 0 &&
      (outMul true (outMul true eps 0.125).value L).status == 0 &&
      (outMul true (outMul true (outMul true eps 0.125).value L).value L).status == 0 &&
      (outAdd true delta (outMul true (outMul true (outMul true eps 0.125).value L).value
        L).value).status == 0) = true := by
  have hu := Library.Numerics.Polynomial.Rounding.u_nonneg
  have hη := Library.Numerics.Polynomial.Rounding.η_nonneg
  have hue := Library.Numerics.Polynomial.Rounding.u_eq
  have hηe := Library.Numerics.Polynomial.Rounding.η_eq
  obtain ⟨f8, v8⟩ := eighth_value
  have he8 : 0 ≤ value eps.toBits * (1 / 8) := mul_nonneg he0 (by norm_num)
  have h1 : (outMul true eps 0.125).status = 0 := mul_accepts true fe f8 (by
    rw [v8, abs_of_nonneg he8, hue, hηe]; nlinarith)
  obtain ⟨-, -, fp1, s1, d1⟩ := mul_step h1
  rw [v8, abs_of_nonneg he8] at d1
  simp only [ite_true] at s1
  rw [v8] at s1
  have bp1 : |value (outMul true eps 0.125).value.toBits| ≤ 2 ^ 600 := by
    rw [abs_le]; constructor <;> nlinarith [abs_le.mp d1]
  have h2 : (outMul true (outMul true eps 0.125).value L).status = 0 := mul_accepts true fp1 fL (by
    rw [abs_mul, abs_of_pos pL, hue, hηe]
    have := mul_le_mul bp1 hL pL.le (by positivity)
    nlinarith)
  obtain ⟨-, -, fp2, -, d2⟩ := mul_step h2
  rw [abs_mul, abs_of_pos pL] at d2
  have m1 := mul_le_mul bp1 hL pL.le (by positivity)
  have bp2 : |value (outMul true (outMul true eps 0.125).value L).value.toBits| ≤ 2 ^ 701 := by
    have := abs_sub_abs_le_abs_sub
      (value (outMul true (outMul true eps 0.125).value L).value.toBits)
      (value (outMul true eps 0.125).value.toBits * value L.toBits)
    rw [abs_mul, abs_of_pos pL] at this
    nlinarith
  have h3 : (outMul true (outMul true (outMul true eps 0.125).value L).value L).status = 0 :=
    mul_accepts true fp2 fL (by
      rw [abs_mul, abs_of_pos pL, hue, hηe]
      have := mul_le_mul bp2 hL pL.le (by positivity)
      nlinarith)
  obtain ⟨-, -, fp3, -, d3⟩ := mul_step h3
  have bp3 : |value (outMul true (outMul true (outMul true eps 0.125).value L).value
      L).value.toBits| ≤ 2 ^ 802 := by
    have := abs_sub_abs_le_abs_sub (value (outMul true (outMul true (outMul true eps 0.125).value
      L).value L).value.toBits) (value (outMul true (outMul true eps 0.125).value L).value.toBits *
        value L.toBits)
    rw [abs_mul, abs_of_pos pL] at this d3
    have := mul_le_mul bp2 hL pL.le (by positivity)
    nlinarith
  have h4 : (outAdd true delta (outMul true (outMul true (outMul true eps 0.125).value L).value
      L).value).status = 0 := add_accepts true fd fp3 (by
    rw [hue]
    have := abs_add_le (value delta.toBits) (value (outMul true (outMul true (outMul true eps
      0.125).value L).value L).value.toBits)
    rw [abs_of_nonneg hd0] at this
    nlinarith)
  simp only [h1, h2, h3, h4, beq_self_eq_true, Bool.and_self]

/-- The bound of four steps rounded upward, each within a relative `2^-51` and an absolute `2^-1073`
of its exact result, from `ε / 8`, `(ε / 8) L`, `(ε / 8) L L`, and `δ + ε L² / 8`. -/
theorem finish_upper {e l d P1 P2 P3 B : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (hd : 0 ≤ d)
    (h1 : P1 ≤ (1 + 1 / 2 ^ 51) * (e * (1 / 8)) + 1 / 2 ^ 1073)
    (h2 : P2 ≤ (1 + 1 / 2 ^ 51) * (P1 * l) + 1 / 2 ^ 1073)
    (h3 : P3 ≤ (1 + 1 / 2 ^ 51) * (P2 * l) + 1 / 2 ^ 1073)
    (hb : B ≤ (1 + 1 / 2 ^ 51) * (d + P3) + 1 / 2 ^ 1074) :
    B ≤ (1 + 1 / 2 ^ 48) * (d + l ^ 2 / 8 * e) + (1 + l + l ^ 2) / 2 ^ 1070 := by
  have k : (0 : ℝ) ≤ 1 + 1 / 2 ^ 51 := by positivity
  have h2' := h2.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 hl) k) le_rfl)
  have h3' := h3.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h2' hl) k) le_rfl)
  have hb' := hb.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl h3') k) le_rfl)
  have hel : 0 ≤ e * l ^ 2 := by positivity
  have hl2 : 0 ≤ l ^ 2 := by positivity
  nlinarith [hb', hel, hl, hd, hl2]

/-- The accepted steps of `finish` give a finite bound at least `δ + L² ε / 8` and at most
`(1 + 2^-48) (δ + L² ε / 8) + (1 + L + L²) 2^-1070` for nonnegative `L`, `ε`, and `δ`. -/
theorem finish_bounds {L eps delta : Float} (hl : 0 ≤ value L.toBits)
    (he0 : 0 ≤ value eps.toBits) (hd0 : 0 ≤ value delta.toBits)
    (hok : ((outMul true eps 0.125).status == 0 &&
        (outMul true (outMul true eps 0.125).value L).status == 0 &&
        (outMul true (outMul true (outMul true eps 0.125).value L).value L).status == 0 &&
        (outAdd true delta (outMul true (outMul true (outMul true eps 0.125).value L).value
          L).value).status == 0) = true) :
    Finite (outAdd true delta (outMul true (outMul true (outMul true eps 0.125).value L).value
      L).value).value.toBits ∧
    value delta.toBits + value L.toBits ^ 2 / 8 * value eps.toBits ≤
      value (outAdd true delta (outMul true (outMul true (outMul true eps 0.125).value L).value
      L).value).value.toBits ∧
    value (outAdd true delta (outMul true (outMul true (outMul true eps 0.125).value L).value
      L).value).value.toBits ≤ (1 + 1 / 2 ^ 48) *
      (value delta.toBits + value L.toBits ^ 2 / 8 * value eps.toBits) +
      (1 + value L.toBits + value L.toBits ^ 2) / 2 ^ 1070 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain ⟨-, -, -, s1, d1⟩ := mul_step h1
  obtain ⟨-, -, -, s2, d2⟩ := mul_step h2
  obtain ⟨-, -, -, s3, d3⟩ := mul_step h3
  obtain ⟨-, -, fb, s4, d4⟩ := add_step h4
  simp only [ite_true] at s1 s2 s3 s4
  rw [eighth_value.2] at s1 d1
  have he8 : 0 ≤ value eps.toBits * (1 / 8) := by positivity
  have hP1 := he8.trans s1
  have hP1l := mul_nonneg hP1 hl
  have hP2 := hP1l.trans s2
  have hP2l := mul_nonneg hP2 hl
  have hP3 := hP2l.trans s3
  rw [abs_of_nonneg he8] at d1
  rw [abs_of_nonneg hP1l] at d2
  rw [abs_of_nonneg hP2l] at d3
  rw [abs_of_nonneg (add_nonneg hd0 hP3)] at d4
  refine ⟨fb, ?_, finish_upper (P1 := value (outMul true eps 0.125).value.toBits)
    (P2 := value (outMul true (outMul true eps 0.125).value L).value.toBits)
    (P3 := value (outMul true (outMul true (outMul true eps 0.125).value L).value L).value.toBits)
    he0 hl hd0 (by linarith [(abs_le.mp d1).2]) (by linarith [(abs_le.mp d2).2])
    (by linarith [(abs_le.mp d3).2]) (by linarith [(abs_le.mp d4).2])⟩
  have l1 := mul_le_mul_of_nonneg_right s1 hl
  have l2 := mul_le_mul_of_nonneg_right (l1.trans s2) hl
  nlinarith [l1, l2, s3, s4]

theorem residualMagnitude_nonneg (a v : Array Float) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ residualMagnitude a v w := by
  unfold residualMagnitude
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  have := coeffBound_nonneg a v k
  positivity

theorem candidateMagnitude_nonneg (v : Array Float) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ candidateMagnitude v w := by
  unfold candidateMagnitude Library.Numerics.Polynomial.raisedSum
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  have := abs_nonneg (value v[i]!.toBits)
  positivity

/-- Under `ModerateInput`, `residualCeiling ≤ 2^600` and `boundaryCeiling ≤ 2^850`, the
magnitudes at which `finish` accepts. -/
theorem ceilings_le {a v : Array Float} {L g₀ g₁ : Float} (hL0 : 0 ≤ value L.toBits)
    (hm : ModerateInput a v L g₀ g₁) :
    residualCeiling a v L ≤ 2 ^ 600 ∧ boundaryCeiling v L g₀ g₁ ≤ 2 ^ 850 := by
  obtain ⟨hL, hM, hC, hg0, hg1⟩ := hm
  have hD0 := residualMagnitude_nonneg a v (zero_le_one.trans (le_max_left 1 (value L.toBits)))
  have hC0 := candidateMagnitude_nonneg v (zero_le_one.trans (le_max_left 1 (value L.toBits)))
  constructor
  · unfold residualCeiling
    set D := residualMagnitude a v (max 1 (value L.toBits))
    have h1 : D * value L.toBits ≤ 2 ^ 440 * 2 ^ 100 := mul_le_mul hM hL hL0 (by norm_num)
    have : (D + 1) / 2 ^ 1072 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  · unfold boundaryCeiling
    have hg : max |value g₀.toBits| |value g₁.toBits| ≤ 2 ^ 800 := max_le hg0 hg1
    have hg' : 0 ≤ max |value g₀.toBits| |value g₁.toBits| :=
      (abs_nonneg _).trans (le_max_left _ _)
    nlinarith

/-- `finish` meets the relation when `ε` bounds the residual on `[0, L]` and `δ` both boundary
errors, and, under `ModerateInput`, `ε` and `δ` lie within `residualCeiling` and
`boundaryCeiling`. -/
theorem finish_spec {a v x : Array Float} {L g₀ g₁ tol eps delta : Float}
    (hV : Valid a v x L g₀ g₁ tol) (fe : Finite eps.toBits) (fd : Finite delta.toBits)
    (hr : ∀ t ∈ Set.Icc 0 (value L.toBits), |(residual a v).eval t| ≤ value eps.toBits)
    (h₀ : |(poly v).eval 0 - value g₀.toBits| ≤ value delta.toBits)
    (h₁ : |(poly v).eval (value L.toBits) - value g₁.toBits| ≤ value delta.toBits)
    (hceil : ModerateInput a v L g₀ g₁ →
      value eps.toBits ≤ residualCeiling a v L ∧ value delta.toBits ≤ boundaryCeiling v L g₀ g₁) :
    CheckSpec a v x L g₀ g₁ tol (finish L tol eps delta) := by
  have hV' := hV
  obtain ⟨-, pL, -, -, ft, -⟩ := hV'
  have he0 : 0 ≤ value eps.toBits := (abs_nonneg _).trans (hr 0 ⟨le_rfl, pL.le⟩)
  have hd0 : 0 ≤ value delta.toBits := (abs_nonneg _).trans h₀
  have hr' : ∀ t ∈ Set.Icc 0 (value L.toBits),
      |-(poly v).derivative.derivative.eval t - (poly a).eval t| ≤ value eps.toBits :=
    fun t ht => by rw [← residual_eval_poly]; exact hr t ht
  obtain ⟨u, hu, huniq, hbd⟩ := polynomial_certificate (poly a) (poly v) pL
    (fun t ht => hr' t ⟨ht.1.le, ht.2.le⟩) h₀ h₁
  unfold finish
  dsimp only
  have facts := finish_bounds (L := L) (eps := eps) (delta := delta) pL.le he0 hd0
  split_ifs with hok ht
  · obtain ⟨fb, lo, hi⟩ := facts hok
    refine ⟨Or.inl rfl, ⟨fun h => absurd (show (0 : UInt64) = 1 from h) (by decide),
      fun h => absurd hV h⟩,
      fun _ => ⟨fb, fe, fd, hr', h₀, h₁, lo, hi, u, hu, huniq, fun t ht => (hbd t ht).trans lo⟩,
      fun _ => (le_iff_value fb ft).mp ht,
      fun h => absurd (show (0 : UInt64) = 2 from h) (by decide), fun _ _ => Or.inl rfl,
      fun _ hm => hceil hm⟩
  · obtain ⟨fb, lo, hi⟩ := facts hok
    refine ⟨Or.inr (Or.inr (Or.inl rfl)),
      ⟨fun h => absurd (show (2 : UInt64) = 1 from h) (by decide), fun h => absurd hV h⟩,
      fun _ => ⟨fb, fe, fd, hr', h₀, h₁, lo, hi, u, hu, huniq, fun t ht => (hbd t ht).trans lo⟩,
      fun h => absurd (show (2 : UInt64) = 0 from h) (by decide), fun _ => ?_,
      fun _ _ => Or.inr rfl, fun _ hm => hceil hm⟩
    exact lt_of_not_ge fun h => ht ((le_iff_value fb ft).mpr h)
  · apply spec_three hV
    intro hm
    apply hok
    have hL := hm.1
    obtain ⟨he, hd⟩ := hceil hm
    obtain ⟨c1, c2⟩ := ceilings_le pL.le hm
    obtain ⟨fL, -⟩ := hV
    exact finish_accepts fL pL hL fe he0 (he.trans c1) fd hd0 (hd.trans c2)

/-! ### Acceptance -/

/-- The nodes of a valid mesh lie in `[0, L]`. -/
theorem node_range {a v x : Array Float} {L g₀ g₁ tol : Float} (hV : Valid a v x L g₀ g₁ tol) :
    ∀ j < x.size, 0 ≤ val x j ∧ val x j ≤ value L.toBits := by
  obtain ⟨-, -, -, -, -, -, -, h2, -, mono, x0, xL⟩ := hV
  have up : ∀ i j, i ≤ j → j < x.size → val x i ≤ val x j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih => exact fun hj => (ih (by omega)).trans (mono j hj)
  intro j hj
  exact ⟨x0 ▸ up 0 j (Nat.zero_le _) hj, xL ▸ up j (x.size - 1) (by omega) (by omega)⟩

theorem residualSize_toNat {a v : Array Float} (ha : a.size < 2 ^ 52) (hv : v.size < 2 ^ 52) :
    (residualSize a v).toNat = rsize a v := by
  have sa : a.size.toUInt64.toNat = a.size := size_word (by omega)
  have sv : v.size.toUInt64.toNat = v.size := size_word (by omega)
  unfold residualSize rsize
  by_cases h : a.size.toUInt64 + 2 < v.size.toUInt64
  · rw [ite_eq_left h]
    have h' : a.size + 2 < v.size := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, sa, sv] at h
      simp only [UInt64.reduceToNat] at h
      omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, sv]; simp; omega), sv]
    simp only [UInt64.reduceToNat]
    omega
  · rw [ite_eq_right h, sa]
    have h' : ¬a.size + 2 < v.size := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, sa, sv] at h
      simp only [UInt64.reduceToNat] at h
      omega
    omega

/-- Each coefficient bound is at most half of `residualMagnitude` for `w ≥ 1`. -/
theorem coeffBound_le (a v : Array Float) {w : ℝ} (hw : 1 ≤ w) {i : ℕ} (hi : i < rsize a v) :
    coeffBound a v i ≤ residualMagnitude a v w / 2 := by
  unfold residualMagnitude
  have hc := coeffBound_nonneg a v i
  have hwi : 1 ≤ w ^ i := one_le_pow₀ hw
  have hterm : coeffBound a v i ≤ ((i : ℝ) + 1) * (coeffBound a v i + 1 / 2 ^ 1072) * w ^ i := by
    have h1 : 1 ≤ ((i : ℝ) + 1) * w ^ i := by
      have : (1 : ℝ) ≤ (i : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
      nlinarith
    have hc1 : (0 : ℝ) ≤ coeffBound a v i + 1 / 2 ^ 1072 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hc1]
  have hsum := Finset.single_le_sum (s := Finset.range (rsize a v))
    (f := fun k : ℕ => ((k : ℝ) + 1) * (coeffBound a v k + 1 / 2 ^ 1072) * w ^ k)
    (fun k _ => by
      have := coeffBound_nonneg a v k; have : (0 : ℝ) ≤ w := (by linarith); positivity)
    (Finset.mem_range.mpr hi)
  have hpow : (1 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ (2 * rsize a v) := one_le_pow₀ (by norm_num)
  have hS : 0 ≤ ∑ k ∈ Finset.range (rsize a v),
      ((k : ℝ) + 1) * (coeffBound a v k + 1 / 2 ^ 1072) * w ^ k := le_trans (by
        have := coeffBound_nonneg a v i; have : (0 : ℝ) ≤ w := (by linarith); positivity) hsum
  nlinarith

/-- The program's coefficient intervals, under `residualMagnitude ≤ 2^440`, are bounded by
`coeffBound`, and their number is `rsize a v`. -/
theorem coeffs_bounded {a v : Array Float} (ha : a.size < 2 ^ 52) (hv : v.size < 2 ^ 52)
    (fa : ∀ i < a.size, Finite a[i]!.toBits) (fv : ∀ i < v.size, Finite v[i]!.toBits) {w : ℝ}
    (hw : 1 ≤ w) (hM : residualMagnitude a v w ≤ 2 ^ 440) :
    (LeanExe.build (residualSize a v) fun k => residualCoeff a v k).size = rsize a v ∧
      ∀ i < (LeanExe.build (residualSize a v) fun k => residualCoeff a v k).size,
        Bounded (LeanExe.build (residualSize a v) fun k => residualCoeff a v k)[i]!
          (coeffBound a v i) := by
  have hm := residualSize_toNat ha hv
  have hsz : (LeanExe.build (residualSize a v) fun k => residualCoeff a v k).size = rsize a v := by
    rw [build_size, hm]
  refine ⟨hsz, fun i hi => ?_⟩
  rw [hsz] at hi
  rw [build_get (by rw [hm]; exact hi)]
  have hr : rsize a v ≤ max a.size (v.size - 2) := le_rfl
  refine residualCoeff_bounded a v (by omega) (by omega) fa fv (by unfold rsize at hi; omega) ?_
  have := coeffBound_le a v hw hi
  linarith

theorem make_bounded {l r : Float} {W : ℝ} (fl : Finite l.toBits) (fr : Finite r.toBits)
    (hle : value l.toBits ≤ value r.toBits) (bl : |value l.toBits| ≤ W)
    (br : |value r.toBits| ≤ W) : Bounded (make l r) W := by
  have h1 : (finite l && finite r) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨(finite_iff l).mpr fl, (finite_iff r).mpr fr⟩
  have h2 : l ≤ r := (le_iff_value fl fr).mpr hle
  unfold make
  rw [ite_eq_left h1, ite_eq_left h2]
  exact ⟨rfl, fl, fr, bl, br⟩

/-- **The cells under `ModerateInput`.**  The node interval of each cell is accepted and bounded
by `D = hornerBound`, and its slope bound is a nonnegative word at most `D`. -/
theorem cell_accepts {R : Array Interval} {a v x : Array Float} {L g₀ g₁ tol : Float}
    (hV : Valid a v x L g₀ g₁ tol) (hR : CoeffsEnclose R a v) (hs : R.size < 2 ^ 64)
    (hRB : ∀ i < R.size, Bounded R[i]! (coeffBound a v i))
    (hT : hornerBound (coeffBound a v) R.size (max 1 (value L.toBits)) ≤ 2 ^ 440)
    {k : ℕ} (hk : k + 1 < x.size) :
    Bounded (nodeI R x[k]!) (hornerBound (coeffBound a v) R.size (max 1 (value L.toBits))) ∧
      (0.0 : Float) ≤ slopeOn R x[k]! x[k + 1]! ∧
      value (slopeOn R x[k]! x[k + 1]!).toBits ≤
        hornerBound (coeffBound a v) R.size (max 1 (value L.toBits)) := by
  have hr := node_range hV
  obtain ⟨-, -, -, -, -, -, -, -, fx, mono, -, -⟩ := hV
  obtain ⟨r0, r1⟩ := hr k (by omega)
  obtain ⟨s0, s1⟩ := hr (k + 1) hk
  have hB := coeffBound_nonneg a v
  have hT' : hornerBound (coeffBound a v) R.size (max 1 (value L.toBits)) ≤ 2 ^ 898 :=
    hT.trans (by norm_num)
  have b0 : |value x[k]!.toBits| ≤ value L.toBits := by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ value x[k]!.toBits from r0)]; exact r1
  have b1 : |value x[k + 1]!.toBits| ≤ value L.toBits := by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ value x[k + 1]!.toBits from s0)]; exact s1
  have hP : Bounded (point x[k]!) (value L.toBits) := (point_bounded (fx k (by omega))).mono b0
  have hX : Bounded (make x[k]! x[k + 1]!) (value L.toBits) :=
    make_bounded (fx k (by omega)) (fx (k + 1) hk) (mono k hk) b0 b1
  refine ⟨(hornerC_bounded R _ hs hP hB hRB hT').1, ?_⟩
  obtain ⟨hs2, fl, fh, bl, bh⟩ := (hornerC_bounded R _ hs hX hB hRB hT').2
  have hXe : Encloses (make x[k]! x[k + 1]!) (val x k) := fun h =>
    (make_sound h).2.2.2 _ le_rfl (mono k hk)
  obtain ⟨-, -, -, c1, c2⟩ := (hornerC_residual hR hs _ hXe).2 hs2
  have hPr : Proper (hornerC R (make x[k]! x[k + 1]!)).2 := ⟨hs2, fl, fh, c1.trans c2⟩
  obtain ⟨fsl, vsl, -⟩ := (slope_sound _).1 hPr
  unfold slopeOn
  have hv0 : 0 ≤ value (Cells.slope (hornerC R (make x[k]! x[k + 1]!)).2).toBits := by
    rw [vsl]
    have := c1.trans c2
    rcases le_total 0 (value _) with h | h
    · exact le_max_of_le_right h
    · exact le_max_of_le_left (by linarith)
  refine ⟨(zero_le_iff fsl).mpr hv0, ?_⟩
  rw [vsl]
  exact max_le (by linarith [(abs_le.mp bl).1]) (abs_le.mp bh).2

/-- **The boundary errors under `ModerateInput`.**  `gap v t g` is a nonnegative word at most
`(1 + 2^-51)(candidateMagnitude v (max 1 W) + |g|) + 2^-1074` for `|t| ≤ W`,
`candidateMagnitude v (max 1 W) ≤ 2^800`, and `|g| ≤ 2^800`. -/
theorem gap_accepts {v : Array Float} (hv : v.size < 2 ^ 64)
    (fv : ∀ i < v.size, Finite v[i]!.toBits) {t g : Float} {W : ℝ} (ft : Finite t.toBits)
    (bt : |value t.toBits| ≤ W) (fg : Finite g.toBits)
    (hC : candidateMagnitude v (max 1 W) ≤ 2 ^ 800) (bg : |value g.toBits| ≤ 2 ^ 800) :
    (0.0 : Float) ≤ gap v t g ∧ value (gap v t g).toBits ≤
      (1 + 1 / 2 ^ 51) * (candidateMagnitude v (max 1 W) + |value g.toBits|) + 1 / 2 ^ 1074 := by
  have hu := Library.Numerics.Polynomial.Rounding.u_nonneg
  have hue := Library.Numerics.Polynomial.Rounding.u_eq
  have hI := Library.Numerics.Poisson.Checker.hornerI_bounded v (point t) hv
    ((Library.Numerics.Polynomial.point_bounded ft).mono bt) fv (hC.trans (by norm_num))
  have hC0 : 0 ≤ candidateMagnitude v (max 1 W) := (abs_nonneg _).trans hI.2.2.2.1
  have hS := Library.Numerics.Polynomial.sub_bounded hI
    (Library.Numerics.Polynomial.point_bounded fg)
    (by rw [hue]; nlinarith [abs_nonneg (value g.toBits)])
  obtain ⟨hs, fl, fh, bl, bh⟩ := hS
  have he := encloses_sub (Library.Numerics.Polynomial.hornerI_encloses v (point t) hv
    (encloses_point t)) (encloses_point g)
  obtain ⟨-, -, -, c1, c2⟩ := he hs
  have hPr : Proper (sub (Library.Numerics.Polynomial.hornerI v (point t)) (point g)) :=
    ⟨hs, fl, fh, c1.trans c2⟩
  obtain ⟨fsl, vsl, -⟩ := (slope_sound _).1 hPr
  unfold gap
  have hv0 : 0 ≤ value (Cells.slope (sub (Library.Numerics.Polynomial.hornerI v (point t))
      (point g))).toBits := by
    rw [vsl]
    have := c1.trans c2
    rcases le_total 0 (value _) with h | h
    · exact le_max_of_le_right h
    · exact le_max_of_le_left (by linarith)
  refine ⟨(zero_le_iff fsl).mpr hv0, ?_⟩
  rw [vsl]
  have hB : (1 + Library.Numerics.Polynomial.Rounding.u) *
      (candidateMagnitude v (max 1 W) + |value g.toBits|) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 ≤
        (1 + 1 / 2 ^ 51) * (candidateMagnitude v (max 1 W) + |value g.toBits|) + 1 / 2 ^ 1074 := by
    rw [hue]; nlinarith [abs_nonneg (value g.toBits)]
  exact max_le (by linarith [(abs_le.mp bl).1]) ((abs_le.mp bh).2.trans hB)

/-- An end of `regionBound` within `slack` of a cell's exact end whose data are bounded by `D`
over a distance in `[0, L]` lies within `(D + D L)(1 + 2^-49) + (D + 1) 2^-1072` of 0. -/
theorem end_bound {l m d D L : ℝ} (hl : |l| ≤ D) (hm : m ≤ D) (hd0 : 0 ≤ d) (hd : d ≤ L) :
    |l| + m * d + slack l m d ≤ (D + D * L) * (1 + 1 / 2 ^ 49) + (D + 1) / 2 ^ 1072 := by
  unfold slack
  have hmd : m * d ≤ D * L := mul_le_mul hm hd hd0 ((abs_nonneg l).trans hl)
  have h1 : (|l| + m * d) / 2 ^ 49 ≤ (D + D * L) / 2 ^ 49 := by gcongr
  have h2 : (m + 1) / 2 ^ 1072 ≤ (D + 1) / 2 ^ 1072 := by gcongr
  nlinarith

/-! ### The checker -/

/-- **The checker against its relation.**  For coefficient arrays of fewer than `2^52` elements and
a mesh of fewer than `2^63`, the report of `poissonCheck` meets `CheckSpec`. -/
theorem poissonCheck_sound {a v x : Array Float} {L g₀ g₁ tol : Float} (ha : a.size < 2 ^ 52)
    (hv : v.size < 2 ^ 52) (hx : x.size < 2 ^ 63) :
    CheckSpec a v x L g₀ g₁ tol (poissonCheck a v x L g₀ g₁ tol) := by
  have hvi := inputOk_iff (a := a) (v := v) (L := L) (g₀ := g₀) (g₁ := g₁) (tol := tol) (x := x)
    (by omega) (by omega) hx
  have ha' : a.size < 2 ^ 64 := by omega
  have hv' : v.size < 2 ^ 64 := by omega
  by_cases hin : inputOk a v x L g₀ g₁ tol = true
  · have hV := hvi.mp hin
    have hV' := hV
    obtain ⟨fL, pL, fg0, fg1, -, fa, fv, h2, fx, mono, x0, xL⟩ := hV'
    have hrng := node_range hV
    have hs := size_word hx
    have hn : (x.size.toUInt64 - 1).toNat = x.size - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega), hs]; rfl
    obtain ⟨hR, hRs⟩ := coeffs_enclose ha hv
    unfold poissonCheck
    rw [ite_eq_left hin]
    dsimp only
    set R := LeanExe.build (residualSize a v) fun k => residualCoeff a v k with hR_def
    have hRs' : R.size < 2 ^ 64 := by omega
    have hw1 : (1 : ℝ) ≤ max 1 (value L.toBits) := le_max_left _ _
    -- Under `ModerateInput`, the coefficient intervals are bounded and the cells accepted.
    have hmodR : ModerateInput a v L g₀ g₁ →
        R.size = rsize a v ∧ ∀ i < R.size, Bounded R[i]! (coeffBound a v i) := fun hm =>
      coeffs_bounded ha hv fa fv hw1 hm.2.1
    have hD : ModerateInput a v L g₀ g₁ →
        hornerBound (coeffBound a v) R.size (max 1 (value L.toBits)) =
          residualMagnitude a v (max 1 (value L.toBits)) := fun hm => by
      rw [(hmodR hm).1]; rfl
    have hmodCell : ModerateInput a v L g₀ g₁ → ∀ k, k + 1 < x.size →
        Bounded (nodeI R x[k]!) (residualMagnitude a v (max 1 (value L.toBits))) ∧
          (0.0 : Float) ≤ slopeOn R x[k]! x[k + 1]! ∧
          value (slopeOn R x[k]! x[k + 1]!).toBits ≤
            residualMagnitude a v (max 1 (value L.toBits)) := fun hm k hk => by
      rw [← hD hm]
      exact cell_accepts hV hR hRs' (hmodR hm).2 (by rw [hD hm]; exact hm.2.1) hk
    have hnodes : ∀ k < x.size - 1,
        (LeanExe.build (x.size.toUInt64 - 1) fun i => nodeI R x[i.toNat]!)[k]! =
          nodeI R x[k]! := by
      intro k hk
      rw [build_get (by omega), idx (by omega)]
    have hms : ∀ k < x.size - 1,
        (LeanExe.build (x.size.toUInt64 - 1) fun i =>
          slopeOn R x[i.toNat]! x[(i + 1).toNat]!)[k]! = slopeOn R x[k]! x[k + 1]! := by
      intro k hk
      rw [build_get (by omega), idx1 (by omega), idx (by omega)]
    have hloop : (LeanExe.loop (x.size.toUInt64 - 1) true fun i ok =>
        ok && ((LeanExe.build (x.size.toUInt64 - 1) fun i => nodeI R x[i.toNat]!)[i.toNat]!.status
          == 0 && decide ((0.0 : Float) ≤ (LeanExe.build (x.size.toUInt64 - 1) fun i =>
            slopeOn R x[i.toNat]! x[(i + 1).toNat]!)[i.toNat]!))) = true ↔
        ∀ k < x.size - 1, (nodeI R x[k]!).status = 0 ∧
          (0.0 : Float) ≤ slopeOn R x[k]! x[k + 1]! := by
      rw [loop_and_iff, hn]
      refine forall_congr' fun k => imp_congr_right fun hk => ?_
      rw [idx (by omega), hnodes k hk, hms k hk]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    split
    next hl =>
      have cell := hloop.mp hl
      set lo := LeanExe.build (x.size.toUInt64 - 1) fun i =>
        (LeanExe.build (x.size.toUInt64 - 1) fun i => nodeI R x[i.toNat]!)[i.toNat]!.lo
        with hlo_def
      set hi := LeanExe.build (x.size.toUInt64 - 1) fun i =>
        (LeanExe.build (x.size.toUInt64 - 1) fun i => nodeI R x[i.toNat]!)[i.toNat]!.hi
        with hhi_def
      set ms := LeanExe.build (x.size.toUInt64 - 1) fun i =>
        slopeOn R x[i.toNat]! x[(i + 1).toNat]! with hms_def
      have slo : lo.size = x.size - 1 := by rw [hlo_def, build_size, hn]
      have shi : hi.size = x.size - 1 := by rw [hhi_def, build_size, hn]
      have sms : ms.size = x.size - 1 := by rw [hms_def, build_size, hn]
      have hloi : ∀ k < x.size - 1, lo[k]! = (nodeI R x[k]!).lo := by
        intro k hk
        rw [hlo_def, build_get (by omega), idx (by omega), hnodes k hk]
      have hhii : ∀ k < x.size - 1, hi[k]! = (nodeI R x[k]!).hi := by
        intro k hk
        rw [hhi_def, build_get (by omega), idx (by omega), hnodes k hk]
      have hmsi : ∀ k < x.size - 1, ms[k]! = slopeOn R x[k]! x[k + 1]! := hms
      have node : ∀ k < x.size - 1, Contains (nodeI R x[k]!) ((residual a v).eval (val x k)) :=
        fun k hk => nodeI_encloses hR hRs' x[k]! (cell k hk).1
      have slp : ∀ k < x.size - 1, Finite ms[k]!.toBits ∧ 0 ≤ val ms k ∧
          ∀ t, val x k ≤ t → t ≤ val x (k + 1) →
            |(residual a v).derivative.eval t| ≤ val ms k := by
        intro k hk
        unfold val
        rw [hmsi k hk]
        exact slopeOn_bound hR hRs' (cell k hk).2
      have hValid : Cells.Valid x lo hi ms := by
        refine ⟨by omega, by omega, by omega, by omega, fun j hj => fx j (by omega),
          fun i hi' => ?_⟩
        obtain ⟨-, fl, fh, l1, l2⟩ := node i (by omega)
        refine ⟨mono i (by omega), ?_, ?_, ?_, (slp i (by omega)).1, (slp i (by omega)).2.1⟩
        · rw [hloi i (by omega)]; exact fl
        · rw [hhii i (by omega)]; exact fh
        · unfold val
          rw [hloi i (by omega), hhii i (by omega)]
          exact l1.trans l2
      have hFits : Fits x lo hi ms (residual a v).eval := by
        refine fits_polynomial (residual a v) (fun i hi' => ?_) (fun i hi' t h1 h2 => ?_)
        · obtain ⟨-, -, -, l1, l2⟩ := node i (by omega)
          unfold val
          rw [hloi i (by omega), hhii i (by omega)]
          exact ⟨l1, l2⟩
        · exact (slp i (by omega)).2.2 t h1 h2
      have hN : x[(x.size.toUInt64 - 1).toNat]! = x[x.size - 1]! := by rw [hn]
      have hQ : QueryOk x lo.size x[(0 : UInt64).toNat]! x[(x.size.toUInt64 - 1).toNat]! := by
        rw [hN, slo]
        refine ⟨fx 0 (by omega), fx _ (by omega), le_rfl, ?_, le_rfl⟩
        exact val_mono (n := x.size - 1) (fun i hi' => mono i (by omega)) _ le_rfl
      -- Under `ModerateInput`, the certificate meets the cell family's `Moderate`.
      have hModerate : ModerateInput a v L g₀ g₁ → Cells.Moderate x lo hi ms := by
        intro hm
        have hL := hm.1
        have hM := hm.2.1
        refine ⟨fun j hj => ?_, fun i hi' => ?_⟩
        · obtain ⟨r0, r1⟩ := hrng j (by omega)
          rw [abs_of_nonneg r0]; linarith
        · obtain ⟨hb, -, hsl⟩ := hmodCell hm i (by omega)
          obtain ⟨-, -, -, bl, bh⟩ := hb
          refine ⟨?_, ?_, ?_⟩
          · unfold val; rw [hmsi i (by omega)]; linarith
          · unfold val; rw [hloi i (by omega)]; linarith
          · unfold val; rw [hhii i (by omega)]; linarith
      obtain ⟨-, -, -, hacc, hmacc⟩ := regionBound_sound (a := x[(0 : UInt64).toNat]!)
        (b := x[(x.size.toUInt64 - 1).toNat]!) (by omega) (by omega) (by omega) (by omega)
        (x := x) (lo := lo) (hi := hi) (m := ms)
      set e := regionBound x lo hi ms x[(0 : UInt64).toNat]! x[(x.size.toUInt64 - 1).toNat]!
        with he_def
      -- Under `ModerateInput`, the boundary bounds are nonnegative words within the candidate's
      -- magnitude and the boundary value.
      have hgap0 : ModerateInput a v L g₀ g₁ →
          (0.0 : Float) ≤ gap v 0.0 g₀ ∧ value (gap v 0.0 g₀).toBits ≤ (1 + 1 / 2 ^ 51) *
            (candidateMagnitude v (max 1 (value L.toBits)) + |value g₀.toBits|) + 1 / 2 ^ 1074 :=
        fun hm =>
        gap_accepts hv' fv zero_lit_value.1 (by rw [zero_lit_value.2, abs_zero]; exact pL.le) fg0
          hm.2.2.1 hm.2.2.2.1
      have hgap1 : ModerateInput a v L g₀ g₁ →
          (0.0 : Float) ≤ gap v L g₁ ∧ value (gap v L g₁).toBits ≤ (1 + 1 / 2 ^ 51) *
            (candidateMagnitude v (max 1 (value L.toBits)) + |value g₁.toBits|) + 1 / 2 ^ 1074 :=
        fun hm =>
        gap_accepts hv' fv fL (by rw [abs_of_pos pL]) fg1 hm.2.2.1 hm.2.2.2.2
      split
      next he =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
        obtain ⟨⟨he0, hd0⟩, hd1⟩ := he
        obtain ⟨-, -, fel, feh, elh, encl, -, ⟨i, hi', hsi, hlow⟩, ⟨j, hj', hsj, hup⟩⟩ :=
          hacc he0
        -- The residual bound.
        have hP : Proper ⟨0, e.lo, e.hi⟩ := ⟨rfl, fel, feh, elh⟩
        obtain ⟨feps, veps, beps⟩ := (slope_sound ⟨0, e.lo, e.hi⟩).1 hP
        have hr : ∀ t ∈ Set.Icc 0 (value L.toBits),
            |(residual a v).eval t| ≤ value (Cells.slope ⟨0, e.lo, e.hi⟩).toBits := by
          intro t ht
          have h0' : value x[(0 : UInt64).toNat]!.toBits ≤ t := by
            rw [UInt64.toNat_zero]
            show val x 0 ≤ t
            rw [x0]
            exact ht.1
          have h1' : t ≤ value x[(x.size.toUInt64 - 1).toNat]!.toBits := by
            rw [hn]
            show t ≤ val x (x.size - 1)
            rw [xL]
            exact ht.2
          obtain ⟨c1, c2⟩ := encl _ hFits t h0' h1'
          exact beps _ ⟨rfl, fel, feh, c1, c2⟩
        -- The boundary bounds.
        obtain ⟨fd0, bd0⟩ := gap_bound hv' hd0
        obtain ⟨fd1, bd1⟩ := gap_bound hv' hd1
        rw [zero_lit_value.2] at bd0
        obtain ⟨fdm, vdm⟩ := fmax_value fd0 fd1
        -- Under `ModerateInput`, `ε ≤ residualCeiling` and `δ ≤ boundaryCeiling`.
        have hsmall : ModerateInput a v L g₀ g₁ →
            value (Cells.slope ⟨0, e.lo, e.hi⟩).toBits ≤ residualCeiling a v L ∧
              value (fmax (gap v 0.0 g₀) (gap v L g₁)).toBits ≤ boundaryCeiling v L g₀ g₁ := by
          intro hm
          have hD0 : 0 ≤ residualMagnitude a v (max 1 (value L.toBits)) := by
            have := (hmodCell hm 0 (by omega)).1.2.2.2.1
            exact (abs_nonneg _).trans this
          -- Distances of the selected cells.
          have hbL : value x[(x.size.toUInt64 - 1).toNat]!.toBits = value L.toBits := by
            rw [hn]; exact xL
          have dist : ∀ k < lo.size, 0 ≤ min (value x[(x.size.toUInt64 - 1).toNat]!.toBits)
              (val x (k + 1)) - val x k ∧ min (value x[(x.size.toUInt64 - 1).toNat]!.toBits)
              (val x (k + 1)) - val x k ≤ value L.toBits := by
            intro k hk
            rw [slo] at hk
            rw [hbL]
            obtain ⟨r0, r1⟩ := hrng k (by omega)
            obtain ⟨s0, s1⟩ := hrng (k + 1) (by omega)
            have := mono k (by omega)
            constructor
            · exact sub_nonneg.mpr (le_min r1 this)
            · have := min_le_right (value L.toBits) (val x (k + 1)); linarith
          have cellb : ∀ k < lo.size, |val lo k| ≤ residualMagnitude a v (max 1 (value L.toBits)) ∧
              0 ≤ val ms k ∧ val ms k ≤ residualMagnitude a v (max 1 (value L.toBits)) ∧
              |val hi k| ≤ residualMagnitude a v (max 1 (value L.toBits)) := by
            intro k hk
            rw [slo] at hk
            obtain ⟨hb, -, hsl⟩ := hmodCell hm k (by omega)
            obtain ⟨-, -, -, bl, bh⟩ := hb
            refine ⟨?_, (slp k hk).2.1, ?_, ?_⟩
            · unfold val; rw [hloi k hk]; exact bl
            · unfold val; rw [hmsi k hk]; exact hsl
            · unfold val; rw [hhii k hk]; exact bh
          set D := residualMagnitude a v (max 1 (value L.toBits))
          obtain ⟨di0, di1⟩ := dist i hi'
          obtain ⟨dj0, dj1⟩ := dist j hj'
          obtain ⟨li, -, mi, -⟩ := cellb i hi'
          obtain ⟨-, -, mj, hj⟩ := cellb j hj'
          have bi := end_bound li mi di0 di1
          have bj := end_bound hj mj dj0 dj1
          have hlo' := (neg_abs_le (val lo i))
          have hhi' := le_abs_self (val hi j)
          set E := (D + D * value L.toBits) * (1 + 1 / 2 ^ 49) + (D + 1) / 2 ^ 1072 with hE_def
          have elo : -E ≤ value e.lo.toBits := by linarith
          have ehi : value e.hi.toBits ≤ E := by linarith
          have elh' : value e.lo.toBits ≤ value e.hi.toBits := elh
          have hEc : E = residualCeiling a v L := by rw [hE_def]; rfl
          constructor
          · rw [veps, ← hEc]
            exact max_le (by linarith) (by linarith)
          · rw [vdm]
            unfold boundaryCeiling
            exact max_le ((hgap0 hm).2.trans (by gcongr; exact le_max_left _ _))
              ((hgap1 hm).2.trans (by gcongr; exact le_max_right _ _))
        exact finish_spec hV feps fdm hr (vdm ▸ bd0.trans (le_max_left _ _))
          (vdm ▸ bd1.trans (le_max_right _ _)) hsmall
      next he =>
        apply spec_three hV
        intro hm
        apply he
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨⟨hmacc hValid ?_ (hModerate hm), (hgap0 hm).1⟩, (hgap1 hm).1⟩
        rw [slo] at hQ ⊢
        exact hQ
    next hl =>
      apply spec_three hV
      intro hm
      apply hl
      refine hloop.mpr fun k hk => ?_
      obtain ⟨hb, hsl, -⟩ := hmodCell hm k (by omega)
      exact ⟨hb.1, hsl⟩
  · unfold poissonCheck
    rw [ite_eq_right hin]
    have hnv : ¬Valid a v x L g₀ g₁ tol := fun h => hin (hvi.mpr h)
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ => hnv, fun _ => rfl⟩,
      fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h hnv,
      fun h => absurd h hnv⟩

/-- **Acceptance.**  Valid input with `ModerateInput` gets status 0 or 2: the checker computes a
bound, and status 3 arises only outside those magnitudes. -/
theorem poissonCheck_accepts {a v x : Array Float} {L g₀ g₁ tol : Float} (ha : a.size < 2 ^ 52)
    (hv : v.size < 2 ^ 52) (hx : x.size < 2 ^ 63) (hV : Valid a v x L g₀ g₁ tol)
    (hm : ModerateInput a v L g₀ g₁) :
    (poissonCheck a v x L g₀ g₁ tol).status = 0 ∨ (poissonCheck a v x L g₀ g₁ tol).status = 2 :=
  (poissonCheck_sound ha hv hx).2.2.2.2.2.1 hV hm

/-- **The words under `ModerateInput`.**  For valid input with `ModerateInput`, the residual word
is at most `residualCeiling` and the boundary word at most `boundaryCeiling`. -/
theorem poissonCheck_words {a v x : Array Float} {L g₀ g₁ tol : Float} (ha : a.size < 2 ^ 52)
    (hv : v.size < 2 ^ 52) (hx : x.size < 2 ^ 63) (hV : Valid a v x L g₀ g₁ tol)
    (hm : ModerateInput a v L g₀ g₁) :
    value (poissonCheck a v x L g₀ g₁ tol).residual.toBits ≤ residualCeiling a v L ∧
      value (poissonCheck a v x L g₀ g₁ tol).boundary.toBits ≤ boundaryCeiling v L g₀ g₁ :=
  (poissonCheck_sound ha hv hx).2.2.2.2.2.2 hV hm

end Library.Numerics.Poisson.Checker
