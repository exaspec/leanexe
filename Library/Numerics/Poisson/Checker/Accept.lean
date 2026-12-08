module

public import Library.Numerics.Poisson.Checker.Residual
public import Library.Numerics.Polynomial.IntervalAccept

@[expose] public section

/-!
Magnitude bounds of the checker's intervals.  `Bounded I B` of the polynomial family states that
`I` is accepted with finite ends at most `B` in magnitude.  Horner's rule with interval coefficients
keeps its states bounded by `ρ^(2k) hseq` and `2 ρ^(2k) dseq` of the coefficients' bounds raised
by `2^-1072`, as the polynomial family's `hIstate_bounded` and `pIstate_bounded` prove for point
coefficients (`cIstate_value_bounded`, `cIstate_deriv_bounded`), which gives the bound
`2 (1 + 2^-51)^(2m) Σᵢ (i + 1) (Bᵢ + 2^-1072) max(1, W)^i` for both intervals of `hornerC`
(`hornerC_bounded`).  The interval of `residualCoeff a v k` is bounded by `coeffBound a v k`
(`residualCoeff_bounded`), and the polynomial family's `hornerI` by `candidateMagnitude`
(`hornerI_bounded`).
-/

namespace Library.Numerics.Poisson.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Bounds LeanExe.Dialect
open Library.Numerics.Polynomial (Bounded point_bounded mul_bounded add_bounded sub_bounded rho
  one_le_rho one_add_u_le_rho rho_le mulB_le rho_pow_le hseq hseq_zero hseq_succ dseq dseq_zero
  dseq_succ hseq_le_wsum dseq_le_wsum hseq_full dseq_full poly degree raisedSum hornerI hIstate
  hIstate_bounded hornerI_eq hseq_raised_le hseq_raised_nonneg size_ne_zero toNat_sub_one v_zero
  raised rho_bounds)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)

set_option exponentiation.threshold 4096

theorem zero_bounded : Bounded (point 0.0) 0 := by
  have hb := point_bounded (f := 0.0) (by
    rw [show (0.0 : Float).toBits = 0 from rfl]; unfold CodeLib.IEEE64.Finite; decide)
  rw [zero_lit_value.2, abs_zero] at hb
  exact hb

theorem neg_bounded {I : Interval} {B : ℝ} (h : Bounded I B) : Bounded (neg I) B := by
  obtain ⟨hs, fl, fh, bl, bh⟩ := h
  have hs' : (I.status == 0) = true := beq_iff_eq.mpr hs
  obtain ⟨f1, v1⟩ := neg_value fh
  obtain ⟨f2, v2⟩ := neg_value fl
  simp only [neg, hs', ite_true]
  exact ⟨rfl, f1, f2, by rw [v1, abs_neg]; exact bh, by rw [v2, abs_neg]; exact bl⟩

/-! ### Horner's rule with interval coefficients -/

/-- The coefficients' bounds raised by `2^-1072`. -/
noncomputable def rB (B : ℕ → ℝ) (i : ℕ) : ℝ := B i + 1 / 2 ^ 1072

theorem rB_pos {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (i : ℕ) : 1 / 2 ^ 1072 ≤ rB B i := by
  unfold rB; linarith [hB i]

theorem hseq_rB_ge {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (n : ℕ) {W : ℝ} (hW : 0 ≤ W) (k : ℕ) :
    1 / 2 ^ 1072 ≤ hseq (rB B) n W k := by
  unfold hseq
  rw [Finset.sum_range_succ']
  have h0 : 0 ≤ ∑ j ∈ Finset.range k, rB B (n - k + (j + 1)) * W ^ (j + 1) :=
    Finset.sum_nonneg fun j _ => mul_nonneg ((rB_pos hB _).trans' (by positivity)) (by positivity)
  simp only [pow_zero, mul_one, add_zero]
  linarith [rB_pos hB (n - k)]

theorem hseq_rB_nonneg {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (n : ℕ) {W : ℝ} (hW : 0 ≤ W) (k : ℕ) :
    0 ≤ hseq (rB B) n W k :=
  (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1072).trans (hseq_rB_ge hB n hW k)

theorem dseq_rB_nonneg {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (n : ℕ) {W : ℝ} (hW : 0 ≤ W) (k : ℕ) :
    0 ≤ dseq (rB B) n W k :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg j) ((rB_pos hB _).trans' (by positivity)))
      (by positivity)

/-- The value states of `hornerC` stay accepted with ends at most `ρ^(2k) hseq (rB B) n W k` while
that bound stays below `2^899`. -/
theorem cIstate_value_bounded (c : Array Interval) (X : Interval) {n : ℕ} {W : ℝ}
    (hX : Bounded X W) {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (hc : ∀ i ≤ n, Bounded c[i]! (B i))
    (hT : ∀ k ≤ n, rho ^ (2 * k) * hseq (rB B) n W k ≤ 2 ^ 899) (k : ℕ) (hk : k ≤ n) :
    Bounded (cIstate c X n k).1 (rho ^ (2 * k) * hseq (rB B) n W k) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have hu := u_nonneg
  have hρ := one_le_rho
  have hρu := one_add_u_le_rho
  have hρρ : rho ≤ rho ^ 2 := le_self_pow₀ hρ (by norm_num)
  induction k with
  | zero =>
    rw [hseq_zero, pow_zero, one_mul]
    simp only [cIstate]
    refine (hc n le_rfl).mono ?_
    unfold rB; linarith
  | succ k ih =>
    have ih := ih (by omega)
    have hsucc := hseq_succ (rB B) n W (show k < n by omega)
    have hTk := hT (k + 1) hk
    rw [hsucc] at hTk ⊢
    have hh0 := hseq_rB_nonneg hB n hW k
    obtain ⟨h, hh⟩ : ∃ h, h = hseq (rB B) n W k := ⟨_, rfl⟩
    rw [← hh] at ih hTk hh0 ⊢
    obtain ⟨m, hm⟩ : ∃ m, m = B (n - 1 - k) := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := hm ▸ hB _
    have hraise : rB B (n - 1 - k) = m + 1 / 2 ^ 1072 := by rw [hm]; rfl
    rw [hraise] at hTk ⊢
    obtain ⟨P, hPdef⟩ : ∃ P, P = rho ^ (2 * k) := ⟨_, rfl⟩
    have hP2 : rho ^ (2 * (k + 1)) = rho ^ 2 * P := by rw [hPdef, ← pow_add]; ring_nf
    rw [← hPdef] at ih
    rw [hP2] at hTk ⊢
    have hPk : 1 ≤ P := hPdef ▸ one_le_pow₀ hρ
    have hX1 : 0 ≤ W * (P * h) := by positivity
    have key : W * (P * h) + m + 1 / 2 ^ 1072 ≤ P * (W * h + (m + 1 / 2 ^ 1072)) := by
      have : m + 1 / 2 ^ 1072 ≤ P * (m + 1 / 2 ^ 1072) := le_mul_of_one_le_left (by positivity) hPk
      linarith
    have key2 : rho ^ 2 * (W * (P * h) + m + 1 / 2 ^ 1072) ≤
        rho ^ 2 * (P * (W * h + (m + 1 / 2 ^ 1072))) :=
      mul_le_mul_of_nonneg_left key (by positivity)
    have a1 := mul_le_mul_of_nonneg_right hρu hX1
    have a2 := mul_le_mul_of_nonneg_right hρρ hX1
    have hM := mul_bounded hX ih (by rw [η_eq]; nlinarith)
    have hM' := hM.mono (mulB_le hX1)
    have hpb : Bounded c[n - 1 - k]! m := hm ▸ hc (n - 1 - k) (by omega)
    have b1 := mul_le_mul_of_nonneg_right hρρ hm0
    have b2 := mul_le_mul_of_nonneg_right hρρ (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1073)
    have b3 : (1 + u) * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) ≤
        rho * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) :=
      mul_le_mul_of_nonneg_right hρu (by positivity)
    have hA := add_bounded hM' hpb (by nlinarith)
    simp only [cIstate]
    refine hA.mono ?_
    have e2 : (1 + u) * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) * (1 + 1 / 2 ^ 52) +
        1 / 2 ^ 1074 = rho * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) + 1 / 2 ^ 1074 := by
      unfold rho; ring
    rw [e2]
    have b4 : rho * (1 / 2 ^ 1073) + 1 / 2 ^ 1074 ≤ rho ^ 2 * (1 / 2 ^ 1072) := by nlinarith
    nlinarith

/-- The derivative states of `hornerC` stay accepted with ends at most `2 ρ^(2k) dseq (rB B) n W k`
while that bound stays below `2^898`. -/
theorem cIstate_deriv_bounded (c : Array Interval) (X : Interval) {n : ℕ} {W : ℝ}
    (hX : Bounded X W) {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (hc : ∀ i ≤ n, Bounded c[i]! (B i))
    (hT : ∀ k ≤ n, rho ^ (2 * k) * hseq (rB B) n W k ≤ 2 ^ 899)
    (hD : ∀ k ≤ n, 2 * rho ^ (2 * k) * dseq (rB B) n W k ≤ 2 ^ 898) (k : ℕ) (hk : k ≤ n) :
    Bounded (cIstate c X n k).2 (2 * rho ^ (2 * k) * dseq (rB B) n W k) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have hu := u_nonneg
  have hρ := one_le_rho
  have hρu := one_add_u_le_rho
  have hρρ : rho ≤ rho ^ 2 := le_self_pow₀ hρ (by norm_num)
  induction k with
  | zero =>
    rw [dseq_zero, mul_zero]
    simp only [cIstate]
    exact zero_bounded
  | succ k ih =>
    have ih := ih (by omega)
    have hPk := cIstate_value_bounded c X hX hB hc hT k (by omega)
    have hsucc := dseq_succ (rB B) n W (show k < n by omega)
    have hDk := hD (k + 1) hk
    rw [hsucc] at hDk ⊢
    have hd0 := dseq_rB_nonneg hB n hW k
    have hh1 := hseq_rB_ge hB n hW k
    obtain ⟨d, hd⟩ : ∃ d, d = dseq (rB B) n W k := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h, h = hseq (rB B) n W k := ⟨_, rfl⟩
    rw [← hd, ← hh] at hDk ⊢
    rw [← hd] at ih hd0
    rw [← hh] at hPk hh1
    obtain ⟨P, hPdef⟩ : ∃ P, P = rho ^ (2 * k) := ⟨_, rfl⟩
    have hP2 : rho ^ (2 * (k + 1)) = rho ^ 2 * P := by rw [hPdef, ← pow_add]; ring_nf
    rw [← hPdef] at ih hPk
    rw [hP2] at hDk ⊢
    have hPk1 : 1 ≤ P := hPdef ▸ one_le_pow₀ hρ
    have hX1 : 0 ≤ W * (2 * P * d) := by positivity
    have hY : 1 / 2 ^ 1072 ≤ P * h := by nlinarith
    have a1 := mul_le_mul_of_nonneg_right hρu hX1
    have a2 := mul_le_mul_of_nonneg_right hρρ hX1
    have hWd : 0 ≤ P * (W * d) := by positivity
    have hX1le : W * (2 * P * d) ≤ 2 * (rho ^ 2 * P) * (W * d + h) := by
      have : W * (2 * P * d) = 2 * (P * (W * d)) := by ring
      rw [this]
      have c1 := mul_le_mul_of_nonneg_right hρρ hWd
      have c2 : rho * (P * (W * d)) ≥ P * (W * d) := le_mul_of_one_le_left hWd hρ
      have c3 : 0 ≤ rho ^ 2 * P * h := by positivity
      nlinarith
    have hM := mul_bounded hX ih (by rw [η_eq]; nlinarith)
    have hM' := hM.mono (mulB_le hX1)
    have b1 := mul_le_mul_of_nonneg_right hρρ (by positivity : (0 : ℝ) ≤ P * h)
    have b2 : rho * (1 / 2 ^ 1073) + 1 / 2 ^ 1074 ≤ rho * (P * h) := by nlinarith
    have b3 : (1 + u) * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) ≤
        rho * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) :=
      mul_le_mul_of_nonneg_right hρu (by positivity)
    have key : rho * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) + 1 / 2 ^ 1074 ≤
        2 * (rho ^ 2 * P) * (W * d + h) := by
      have e : rho * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) + 1 / 2 ^ 1074 =
          rho ^ 2 * (2 * (P * (W * d))) + rho * (P * h) +
            (rho * (1 / 2 ^ 1073) + 1 / 2 ^ 1074) := by ring
      rw [e]
      nlinarith
    have hA := add_bounded hM' hPk (by nlinarith)
    simp only [cIstate]
    refine hA.mono ?_
    have e2 : (1 + u) * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) * (1 + 1 / 2 ^ 52) +
        1 / 2 ^ 1074 = rho * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) + 1 / 2 ^ 1074 := by
      unfold rho; ring
    rw [e2]
    exact key

/-- The bound `2 (1 + 2^-51)^(2m) Σ_{i<m} (i + 1) (Bᵢ + 2^-1072) wⁱ` of `m` coefficients. -/
noncomputable def hornerBound (B : ℕ → ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  2 * (1 + 1 / 2 ^ 51) ^ (2 * m) *
    ∑ i ∈ Finset.range m, ((i : ℝ) + 1) * (B i + 1 / 2 ^ 1072) * w ^ i

theorem hornerBound_nonneg {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ hornerBound B m w := by
  unfold hornerBound
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  have := hB i
  positivity

/-- **Bounds of `hornerC`.**  When `X` is bounded by `W` and `c[i]` by `Bᵢ`, both intervals of
`hornerC c X` are accepted and bounded by `hornerBound B c.size (max 1 W)` when that bound is at
most `2^898`. -/
theorem hornerC_bounded (c : Array Interval) (X : Interval) (hs : c.size < 2 ^ 64) {W : ℝ}
    (hX : Bounded X W) {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (hc : ∀ i < c.size, Bounded c[i]! (B i))
    (hT : hornerBound B c.size (max 1 W) ≤ 2 ^ 898) :
    Bounded (hornerC c X).1 (hornerBound B c.size (max 1 W)) ∧
      Bounded (hornerC c X).2 (hornerBound B c.size (max 1 W)) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have hH0 := hornerBound_nonneg hB c.size (zero_le_one.trans (le_max_left 1 W))
  rcases Nat.eq_zero_or_pos c.size with h0 | h0
  · have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX.1
    simp only [hornerC, hX', ite_true, h0]
    have hz := zero_bounded.mono hH0
    simp only [h0] at hz
    exact ⟨hz, hz⟩
  set n := c.size - 1 with hn
  have habs : ∀ i, |rB B i| = rB B i := fun i =>
    abs_of_nonneg ((rB_pos hB i).trans' (by positivity))
  have hR : rho ^ (2 * c.size) ≤ (1 + 1 / 2 ^ 51) ^ (2 * c.size) := rho_pow_le _
  have hρk : ∀ k ≤ n, rho ^ (2 * k) ≤ (1 + 1 / 2 ^ 51) ^ (2 * c.size) := fun k hk =>
    (pow_le_pow_right₀ one_le_rho (by omega)).trans hR
  have hsum : ∑ i ∈ Finset.range (n + 1), rB B i * max 1 W ^ i ≤
      ∑ i ∈ Finset.range c.size, ((i : ℝ) + 1) * (B i + 1 / 2 ^ 1072) * max 1 W ^ i := by
    rw [show n + 1 = c.size by omega]
    refine Finset.sum_le_sum fun i _ => ?_
    have : 0 ≤ rB B i * max 1 W ^ i :=
      mul_nonneg ((rB_pos hB i).trans' (by positivity)) (by positivity)
    unfold rB at this ⊢
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  have hdsum : ∑ i ∈ Finset.range (n + 1), (i : ℝ) * rB B i * max 1 W ^ i ≤
      ∑ i ∈ Finset.range c.size, ((i : ℝ) + 1) * (B i + 1 / 2 ^ 1072) * max 1 W ^ i := by
    rw [show n + 1 = c.size by omega]
    refine Finset.sum_le_sum fun i _ => ?_
    have : 0 ≤ rB B i * max 1 W ^ i :=
      mul_nonneg ((rB_pos hB i).trans' (by positivity)) (by positivity)
    unfold rB at this ⊢
    nlinarith
  have hS0 : 0 ≤ ∑ i ∈ Finset.range c.size, ((i : ℝ) + 1) * (B i + 1 / 2 ^ 1072) * max 1 W ^ i :=
    Finset.sum_nonneg fun i _ => by have := hB i; positivity
  have hhs : ∀ k ≤ n, hseq (rB B) n W k ≤
      ∑ i ∈ Finset.range c.size, ((i : ℝ) + 1) * (B i + 1 / 2 ^ 1072) * max 1 W ^ i := by
    intro k hk
    have e : hseq (rB B) n W k = hseq (fun i => |rB B i|) n |W| k := by
      simp only [habs, abs_of_nonneg hW]
    rw [e]
    refine (hseq_le_wsum (rB B) n W hk).trans ?_
    simp only [habs, abs_of_nonneg hW]
    exact hsum
  have hds : ∀ k ≤ n, dseq (rB B) n W k ≤
      ∑ i ∈ Finset.range c.size, ((i : ℝ) + 1) * (B i + 1 / 2 ^ 1072) * max 1 W ^ i := by
    intro k hk
    have e : dseq (rB B) n W k = dseq (fun i => |rB B i|) n |W| k := by
      simp only [habs, abs_of_nonneg hW]
    rw [e]
    refine (dseq_le_wsum (rB B) n W hk).trans ?_
    simp only [habs, abs_of_nonneg hW]
    exact hdsum
  have hV : ∀ k ≤ n, rho ^ (2 * k) * hseq (rB B) n W k ≤ hornerBound B c.size (max 1 W) := by
    intro k hk
    have := mul_le_mul (hρk k hk) (hhs k hk) (hseq_rB_nonneg hB n hW k) (by positivity)
    unfold hornerBound
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ (2 * c.size)) hS0]
  have hDv : ∀ k ≤ n, 2 * rho ^ (2 * k) * dseq (rB B) n W k ≤ hornerBound B c.size (max 1 W) := by
    intro k hk
    have := mul_le_mul (hρk k hk) (hds k hk) (dseq_rB_nonneg hB n hW k) (by positivity)
    unfold hornerBound
    nlinarith
  have hc' : ∀ i ≤ n, Bounded c[i]! (B i) := fun i hi => hc i (by omega)
  have hT1 : ∀ k ≤ n, rho ^ (2 * k) * hseq (rB B) n W k ≤ 2 ^ 899 :=
    fun k hk => ((hV k hk).trans hT).trans (by norm_num)
  have hT2 : ∀ k ≤ n, 2 * rho ^ (2 * k) * dseq (rB B) n W k ≤ 2 ^ 898 :=
    fun k hk => (hDv k hk).trans hT
  rw [hornerC_eq c X hX.1 h0 hs]
  exact ⟨(cIstate_value_bounded c X hX hB hc' hT1 n le_rfl).mono (hV n le_rfl),
    (cIstate_deriv_bounded c X hX hB hc' hT1 hT2 n le_rfl).mono (hDv n le_rfl)⟩

/-! ### The residual's coefficients and the candidate -/

/-- A coefficient word that the program reads, 0 past the end, is finite with the value `cf`. -/
theorem word_value {a : Array Float} {n : UInt64} {k : ℕ} (hs : a.size < 2 ^ 63)
    (hk : n.toNat = k) (fa : ∀ i < a.size, Finite a[i]!.toBits) :
    Finite (if n < a.size.toUInt64 then a[n.toNat]! else 0.0).toBits ∧
      value (if n < a.size.toUInt64 then a[n.toNat]! else 0.0).toBits = cf a k := by
  have hsz : a.size.toUInt64.toNat = a.size := Library.Numerics.Polynomial.size_toNat (by omega)
  unfold cf
  by_cases h : k < a.size
  · have hw : n < a.size.toUInt64 := by rw [UInt64.lt_iff_toNat_lt, hsz, hk]; exact h
    rw [ite_eq_left hw, ite_eq_left h, hk]
    exact ⟨fa k h, rfl⟩
  · have hw : ¬n < a.size.toUInt64 := by rw [UInt64.lt_iff_toNat_lt, hsz, hk]; exact h
    rw [ite_eq_right hw, ite_eq_right h]
    exact zero_lit_value

theorem coeffBound_nonneg (a v : Array Float) (k : ℕ) : 0 ≤ coeffBound a v k := by
  unfold coeffBound
  have := abs_nonneg (cf v (k + 2))
  have := abs_nonneg (cf a k)
  positivity

/-- The interval of `residualCoeff a v k` is bounded by `coeffBound a v k` when that bound is at
most `2^890`. -/
theorem residualCoeff_bounded (a v : Array Float) (ha : a.size < 2 ^ 63) (hv : v.size < 2 ^ 63)
    (fa : ∀ i < a.size, Finite a[i]!.toBits) (fv : ∀ i < v.size, Finite v[i]!.toBits)
    {k : ℕ} (hk : k + 2 ≤ 2 ^ 53) (hB : coeffBound a v k ≤ 2 ^ 890) :
    Bounded (residualCoeff a v (UInt64.ofNat k)) (coeffBound a v k) := by
  have hk0 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)
  have h2 : UInt64.ofNat k + 2 = UInt64.ofNat (k + 2) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hk0, UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)]
    simp only [UInt64.reduceToNat]
    omega
  have h1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hk0, UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)]
    simp only [UInt64.reduceToNat]
    omega
  have e2 : (UInt64.ofNat (k + 2)).toNat = k + 2 :=
    UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)
  have hu := u_nonneg
  have hρ := one_le_rho
  have hρl := rho_le
  unfold residualCoeff
  dsimp only
  rw [h2, h1]
  obtain ⟨f2, v2⟩ := toFloat_value (n := k + 2) hk
  obtain ⟨f1, v1⟩ := toFloat_value (n := k + 1) (by omega)
  have p2 := point_bounded f2
  have p1 := point_bounded f1
  rw [v2, abs_of_nonneg (by positivity)] at p2
  rw [v1, abs_of_nonneg (by positivity)] at p1
  obtain ⟨fw, vw⟩ := word_value (a := v) (n := UInt64.ofNat (k + 2)) (k := k + 2) hv e2 fv
  obtain ⟨fc, vc⟩ := word_value (a := a) (n := UInt64.ofNat k) (k := k) ha hk0 fa
  have pw := point_bounded fw
  have pc := point_bounded fc
  rw [vw] at pw
  rw [vc] at pc
  set P : ℝ := ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) with hP
  set w := |cf v (k + 2)| with hw
  set c := |cf a k| with hc
  have hP0 : 0 ≤ P := by positivity
  have hw0 : 0 ≤ w := abs_nonneg _
  have hc0 : 0 ≤ c := abs_nonneg _
  have hPe : P = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by rw [hP]; push_cast; ring
  have hcb : coeffBound a v k = 2 * (P * w + c) + (w + 1) / 2 ^ 1070 := by
    unfold coeffBound; rw [hPe]
  rw [hcb] at hB ⊢
  have hr0 : (0 : ℝ) ≤ (w + 1) / 2 ^ 1070 := by positivity
  have hPw : P * w ≤ 2 ^ 889 := by nlinarith [mul_nonneg hP0 hw0]
  have hc8 : c ≤ 2 ^ 889 := by nlinarith [mul_nonneg hP0 hw0]
  have hk53 : ((k : ℝ) + 2) ≤ 2 ^ 53 := by exact_mod_cast hk
  have hP106 : P ≤ 2 ^ 106 := by
    rw [hPe]; nlinarith
  have hw1024 : w ≤ 2 ^ 1070 * (2 ^ 890) := by
    have : (w + 1) / 2 ^ 1070 ≤ 2 ^ 890 := by nlinarith [mul_nonneg hP0 hw0]
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hM1 := (mul_bounded p2 p1 (by rw [η_eq, u_eq]; nlinarith)).mono (mulB_le (by
    rw [← hP]; exact hP0))
  rw [← hP] at hM1
  have hF0 : 0 ≤ rho * P + 1 / 2 ^ 1073 := by positivity
  have hρ2 : rho ≤ 2 := hρl.trans (by norm_num)
  have hFw : (rho * P + 1 / 2 ^ 1073) * w ≤ 2 * (P * w) + w / 2 ^ 1073 := by
    have := mul_le_mul_of_nonneg_right hρ2 (mul_nonneg hP0 hw0)
    calc (rho * P + 1 / 2 ^ 1073) * w = rho * (P * w) + w / 2 ^ 1073 := by ring
      _ ≤ 2 * (P * w) + w / 2 ^ 1073 := by linarith
  have hM2 := (mul_bounded hM1 pw (by rw [η_eq, u_eq]; nlinarith)).mono
    (mulB_le (mul_nonneg hF0 hw0))
  have hG0 : 0 ≤ rho * ((rho * P + 1 / 2 ^ 1073) * w) + 1 / 2 ^ 1073 := by positivity
  have hA := add_bounded hM2 pc (by rw [u_eq]; nlinarith)
  refine (neg_bounded hA).mono ?_
  have e : (1 + u) * (rho * ((rho * P + 1 / 2 ^ 1073) * w) + 1 / 2 ^ 1073 + c) *
      (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 =
      rho ^ 3 * (P * w) + rho ^ 2 * (w / 2 ^ 1073) + rho * (1 / 2 ^ 1073) + rho * c +
        1 / 2 ^ 1074 := by
    unfold rho; ring
  rw [e]
  have r3 : rho ^ 3 ≤ 2 := (pow_le_pow_left₀ (by linarith) hρl 3).trans (by norm_num)
  have r2 : rho ^ 2 ≤ 4 := (pow_le_pow_left₀ (by linarith) hρl 2).trans (by norm_num)
  have t1 := mul_le_mul_of_nonneg_right r3 (mul_nonneg hP0 hw0)
  have t2 := mul_le_mul_of_nonneg_right r2 (by positivity : (0 : ℝ) ≤ w / 2 ^ 1073)
  have t3 : rho * (1 / 2 ^ 1073) ≤ 2 * (1 / 2 ^ 1073) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have t4 : rho * c ≤ 2 * c := mul_le_mul_of_nonneg_right (by linarith) hc0
  have t5 : 4 * (w / 2 ^ 1073) ≤ w / 2 ^ 1070 := by
    rw [show (4 : ℝ) * (w / 2 ^ 1073) = w / 2 ^ 1071 by ring]
    exact div_le_div_of_nonneg_left hw0 (by positivity) (by norm_num)
  have t6 : 2 * (1 / 2 ^ 1073) + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 1070 := by norm_num
  have t7 : (w + 1) / 2 ^ 1070 = w / 2 ^ 1070 + 1 / 2 ^ 1070 := by ring
  linarith

/-- **Bounds of `hornerI`.**  When `X` is bounded by `W`, `hornerI a X` is accepted and bounded by
`candidateMagnitude a (max 1 W)` when that bound is at most `2^899`. -/
theorem hornerI_bounded (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64) {W : ℝ}
    (hX : Bounded X W) (fa : ∀ i < a.size, Finite a[i]!.toBits)
    (hT : candidateMagnitude a (max 1 W) ≤ 2 ^ 899) :
    Bounded (hornerI a X) (candidateMagnitude a (max 1 W)) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have hC0 : 0 ≤ candidateMagnitude a (max 1 W) := by
    unfold candidateMagnitude raisedSum
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    have := abs_nonneg (value a[i]!.toBits)
    have : (0 : ℝ) ≤ max 1 W := zero_le_one.trans (le_max_left _ _)
    positivity
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX.1
    simp only [hornerI, hX', hz, beq_self_eq_true, ite_true]
    exact zero_bounded.mono hC0
  have hget : ∀ i ≤ a.size - 1, Finite a[i]!.toBits := fun i hi => fa i (by omega)
  have hbound : ∀ k ≤ a.size - 1,
      rho ^ (2 * k) * hseq (raised a) (a.size - 1) W k ≤ candidateMagnitude a (max 1 W) := by
    intro k hk
    unfold candidateMagnitude degree
    exact mul_le_mul (rho_bounds k _ hk) (hseq_raised_le a h0 hW hk)
      (hseq_raised_nonneg a _ hW k) (by positivity)
  rw [hornerI_eq a X hX.1 h0 hs]
  exact (hIstate_bounded a X hX hget (fun k hk => (hbound k hk).trans hT) _ le_rfl).mono
    (hbound _ le_rfl)

end Library.Numerics.Poisson.Checker
