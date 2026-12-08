module

public import Library.Numerics.Poisson.Rectangle.Checker.Horner2
public import Library.Numerics.Poisson.Checker.Accept

@[expose] public section

/-!
Magnitude bounds of the two-dimensional checker's intervals.  `Bounded I B` of the polynomial
family states that `I` is accepted with finite ends at most `B` in magnitude.  The states of
`fstate`, Horner's rule with interval coefficients given by a function, stay bounded by
`ρ^(2k) hseq` of the coefficients' bounds raised by `2^-1072` (`fstate_bounded`), by the proof of
the one-dimensional checker's `cIstate_value_bounded`, which gives
`(1 + 2^-51)^(2m) Σᵢ (Bᵢ + 2^-1072) max(1, W)ⁱ` for the final state (`fstate_final_bounded`).
Horner's rule over bounded inner Horner's rules is then bounded by `boxBound` of the specification
(`nested_bounded`), and so are `horner2` and `horner2T` (`horner2_bounded`, `horner2T_bounded`).
The intervals of `resCoeff2` and `diffCoeff2` are bounded by `rcBound` and `dcBound`
(`resCoeff2_bounded`, `diffCoeff2_bounded`).
-/

namespace Library.Numerics.Poisson.Rectangle.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval LeanExe.Dialect
open Library.Numerics.Polynomial (Bounded point_bounded mul_bounded add_bounded sub_bounded rho
  one_le_rho one_add_u_le_rho rho_le mulB_le rho_pow_le hseq hseq_zero hseq_succ hseq_le_wsum)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)
open Library.Numerics.Poisson.Checker (rB rB_pos hseq_rB_nonneg zero_bounded neg_bounded
  toFloat_value)

set_option exponentiation.threshold 4096

/-! ### Horner's rule with coefficients given by a function -/

/-- The states of `fstate` stay accepted with ends at most `ρ^(2k) hseq (rB B) n W k` while that
bound stays below `2^899`. -/
theorem fstate_bounded (c : ℕ → Interval) (X : Interval) {n : ℕ} {W : ℝ} (hX : Bounded X W)
    {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (hc : ∀ i ≤ n, Bounded (c i) (B i))
    (hT : ∀ k ≤ n, rho ^ (2 * k) * hseq (rB B) n W k ≤ 2 ^ 899) (k : ℕ) (hk : k ≤ n) :
    Bounded (fstate c X n k) (rho ^ (2 * k) * hseq (rB B) n W k) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have hu := u_nonneg
  have hρ := one_le_rho
  have hρu := one_add_u_le_rho
  have hρρ : rho ≤ rho ^ 2 := le_self_pow₀ hρ (by norm_num)
  induction k with
  | zero =>
    rw [hseq_zero, pow_zero, one_mul]
    simp only [fstate]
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
    have hpb : Bounded (c (n - 1 - k)) m := hm ▸ hc (n - 1 - k) (by omega)
    have b1 := mul_le_mul_of_nonneg_right hρρ hm0
    have b2 := mul_le_mul_of_nonneg_right hρρ (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1073)
    have b3 : (1 + u) * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) ≤
        rho * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) :=
      mul_le_mul_of_nonneg_right hρu (by positivity)
    have hA := add_bounded hM' hpb (by nlinarith)
    simp only [fstate]
    refine hA.mono ?_
    have e2 : (1 + u) * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) * (1 + 1 / 2 ^ 52) +
        1 / 2 ^ 1074 = rho * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) + 1 / 2 ^ 1074 := by
      unfold rho; ring
    rw [e2]
    have b4 : rho * (1 / 2 ^ 1073) + 1 / 2 ^ 1074 ≤ rho ^ 2 * (1 / 2 ^ 1072) := by nlinarith
    nlinarith

/-- `(1 + 2^-51)^(2m) Σ_{i<m} (Bᵢ + 2^-1072) wⁱ`, which bounds Horner's rule over `m` coefficient
intervals bounded by `Bᵢ` on an interval within `[-w, w]`. -/
noncomputable def hbound (B : ℕ → ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  (1 + 1 / 2 ^ 51) ^ (2 * m) * ∑ i ∈ Finset.range m, (B i + 1 / 2 ^ 1072) * w ^ i

theorem hbound_nonneg {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ hbound B m w := by
  unfold hbound
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  have := hB i
  positivity

/-- **The final state of `fstate`.**  With `X` bounded by `W` and coefficient `i` by `Bᵢ`, the
final state is accepted and bounded by `hbound B (N + 1) (max 1 W)` when that bound is at most
`2^899`. -/
theorem fstate_final_bounded (c : ℕ → Interval) (X : Interval) (N : ℕ) {W : ℝ} (hX : Bounded X W)
    {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (hc : ∀ i ≤ N, Bounded (c i) (B i))
    (hT : hbound B (N + 1) (max 1 W) ≤ 2 ^ 899) :
    Bounded (fstate c X N N) (hbound B (N + 1) (max 1 W)) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have habs : ∀ i, |rB B i| = rB B i := fun i =>
    abs_of_nonneg ((rB_pos hB i).trans' (by positivity))
  have hV : ∀ k ≤ N, rho ^ (2 * k) * hseq (rB B) N W k ≤ hbound B (N + 1) (max 1 W) := by
    intro k hk
    have hs := hseq_le_wsum (rB B) N W hk
    simp only [habs, abs_of_nonneg hW] at hs
    have hρ : rho ^ (2 * k) ≤ (1 + 1 / 2 ^ 51) ^ (2 * (N + 1)) :=
      (pow_le_pow_right₀ one_le_rho (by omega)).trans (rho_pow_le _)
    unfold hbound
    exact mul_le_mul hρ hs (hseq_rB_nonneg hB N hW k) (by positivity)
  exact (fstate_bounded c X hX hB hc (fun k hk => (hV k hk).trans hT) N le_rfl).mono (hV N le_rfl)

/-! ### Horner's rule in two variables -/

theorem boxBound_nonneg {B : ℕ → ℕ → ℝ} (hB : ∀ i j, 0 ≤ B i j) (m : ℕ) {wx wy : ℝ}
    (hx : 0 ≤ wx) (hy : 0 ≤ wy) : 0 ≤ boxBound B m wx wy := by
  unfold boxBound
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ?_)
  have := hB i j
  positivity

/-- Each `Bᵢⱼ` with `i, j < m` is at most `boxBound B m wx wy` for `wx, wy ≥ 1`. -/
theorem le_boxBound {B : ℕ → ℕ → ℝ} (hB : ∀ i j, 0 ≤ B i j) {m : ℕ} {wx wy : ℝ} (hx : 1 ≤ wx)
    (hy : 1 ≤ wy) {i j : ℕ} (hi : i < m) (hj : j < m) : B i j ≤ boxBound B m wx wy := by
  unfold boxBound
  have hterm : ∀ i j, 0 ≤ (B i j + 1 / 2 ^ 1071) * wx ^ i * wy ^ j := fun i j => by
    have := hB i j
    have : (0 : ℝ) ≤ wx := by linarith
    have : (0 : ℝ) ≤ wy := by linarith
    positivity
  have h1 : B i j ≤ (B i j + 1 / 2 ^ 1071) * wx ^ i * wy ^ j := by
    have hxi : 1 ≤ wx ^ i := one_le_pow₀ hx
    have hyj : 1 ≤ wy ^ j := one_le_pow₀ hy
    have hb := hB i j
    have : B i j ≤ B i j + 1 / 2 ^ 1071 := by linarith [show (0 : ℝ) < 1 / 2 ^ 1071 by positivity]
    calc B i j ≤ (B i j + 1 / 2 ^ 1071) * 1 * 1 := by linarith
      _ ≤ (B i j + 1 / 2 ^ 1071) * wx ^ i * wy ^ j := by gcongr
  have h2 : (B i j + 1 / 2 ^ 1071) * wx ^ i * wy ^ j ≤
      ∑ j' ∈ Finset.range m, (B i j' + 1 / 2 ^ 1071) * wx ^ i * wy ^ j' :=
    Finset.single_le_sum (f := fun j' => (B i j' + 1 / 2 ^ 1071) * wx ^ i * wy ^ j')
      (fun j' _ => hterm i j') (Finset.mem_range.mpr hj)
  have h3 : ∑ j' ∈ Finset.range m, (B i j' + 1 / 2 ^ 1071) * wx ^ i * wy ^ j' ≤
      ∑ i' ∈ Finset.range m, ∑ j' ∈ Finset.range m, (B i' j' + 1 / 2 ^ 1071) * wx ^ i' * wy ^ j' :=
    Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range m,
      (B i' j' + 1 / 2 ^ 1071) * wx ^ i' * wy ^ j')
      (fun i' _ => Finset.sum_nonneg fun j' _ => hterm i' j') (Finset.mem_range.mpr hi)
  have hS : 0 ≤ ∑ i' ∈ Finset.range m, ∑ j' ∈ Finset.range m,
      (B i' j' + 1 / 2 ^ 1071) * wx ^ i' * wy ^ j' :=
    Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => hterm i' j'
  have hG : (1 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ (4 * m) := one_le_pow₀ (by norm_num)
  nlinarith

/-- One row of the nested bound: `G^(2m) (hbound Bᵢ m wy + 2^-1072) ≤ G^(4m) Σⱼ (Bᵢⱼ + 2^-1071) wyʲ`
with `G = 1 + 2^-51`, for `m ≥ 1` and `wy ≥ 1`. -/
theorem row_le {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j) {m : ℕ} (hm : 0 < m) {wy : ℝ} (hy : 1 ≤ wy) :
    (1 + 1 / 2 ^ 51) ^ (2 * m) * (hbound B m wy + 1 / 2 ^ 1072) ≤
      (1 + 1 / 2 ^ 51) ^ (4 * m) * ∑ j ∈ Finset.range m, (B j + 1 / 2 ^ 1071) * wy ^ j := by
  set G : ℝ := 1 + 1 / 2 ^ 51
  set S := ∑ j ∈ Finset.range m, (B j + 1 / 2 ^ 1072) * wy ^ j with hS
  have hy0 : 0 ≤ wy := by linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by have := hB j; positivity
  have hsplit : ∑ j ∈ Finset.range m, (B j + 1 / 2 ^ 1071) * wy ^ j =
      S + ∑ j ∈ Finset.range m, 1 / 2 ^ 1072 * wy ^ j := by
    rw [hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hE : 1 / 2 ^ 1072 ≤ ∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ 1072 * wy ^ j := by
    have := Finset.single_le_sum (f := fun j => (1 : ℝ) / 2 ^ 1072 * wy ^ j)
      (fun j _ => by positivity) (Finset.mem_range.mpr hm)
    simpa using this
  have hG1 : 1 ≤ G := by norm_num [G]
  have hG2 : 1 ≤ G ^ (2 * m) := one_le_pow₀ hG1
  have h4 : G ^ (4 * m) = G ^ (2 * m) * G ^ (2 * m) := by rw [← pow_add]; ring_nf
  have hb : hbound B m wy = G ^ (2 * m) * S := rfl
  rw [hb, hsplit, h4]
  have hεG : G ^ (2 * m) * (1 / 2 ^ 1072) ≤ G ^ (2 * m) * G ^ (2 * m) * (1 / 2 ^ 1072) := by
    have := mul_le_mul_of_nonneg_right hG2 (by positivity : (0 : ℝ) ≤ G ^ (2 * m) * (1 / 2 ^ 1072))
    nlinarith
  have hE' := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ G ^ (2 * m) * G ^ (2 * m))
  nlinarith

/-- **Nested Horner's rules.**  Horner's rule in `X` over Horner's rules in `Y`, with coefficient
`(i, j)` bounded by `Bᵢⱼ`, is accepted and bounded by `boxBound B (N + 1) (max 1 Wx) (max 1 Wy)`
when that bound is at most `2^898`. -/
theorem nested_bounded (c : ℕ → ℕ → Interval) {X Y : Interval} (N : ℕ) {Wx Wy : ℝ}
    (hX : Bounded X Wx) (hY : Bounded Y Wy) {B : ℕ → ℕ → ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hc : ∀ i ≤ N, ∀ j ≤ N, Bounded (c i j) (B i j))
    (hT : boxBound B (N + 1) (max 1 Wx) (max 1 Wy) ≤ 2 ^ 898) :
    Bounded (fstate (fun i => fstate (c i) Y N N) X N N)
      (boxBound B (N + 1) (max 1 Wx) (max 1 Wy)) := by
  set wx := max 1 Wx
  set wy := max 1 Wy
  have hx : 1 ≤ wx := le_max_left _ _
  have hy : 1 ≤ wy := le_max_left _ _
  set R : ℕ → ℝ := fun i => hbound (B i) (N + 1) wy with hR
  have hR0 : ∀ i, 0 ≤ R i := fun i => hbound_nonneg (hB i) _ (by linarith)
  -- The outer bound is at most `boxBound`.
  have hO : hbound R (N + 1) wx ≤ boxBound B (N + 1) wx wy := by
    unfold hbound boxBound
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hrow := row_le (B := B i) (hB i) (m := N + 1) (by omega) hy
    have hxi : 0 ≤ wx ^ i := by have : (0 : ℝ) ≤ wx := by linarith
                                positivity
    have e1 : (1 + 1 / 2 ^ 51) ^ (2 * (N + 1)) * ((R i + 1 / 2 ^ 1072) * wx ^ i) =
        (1 + 1 / 2 ^ 51) ^ (2 * (N + 1)) * (hbound (B i) (N + 1) wy + 1 / 2 ^ 1072) * wx ^ i := by
      rw [hR]; ring
    have e2 : (1 + 1 / 2 ^ 51) ^ (4 * (N + 1)) * ∑ j ∈ Finset.range (N + 1),
        (B i j + 1 / 2 ^ 1071) * wx ^ i * wy ^ j =
        (1 + 1 / 2 ^ 51) ^ (4 * (N + 1)) * ∑ j ∈ Finset.range (N + 1),
          (B i j + 1 / 2 ^ 1071) * wy ^ j * wx ^ i := by
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1, e2, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrow hxi
  -- Each row is at most the outer bound.
  have hRO : ∀ i ≤ N, R i ≤ hbound R (N + 1) wx := by
    intro i hi
    unfold hbound
    have hterm : ∀ i', 0 ≤ (R i' + 1 / 2 ^ 1072) * wx ^ i' := fun i' => by
      have := hR0 i'
      have : (0 : ℝ) ≤ wx := by linarith
      positivity
    have h1 := Finset.single_le_sum (f := fun i' => (R i' + 1 / 2 ^ 1072) * wx ^ i')
      (fun i' _ => hterm i') (Finset.mem_range.mpr (show i < N + 1 by omega))
    have hxi : 1 ≤ wx ^ i := one_le_pow₀ hx
    have hG : (1 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ (2 * (N + 1)) := one_le_pow₀ (by norm_num)
    have h2 : R i ≤ (R i + 1 / 2 ^ 1072) * wx ^ i := by
      have := hR0 i
      nlinarith [show (0 : ℝ) < 1 / 2 ^ 1072 by positivity]
    have hS0 : 0 ≤ ∑ i' ∈ Finset.range (N + 1), (R i' + 1 / 2 ^ 1072) * wx ^ i' :=
      Finset.sum_nonneg fun i' _ => hterm i'
    nlinarith
  have hrow : ∀ i ≤ N, Bounded (fstate (c i) Y N N) (R i) := fun i hi =>
    fstate_final_bounded (c i) Y N hY (hB i) (fun j hj => hc i hi j hj)
      (((hRO i hi).trans hO).trans (hT.trans (by norm_num)))
  exact (fstate_final_bounded (fun i => fstate (c i) Y N N) X N hX hR0 hrow
    ((hO.trans hT).trans (by norm_num))).mono hO

theorem boxBound_swap (B : ℕ → ℕ → ℝ) (m : ℕ) (wx wy : ℝ) :
    boxBound (fun j i => B i j) m wy wx = boxBound B m wx wy := by
  unfold boxBound
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Bounds of `horner2`.**  With `X` bounded by `Wx`, `Y` by `Wy`, and coefficient `(i, j)` by
`Bᵢⱼ`, `horner2 C n X Y` is accepted and bounded by `boxBound B n (max 1 Wx) (max 1 Wy)` when that
bound is at most `2^898`. -/
theorem horner2_bounded (C : Array Interval) {n : UInt64} (hn : n.toNat ≤ 2 ^ 16)
    {X Y : Interval} {Wx Wy : ℝ} (hX : Bounded X Wx) (hY : Bounded Y Wy) {B : ℕ → ℕ → ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i < n.toNat, ∀ j < n.toNat, Bounded C[i * n.toNat + j]! (B i j))
    (hT : boxBound B n.toNat (max 1 Wx) (max 1 Wy) ≤ 2 ^ 898) :
    Bounded (horner2 C n X Y) (boxBound B n.toNat (max 1 Wx) (max 1 Wy)) := by
  by_cases h0 : n = 0
  · subst h0
    rw [(horner2_zero C hX.1 hY.1).1]
    exact zero_bounded.mono (boxBound_nonneg hB _ (zero_le_one.trans (le_max_left _ _))
      (zero_le_one.trans (le_max_left _ _)))
  have h1 := one_le_of_ne_zero h0
  rw [horner2_eq C h1 hn hX.1 hY.1]
  have := nested_bounded (fun i j => C[i * n.toNat + j]!) (n.toNat - 1) hX hY hB
    (fun i hi j hj => hC i (by omega) j (by omega)) (by rw [Nat.sub_add_cancel h1]; exact hT)
  rwa [Nat.sub_add_cancel h1] at this

/-- **Bounds of `horner2T`**, as for `horner2`. -/
theorem horner2T_bounded (C : Array Interval) {n : UInt64} (hn : n.toNat ≤ 2 ^ 16)
    {X Y : Interval} {Wx Wy : ℝ} (hX : Bounded X Wx) (hY : Bounded Y Wy) {B : ℕ → ℕ → ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i < n.toNat, ∀ j < n.toNat, Bounded C[i * n.toNat + j]! (B i j))
    (hT : boxBound B n.toNat (max 1 Wx) (max 1 Wy) ≤ 2 ^ 898) :
    Bounded (horner2T C n X Y) (boxBound B n.toNat (max 1 Wx) (max 1 Wy)) := by
  by_cases h0 : n = 0
  · subst h0
    rw [(horner2_zero C hX.1 hY.1).2]
    exact zero_bounded.mono (boxBound_nonneg hB _ (zero_le_one.trans (le_max_left _ _))
      (zero_le_one.trans (le_max_left _ _)))
  have h1 := one_le_of_ne_zero h0
  rw [horner2T_eq C h1 hn hX.1 hY.1]
  have := nested_bounded (fun j i => C[i * n.toNat + j]!) (n.toNat - 1) hY hX
    (B := fun j i => B i j) (fun j i => hB i j)
    (fun j hj i hi => hC i (by omega) j (by omega))
    (by rw [Nat.sub_add_cancel h1, boxBound_swap]; exact hT)
  rwa [Nat.sub_add_cancel h1, boxBound_swap] at this

/-! ### The coefficient intervals -/

theorem rcBound_nonneg (a v : Array Float) (n i j : ℕ) : 0 ≤ rcBound a v n i j := by
  unfold rcBound
  have := abs_nonneg (cf2 v n (i + 2) j)
  have := abs_nonneg (cf2 v n i (j + 2))
  have := abs_nonneg (cf2 a n i j)
  positivity

theorem dcBound_nonneg (v g : Array Float) (n i j : ℕ) : 0 ≤ dcBound v g n i j := by
  unfold dcBound
  have := abs_nonneg (cf2 v n i j)
  have := abs_nonneg (cf2 g n i j)
  positivity

/-- The point of an exact conversion of a word at most `2^53`. -/
theorem toFloat_bounded {w : UInt64} {m : ℕ} (hw : w.toNat = m) (hm : m ≤ 2 ^ 53) :
    Bounded (point w.toFloat) (m : ℝ) := by
  have e : w = UInt64.ofNat m := by
    apply UInt64.toNat_inj.mp; rw [hw, toNat_ofNat_small (by omega)]
  rw [e]
  obtain ⟨f, v⟩ := toFloat_value hm
  have := point_bounded f
  rwa [v, abs_of_nonneg (by positivity)] at this

/-- The arithmetic of `resCoeff2`: the interval `-((p₂ p₁) V₁ + (q₂ q₁) V₂ + c)` with `p₂, p₁`
bounded by `I + 2, I + 1`, `q₂, q₁` by `J + 2, J + 1`, `V₁, V₂` by `A, B`, and `c` by `C`, is
bounded by `2 ((I + 2)(I + 1) A + (J + 2)(J + 1) B + C) + (A + B + 1) 2^-1070` when that bound is
at most `2^890`. -/
theorem chain_bounded {p2 p1 q2 q1 V1 V2 Ac : Interval} {I J A Bv c : ℝ} (hI : 0 ≤ I)
    (hI17 : I + 2 ≤ 2 ^ 17) (hJ : 0 ≤ J) (hJ17 : J + 2 ≤ 2 ^ 17) (pi2 : Bounded p2 (I + 2))
    (pi1 : Bounded p1 (I + 1)) (pj2 : Bounded q2 (J + 2)) (pj1 : Bounded q1 (J + 1))
    (e1 : Bounded V1 A) (e2 : Bounded V2 Bv) (e3 : Bounded Ac c)
    (hB : 2 * ((I + 2) * (I + 1) * A + (J + 2) * (J + 1) * Bv + c) + (A + Bv + 1) / 2 ^ 1070 ≤
      2 ^ 890) :
    Bounded (neg (add (add (mul (mul p2 p1) V1) (mul (mul q2 q1) V2)) Ac))
      (2 * ((I + 2) * (I + 1) * A + (J + 2) * (J + 1) * Bv + c) + (A + Bv + 1) / 2 ^ 1070) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans e1.2.2.2.1
  have hB0 : 0 ≤ Bv := (abs_nonneg _).trans e2.2.2.2.1
  have hc0 : 0 ≤ c := (abs_nonneg _).trans e3.2.2.2.1
  have hu := u_nonneg
  have hρ := one_le_rho
  have hρl := rho_le
  have hρ2 : rho ≤ 2 := hρl.trans (by norm_num)
  have hPb : ∀ K : ℝ, 0 ≤ K → K + 2 ≤ 2 ^ 17 → 2 ≤ (K + 2) * (K + 1) ∧
      (K + 2) * (K + 1) ≤ 2 ^ 34 := fun K h0 h17 =>
    ⟨by have := mul_le_mul (show (2 : ℝ) ≤ K + 2 by linarith) (show (1 : ℝ) ≤ K + 1 by linarith)
          zero_le_one (by linarith)
        linarith,
      by have := mul_le_mul h17 (show K + 1 ≤ 2 ^ 17 by linarith) (by linarith) (by norm_num)
         linarith⟩
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = (I + 2) * (I + 1) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2, P2 = (J + 2) * (J + 1) := ⟨_, rfl⟩
  have hP1b := hPb I hI hI17
  have hP2b := hPb J hJ hJ17
  rw [← hP1] at hP1b hB ⊢
  rw [← hP2] at hP2b hB ⊢
  have hP10 : (0 : ℝ) ≤ P1 := by linarith [hP1b.1]
  have hP20 : (0 : ℝ) ≤ P2 := by linarith [hP2b.1]
  have hPA0 := mul_nonneg hP10 hA0
  have hPB0 := mul_nonneg hP20 hB0
  have hr0 : (0 : ℝ) ≤ (A + Bv + 1) / 2 ^ 1070 := by positivity
  have hPA : P1 * A ≤ 2 ^ 889 := by linarith
  have hPB : P2 * Bv ≤ 2 ^ 889 := by linarith
  have hc8 : c ≤ 2 ^ 889 := by linarith
  have hA8 : A ≤ 2 ^ 888 := by
    have := mul_le_mul_of_nonneg_right hP1b.1 hA0; linarith
  have hB8 : Bv ≤ 2 ^ 888 := by
    have := mul_le_mul_of_nonneg_right hP2b.1 hB0; linarith
  have q1 := (mul_bounded pi2 pi1 (by rw [η_eq, u_eq, ← hP1]; linarith [hP1b.2])).mono
    (mulB_le (by rw [← hP1]; exact hP10))
  have q2 := (mul_bounded pj2 pj1 (by rw [η_eq, u_eq, ← hP2]; linarith [hP2b.2])).mono
    (mulB_le (by rw [← hP2]; exact hP20))
  rw [← hP1] at q1
  rw [← hP2] at q2
  have hQ1 : 0 ≤ (rho * P1 + 1 / 2 ^ 1073) * A := by positivity
  have hQ2 : 0 ≤ (rho * P2 + 1 / 2 ^ 1073) * Bv := by positivity
  have hQ1b : (rho * P1 + 1 / 2 ^ 1073) * A ≤ 2 * (P1 * A) + A := by
    have h1 := mul_le_mul_of_nonneg_right hρ2 hPA0
    have h2 : 1 / 2 ^ 1073 * A ≤ A := mul_le_of_le_one_left hA0 (by norm_num)
    have e : (rho * P1 + 1 / 2 ^ 1073) * A = rho * (P1 * A) + 1 / 2 ^ 1073 * A := by ring
    linarith
  have hQ2b : (rho * P2 + 1 / 2 ^ 1073) * Bv ≤ 2 * (P2 * Bv) + Bv := by
    have h1 := mul_le_mul_of_nonneg_right hρ2 hPB0
    have h2 : 1 / 2 ^ 1073 * Bv ≤ Bv := mul_le_of_le_one_left hB0 (by norm_num)
    have e : (rho * P2 + 1 / 2 ^ 1073) * Bv = rho * (P2 * Bv) + 1 / 2 ^ 1073 * Bv := by ring
    linarith
  have m1 := (mul_bounded q1 e1 (by rw [η_eq, u_eq]; linarith)).mono (mulB_le hQ1)
  have m2 := (mul_bounded q2 e2 (by rw [η_eq, u_eq]; linarith)).mono (mulB_le hQ2)
  obtain ⟨T1, hT1⟩ : ∃ T, T = rho * ((rho * P1 + 1 / 2 ^ 1073) * A) + 1 / 2 ^ 1073 := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T, T = rho * ((rho * P2 + 1 / 2 ^ 1073) * Bv) + 1 / 2 ^ 1073 := ⟨_, rfl⟩
  rw [← hT1] at m1
  rw [← hT2] at m2
  have hT1b : T1 ≤ 2 ^ 893 := by
    have := mul_le_mul_of_nonneg_right hρ2 hQ1
    rw [hT1]; linarith
  have hT2b : T2 ≤ 2 ^ 893 := by
    have := mul_le_mul_of_nonneg_right hρ2 hQ2
    rw [hT2]; linarith
  have hT10 : 0 ≤ T1 := by rw [hT1]; positivity
  have hT20 : 0 ≤ T2 := by rw [hT2]; positivity
  have es : ∀ Z : ℝ, (1 + u) * Z * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 = rho * Z + 1 / 2 ^ 1074 :=
    fun Z => by unfold rho; ring
  have s1 := add_bounded m1 m2 (by rw [u_eq]; linarith)
  rw [es] at s1
  have hS1 := mul_le_mul_of_nonneg_right hρ2 (add_nonneg hT10 hT20)
  have s2 := add_bounded s1 e3 (by rw [u_eq]; linarith)
  rw [es] at s2
  refine (neg_bounded s2).mono ?_
  have eF : rho * (rho * (T1 + T2) + 1 / 2 ^ 1074 + c) + 1 / 2 ^ 1074 =
      rho ^ 4 * (P1 * A + P2 * Bv) + rho ^ 3 * ((A + Bv) / 2 ^ 1073) +
        rho ^ 2 * (2 / 2 ^ 1073) + rho * (1 / 2 ^ 1074) + rho * c + 1 / 2 ^ 1074 := by
    rw [hT1, hT2]; ring
  rw [eF]
  have r4 : rho ^ 4 ≤ 2 := (pow_le_pow_left₀ (by linarith) hρl 4).trans (by norm_num)
  have r3 : rho ^ 3 ≤ 2 := (pow_le_pow_left₀ (by linarith) hρl 3).trans (by norm_num)
  have r2 : rho ^ 2 ≤ 2 := (pow_le_pow_left₀ (by linarith) hρl 2).trans (by norm_num)
  have t1 := mul_le_mul_of_nonneg_right r4 (add_nonneg hPA0 hPB0)
  have t2 := mul_le_mul_of_nonneg_right r3 (by positivity : (0 : ℝ) ≤ (A + Bv) / 2 ^ 1073)
  have t3 := mul_le_mul_of_nonneg_right r2 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 1073)
  have t4 := mul_le_mul_of_nonneg_right hρ2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1074)
  have t5 := mul_le_mul_of_nonneg_right hρ2 hc0
  have t6 : 2 * ((A + Bv) / 2 ^ 1073) ≤ (A + Bv) / 2 ^ 1070 := by
    rw [show 2 * ((A + Bv) / 2 ^ 1073) = (A + Bv) / 2 ^ 1072 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
  have t7 : 2 * (2 / 2 ^ 1073) + 2 * (1 / 2 ^ 1074) + 1 / 2 ^ 1074 ≤ (1 : ℝ) / 2 ^ 1070 := by
    norm_num
  have t8 : (A + Bv + 1) / 2 ^ 1070 = (A + Bv) / 2 ^ 1070 + 1 / 2 ^ 1070 := by ring
  linarith

/-- The interval of `resCoeff2 a v n k` is bounded by `rcBound` at `(k / n, k % n)` when that bound
is at most `2^890`. -/
theorem resCoeff2_bounded {a v : Array Float} {n k : UInt64} (hn : n.toNat ≤ 2 ^ 16)
    (h0 : 0 < n.toNat) (hk : k.toNat < n.toNat * n.toNat)
    (ha : a.size = n.toNat * n.toNat) (fa : ∀ i < a.size, Finite a[i]!.toBits)
    (hv : v.size = n.toNat * n.toNat) (fv : ∀ i < v.size, Finite v[i]!.toBits)
    (hB : rcBound a v n.toNat (k.toNat / n.toNat) (k.toNat % n.toNat) ≤ 2 ^ 890) :
    Bounded (resCoeff2 a v n k) (rcBound a v n.toNat (k.toNat / n.toNat) (k.toNat % n.toNat)) := by
  obtain ⟨d1, d2, d3, d4, -⟩ := divmod h0 hk
  have hi2 : (k / n + 2).toNat = (k / n).toNat + 2 := plus_toNat (m := 2) (by omega) le_rfl
  have hi1 : (k / n + 1).toNat = (k / n).toNat + 1 := plus_toNat (m := 1) (by omega) (by norm_num)
  have hj2 : (k % n + 2).toNat = (k % n).toNat + 2 := plus_toNat (m := 2) (by omega) le_rfl
  have hj1 : (k % n + 1).toNat = (k % n).toNat + 1 := plus_toNat (m := 1) (by omega) (by norm_num)
  have pi2 := toFloat_bounded hi2 (by omega)
  have pi1 := toFloat_bounded hi1 (by omega)
  have pj2 := toFloat_bounded hj2 (by omega)
  have pj1 := toFloat_bounded hj1 (by omega)
  push_cast at pi2 pi1 pj2 pj1
  obtain ⟨f1, w1⟩ := coeff2_value (c := v) (i := k / n + 2) (j := k % n) hn hv fv
  obtain ⟨f2, w2⟩ := coeff2_value (c := v) (i := k / n) (j := k % n + 2) hn hv fv
  obtain ⟨f3, w3⟩ := coeff2_value (c := a) (i := k / n) (j := k % n) hn ha fa
  have e1 := point_bounded f1
  have e2 := point_bounded f2
  have e3 := point_bounded f3
  rw [w1, hi2] at e1
  rw [w2, hj2] at e2
  rw [w3] at e3
  rw [← d1, ← d2] at hB ⊢
  unfold rcBound at hB ⊢
  unfold resCoeff2
  exact chain_bounded (Nat.cast_nonneg _) (by have : (k / n).toNat + 2 ≤ 2 ^ 17 := by omega
                                              exact_mod_cast this)
    (Nat.cast_nonneg _) (by have : (k % n).toNat + 2 ≤ 2 ^ 17 := by omega
                            exact_mod_cast this)
    pi2 pi1 pj2 pj1 e1 e2 e3 hB

/-- The interval of `diffCoeff2 v g n k` is bounded by `dcBound` at `(k / n, k % n)` when that bound
is at most `2^890`. -/
theorem diffCoeff2_bounded {v g : Array Float} {n k : UInt64} (hn : n.toNat ≤ 2 ^ 16)
    (h0 : 0 < n.toNat) (hk : k.toNat < n.toNat * n.toNat)
    (hv : v.size = n.toNat * n.toNat) (fv : ∀ i < v.size, Finite v[i]!.toBits)
    (hg : g.size = n.toNat * n.toNat) (fg : ∀ i < g.size, Finite g[i]!.toBits)
    (hB : dcBound v g n.toNat (k.toNat / n.toNat) (k.toNat % n.toNat) ≤ 2 ^ 890) :
    Bounded (diffCoeff2 v g n k) (dcBound v g n.toNat (k.toNat / n.toNat) (k.toNat % n.toNat)) := by
  obtain ⟨d1, d2, -, -, -⟩ := divmod h0 hk
  unfold diffCoeff2
  obtain ⟨f1, w1⟩ := coeff2_value (c := v) (i := k / n) (j := k % n) hn hv fv
  obtain ⟨f2, w2⟩ := coeff2_value (c := g) (i := k / n) (j := k % n) hn hg fg
  have e1 := point_bounded f1
  have e2 := point_bounded f2
  rw [w1, d1, d2] at e1
  rw [w2, d1, d2] at e2
  unfold dcBound at hB ⊢
  set A := |cf2 v n.toNat (k.toNat / n.toNat) (k.toNat % n.toNat)|
  set G := |cf2 g n.toNat (k.toNat / n.toNat) (k.toNat % n.toNat)|
  have hA0 : 0 ≤ A := abs_nonneg _
  have hG0 : 0 ≤ G := abs_nonneg _
  have hu := u_nonneg
  have s := sub_bounded e1 e2 (by rw [u_eq]; nlinarith)
  refine s.mono ?_
  rw [u_eq]
  nlinarith

/-- A built array whose element `k` satisfies a property of its row `k / n` and column `k % n`
satisfies it at every index `i n + j`. -/
theorem build_at2 {n : UInt64} (hn : n.toNat ≤ 2 ^ 16) {f : UInt64 → Interval}
    {P : Interval → ℕ → ℕ → Prop}
    (hf : ∀ k : UInt64, k.toNat < n.toNat * n.toNat →
      P (f k) (k.toNat / n.toNat) (k.toNat % n.toNat)) :
    ∀ i < n.toNat, ∀ j < n.toNat, P (LeanExe.build (n * n) f)[i * n.toNat + j]! i j := by
  intro i hi j hj
  have hnn : (n * n).toNat = n.toNat * n.toNat := by
    have : n.toNat * n.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hn hn
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hk : i * n.toNat + j < n.toNat * n.toNat := by nlinarith
  rw [build_get (by rw [hnn]; exact hk)]
  have e := hf (UInt64.ofNat (i * n.toNat + j)) (by rw [toNat_ofNat_small (by nlinarith)]; exact hk)
  rw [toNat_ofNat_small (by nlinarith)] at e
  have h1 : (i * n.toNat + j) / n.toNat = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj]; simp
  have h2 : (i * n.toNat + j) % n.toNat = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rwa [h1, h2] at e

end Library.Numerics.Poisson.Rectangle.Checker
