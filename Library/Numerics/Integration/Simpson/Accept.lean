module

public import Library.Numerics.Integration.Simpson.Proof
public import Library.Numerics.Integration.Accept
public import Library.Numerics.LinearAlgebra.Interval.Contraction.ComplexAccept

@[expose] public section

/-!
Distances and acceptance of Simpson's rule.  Under the bounds `|a|, |b| ≤ 2^100` and
`d4[i] ≤ 2^100`, each upward-rounded remainder of a cell is accepted and at most
`d h⁵ / 2880 (1 + 2^-47) + 2^-570` (`cellError_close`), and their upward sum is accepted and at most
`ruleError (1 + 2^-20) + N 2^-569` (`errorSum_close`).  An accepted interval of a cell's value has
each end within `K 2^-50 + 2^-1072` of the exact end `(u + 4 v + w)/6` of its operands, `K` the sum
of the operands' magnitudes with weights 1, 4, 1 (`cellValue_near`), and the operands below
`2^700` are accepted (`cellValue_accepts`).  The panel integrator's `integratePanels_near` and
`integratePanels_accepts` and the accuracy of the widening's outward sum then give the distance
of the result's ends from `ruleLow - ruleError` and `ruleHigh + ruleError` and the acceptance
(`integrateSimpson_near`, `integrateSimpson_accepts`).
-/

namespace Library.Numerics.Integration.Simpson

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Contraction
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### The remainder -/

/-- One step of the chain: `0 ≤ g ≤ G (1 + ε)^k + τ` with `G ≤ B` and a rounded product
`v ≤ g g' (1 + ε) + 2^-1073` give `v` within the product's bound. -/
theorem up_le {a b : Float} (h : (outMul true a b).status = 0) (ha : 0 ≤ value a.toBits)
    (hb : 0 ≤ value b.toBits) :
    value a.toBits * value b.toBits ≤ value (outMul true a b).value.toBits ∧
      value (outMul true a b).value.toBits ≤
        value a.toBits * value b.toBits * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 := by
  have u := (Library.Numerics.Integration.outMul_up h).2
  have n := (abs_le.mp (outMul_near h)).2
  rw [abs_of_nonneg (mul_nonneg ha hb)] at n
  exact ⟨u, by linarith⟩

theorem one_add_pow_12 : ((1 : ℝ) + 1 / 2 ^ 51) ^ 11 * (1 + 1 / 2 ^ 52) ≤ 1 + 1 / 2 ^ 47 := by
  norm_num

/-- The rounded width: `v ≤ h (1 + 2^-51) + 2^-1074` gives `v² ≤ h² (1 + 2^-51)² + 2^-971`. -/
theorem step_sq {h v : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 2 ^ 101) (v0 : 0 ≤ v)
    (u : v ≤ h * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) :
    v * v ≤ h ^ 2 * (1 + 1 / 2 ^ 51) ^ 2 + 1 / 2 ^ 971 := by
  have := mul_le_mul u u v0 (by positivity)
  nlinarith

/-- The rounded square of the width. -/
theorem step_2 {h v v2 : ℝ} (s : v * v ≤ h ^ 2 * (1 + 1 / 2 ^ 51) ^ 2 + 1 / 2 ^ 971)
    (u : v2 ≤ v * v * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) :
    v2 ≤ h ^ 2 * (1 + 1 / 2 ^ 51) ^ 3 + 1 / 2 ^ 970 := by
  nlinarith

/-- The rounded fourth power. -/
theorem step_4 {H v2 v4 : ℝ} (H0 : 0 ≤ H) (H1 : H ≤ 2 ^ 202) (v0 : 0 ≤ v2)
    (b : v2 ≤ H * (1 + 1 / 2 ^ 51) ^ 3 + 1 / 2 ^ 970)
    (u : v4 ≤ v2 * v2 * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) :
    v4 ≤ H ^ 2 * (1 + 1 / 2 ^ 51) ^ 7 + 1 / 2 ^ 765 := by
  have := mul_le_mul b b v0 (by positivity)
  nlinarith

/-- The rounded fifth power. -/
theorem step_5 {h v1 v4 v5 : ℝ} (h1 : h ≤ 2 ^ 101) (h4 : h ^ 4 ≤ 2 ^ 404) (v10 : 0 ≤ v1)
    (b1 : v1 ≤ h * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074)
    (b4 : v4 ≤ (h ^ 2) ^ 2 * (1 + 1 / 2 ^ 51) ^ 7 + 1 / 2 ^ 765)
    (u : v5 ≤ v4 * v1 * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) :
    v5 ≤ h ^ 5 * (1 + 1 / 2 ^ 51) ^ 9 + 1 / 2 ^ 662 := by
  have e : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [e] at b4
  have := mul_le_mul b4 b1 v10 (by positivity)
  nlinarith


theorem step_d {h d v5 p : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 2 ^ 100)
    (b : v5 ≤ h ^ 5 * (1 + 1 / 2 ^ 51) ^ 9 + 1 / 2 ^ 662)
    (u : p ≤ d * v5 * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) :
    p ≤ d * h ^ 5 * (1 + 1 / 2 ^ 51) ^ 10 + 1 / 2 ^ 561 := by
  have s := mul_le_mul_of_nonneg_left b d0
  have s2 : d * (1 / 2 ^ 662) ≤ 2 ^ 100 * (1 / 2 ^ 662) :=
    mul_le_mul_of_nonneg_right d1 (by norm_num)
  nlinarith

/-- The rounded product with the binary64 number above `1/2880`. -/
theorem step_q {X c p q : ℝ} (X0 : 0 ≤ X) (c0 : 0 ≤ c) (c1 : c ≤ 1 / 2880 * (1 + 1 / 2 ^ 52))
    (b : p ≤ X * (1 + 1 / 2 ^ 51) ^ 10 + 1 / 2 ^ 561)
    (u : q ≤ p * c * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) :
    q ≤ X / 2880 * (1 + 1 / 2 ^ 47) + 1 / 2 ^ 570 := by
  have s := mul_le_mul b c1 c0 (by positivity)
  have h12 := one_add_pow_12
  have hX := mul_le_mul_of_nonneg_left h12 X0
  nlinarith

theorem errc_upper : value (0.00034722222222222224 : Float).toBits ≤ 1 / 2880 * (1 + 1 / 2 ^ 52) := by
  have hb : (0.00034722222222222224 : Float).toBits = 0x3F36C16C16C16C17 := by decide +kernel
  rw [hb, ← LeanExe.ProofKit.PolyBound.ratOfWord_cast]
  have : LeanExe.ProofKit.PolyBound.ratOfWord 0x3F36C16C16C16C17 ≤
      4503599627370497 / 12970366926827028480 := by
    decide +kernel
  calc _ ≤ ((4503599627370497 / 12970366926827028480 : ℚ) : ℝ) := Rat.cast_le.mpr this
    _ = _ := by norm_num

/-- A cell `[x, y]` within `[-2^100, 2^100]` and a bound `0 ≤ d ≤ 2^100` give an accepted bound of
the remainder at most `d (y - x)⁵ / 2880 (1 + 2^-47) + 2^-570`. -/
theorem cellError_close {x y d : Float} (fx : Finite x.toBits) (fy : Finite y.toBits)
    (fd : Finite d.toBits) (hxy : value x.toBits ≤ value y.toBits)
    (hx : |value x.toBits| ≤ 2 ^ 100) (hy : |value y.toBits| ≤ 2 ^ 100)
    (d0 : 0 ≤ value d.toBits) (d1 : value d.toBits ≤ 2 ^ 100) :
    (cellError x y d).status = 0 ∧
      value (cellError x y d).value.toBits ≤
        value d.toBits * (value y.toBits - value x.toBits) ^ 5 / 2880 * (1 + 1 / 2 ^ 47) +
          1 / 2 ^ 570 := by
  obtain ⟨g, g2, g4, g5, p, q, e1, e2, e3, e4, e5, e6, ec⟩ := cellError_steps x y d
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  set h := value y.toBits - value x.toBits with hh
  have h0 : 0 ≤ h := by linarith
  have h1 : h ≤ 2 ^ 101 := by linarith
  have hh2 : h ^ 2 ≤ 2 ^ 202 := by nlinarith
  have hh4 : h ^ 4 ≤ 2 ^ 404 := by nlinarith
  have hh5 : h ^ 5 ≤ 2 ^ 505 := by nlinarith
  have a3 : ((1 : ℝ) + 1 / 2 ^ 51) ^ 3 ≤ 2 := by norm_num
  have a7 : ((1 : ℝ) + 1 / 2 ^ 51) ^ 7 ≤ 2 := by norm_num
  have a9 : ((1 : ℝ) + 1 / 2 ^ 51) ^ 9 ≤ 2 := by norm_num
  -- the width
  obtain ⟨c1, f1⟩ := outSub_close true fy fx (by rw [abs_of_nonneg h0]; linarith)
  have l1 := (Library.Numerics.Integration.outSub_up c1).2
  have n1 := (abs_le.mp (outSub_near c1)).2
  rw [← e1] at c1 f1 l1 n1
  rw [← hh] at l1 n1
  rw [abs_of_nonneg h0] at n1
  set v1 := value g.value.toBits
  have v10 : 0 ≤ v1 := h0.trans l1
  have u1 : v1 ≤ h * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by linarith
  have v1b : v1 ≤ 2 ^ 102 := by linarith
  -- the square
  obtain ⟨c2, f2, -⟩ := outMul_close true f1 f1 (by
    rw [abs_of_nonneg (mul_nonneg v10 v10)]; nlinarith)
  obtain ⟨l2, u2⟩ := up_le c2 v10 v10
  rw [← e2] at c2 f2 l2 u2
  set v2 := value g2.value.toBits
  have b2 := step_2 (step_sq h0 h1 v10 u1) u2
  have v20 : 0 ≤ v2 := (mul_nonneg v10 v10).trans l2
  have v2b : v2 ≤ 2 ^ 205 := by nlinarith
  -- the fourth power
  obtain ⟨c4, f4, -⟩ := outMul_close true f2 f2 (by
    rw [abs_of_nonneg (mul_nonneg v20 v20)]; nlinarith)
  obtain ⟨l4, u4⟩ := up_le c4 v20 v20
  rw [← e3] at c4 f4 l4 u4
  set v4 := value g4.value.toBits
  have b4 := step_4 (sq_nonneg h) hh2 v20 b2 u4
  have v40 : 0 ≤ v4 := (mul_nonneg v20 v20).trans l4
  have v4b : v4 ≤ 2 ^ 411 := by
    have : (h ^ 2) ^ 2 = h ^ 4 := by ring
    rw [this] at b4
    nlinarith
  -- the fifth power
  obtain ⟨c5, f5, -⟩ := outMul_close true f4 f1 (by
    rw [abs_of_nonneg (mul_nonneg v40 v10)]; nlinarith)
  obtain ⟨l5, u5⟩ := up_le c5 v40 v10
  rw [← e4] at c5 f5 l5 u5
  set v5 := value g5.value.toBits
  have b5 := step_5 h1 hh4 v10 u1 b4 u5
  have v50 : 0 ≤ v5 := (mul_nonneg v40 v10).trans l5
  have v5b : v5 ≤ 2 ^ 514 := by nlinarith
  -- the product with the bound
  have dv : value d.toBits * v5 ≤ 2 ^ 100 * 2 ^ 514 := mul_le_mul d1 v5b v50 (by norm_num)
  obtain ⟨cp, fp, -⟩ := outMul_close true fd f5 (by
    rw [abs_of_nonneg (mul_nonneg d0 v50)]; linarith)
  obtain ⟨lp, up⟩ := up_le cp d0 v50
  rw [← e5] at cp fp lp up
  set pv := value p.value.toBits
  have bp := step_d d0 d1 b5 up
  have p0 : 0 ≤ pv := (mul_nonneg d0 v50).trans lp
  have pb : pv ≤ 2 ^ 615 := by
    have t1 : value d.toBits * h ^ 5 ≤ 2 ^ 100 * 2 ^ 505 :=
      mul_le_mul d1 hh5 (by positivity) (by norm_num)
    have a10 : ((1 : ℝ) + 1 / 2 ^ 51) ^ 10 ≤ 2 := by norm_num
    have t2 := mul_le_mul t1 a10 (by positivity) (by norm_num)
    linarith
  -- the product with the binary64 number above 1/2880
  have c0 : 0 ≤ value (0.00034722222222222224 : Float).toBits :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2880).trans errc_value.2
  have pc := mul_le_mul pb errc_upper c0 (by norm_num)
  obtain ⟨cq, -, -⟩ := outMul_close true fp errc_value.1 (by
    rw [abs_of_nonneg (mul_nonneg p0 c0)]
    linarith)
  obtain ⟨-, uq⟩ := up_le cq p0 c0
  rw [← e6] at cq uq
  have hst : cellError x y d = q := by
    rw [ec, ite_eq_left (by simp [c1, c2, c4, c5, cp, cq])]
  rw [hst]
  exact ⟨cq, step_q (mul_nonneg d0 (pow_nonneg h0 5)) c0 errc_upper bp uq⟩

/-- The facts of the cells that valid input gives. -/
def ErrFacts (xs d4 : Array Float) (n : ℕ) : Prop :=
  ∀ i < n, Finite xs[i]!.toBits ∧ Finite xs[i + 1]!.toBits ∧ Finite d4[i]!.toBits ∧
    node xs i ≤ node xs (i + 1) ∧ 0 ≤ value d4[i]!.toBits

/-- The remainder bound of cell `i`. -/
noncomputable def cellE (xs d4 : Array Float) (i : ℕ) : ℝ :=
  value d4[i]!.toBits * width xs i ^ 5 / 2880

theorem cellE_le {xs d4 : Array Float} {i : ℕ} (hx : |node xs i| ≤ 2 ^ 100)
    (hy : |node xs (i + 1)| ≤ 2 ^ 100) (hxy : node xs i ≤ node xs (i + 1))
    (d0 : 0 ≤ value d4[i]!.toBits) (d1 : value d4[i]!.toBits ≤ 2 ^ 100) :
    0 ≤ cellE xs d4 i ∧ cellE xs d4 i ≤ 2 ^ 605 := by
  unfold cellE width
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have h0 : 0 ≤ node xs (i + 1) - node xs i := by linarith
  have h1 : node xs (i + 1) - node xs i ≤ 2 ^ 101 := by linarith
  have h5 : (node xs (i + 1) - node xs i) ^ 5 ≤ (2 ^ 101) ^ 5 := pow_le_pow_left₀ h0 h1 5
  constructor
  · positivity
  · have := mul_le_mul d1 h5 (by positivity) (by norm_num)
    have e : (2 : ℝ) ^ 100 * (2 ^ 101) ^ 5 / 2880 ≤ 2 ^ 605 := by norm_num
    have : value d4[i]!.toBits * (node xs (i + 1) - node xs i) ^ 5 / 2880 ≤
        2 ^ 100 * (2 ^ 101) ^ 5 / 2880 := by
      apply div_le_div_of_nonneg_right this (by norm_num)
    linarith

/-- For cells within `[-2^100, 2^100]` and bounds at most `2^100`, fewer than `2^29` cells give an
accepted bound of the remainders at most `(1 + 2^-20)` times the exact bound plus `n 2^-569`. -/
theorem errorSum_close {xs d4 : Array Float} {n : UInt64} (hn : n.toNat ≤ 2 ^ 29)
    (hc : ErrFacts xs d4 n.toNat) (hb : ∀ i ≤ n.toNat, |node xs i| ≤ 2 ^ 100)
    (hl : ∀ i < n.toNat, value d4[i]!.toBits ≤ 2 ^ 100) :
    (errorSum xs d4 n).status = 0 ∧
      value (errorSum xs d4 n).value.toBits ≤
        errorPart xs d4 n.toNat * (1 + 1 / 2 ^ 20) + n.toNat / 2 ^ 569 := by
  have hn64 : n.toNat < 2 ^ 64 := n.toNat_lt
  set Q : ℕ → ℝ := fun k =>
    ∑ i ∈ Finset.range k, (cellE xs d4 i * (1 + 1 / 2 ^ 47) + 1 / 2 ^ 570) with hQ
  have hE : ∀ i < n.toNat, 0 ≤ cellE xs d4 i ∧ cellE xs d4 i ≤ 2 ^ 605 := fun i hi => by
    obtain ⟨-, -, -, l1, l2⟩ := hc i hi
    exact cellE_le (hb i hi.le) (hb (i + 1) hi) l1 l2 (hl i hi)
  have hQ0 : ∀ k ≤ n.toNat, 0 ≤ Q k ∧ Q k ≤ k * 2 ^ 607 := fun k hk => by
    refine ⟨Finset.sum_nonneg fun i hi => by
      have := (hE i (by have := Finset.mem_range.mp hi; omega)).1; positivity, ?_⟩
    calc Q k ≤ ∑ i ∈ Finset.range k, (2 : ℝ) ^ 607 := Finset.sum_le_sum fun i hi => by
          have := (hE i (by have := Finset.mem_range.mp hi; omega)).2
          nlinarith
      _ = k * 2 ^ 607 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [errorSum_eq]
  have key := LeanExe.Dialect.loop_induction (n := n) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      if s.status == 0 && (cellError xs[i.toNat]! xs[(i + 1).toNat]! d4[i.toNat]!).status == 0
      then outAdd true s.value (cellError xs[i.toNat]! xs[(i + 1).toNat]! d4[i.toNat]!).value
      else ⟨1, 0.0⟩)
    (fun k s => k ≤ n.toNat → s.status = 0 ∧ Finite s.value.toBits ∧ 0 ≤ value s.value.toBits ∧
      value s.value.toBits ≤ (1 + 2 * k / 2 ^ 51) * Q k + 2 * k / 2 ^ 1074)
    (fun _ => ⟨rfl, zero_lit_value.1, by rw [zero_lit_value.2], by
      simp [hQ, zero_lit_value.2]⟩)
    (fun k s hk ih hkn => by
      obtain ⟨s0, fs, sn, su⟩ := ih (by omega)
      obtain ⟨fx, fy, fd, l1, l2⟩ := hc k hk
      obtain ⟨cq, uq⟩ := cellError_close fx fy fd l1 (hb k hk.le) (hb (k + 1) hk) l2 (hl k hk)
      obtain ⟨fq, lq⟩ := cellError_lower cq l1 l2
      obtain ⟨r0, r1⟩ := hE k hk
      obtain ⟨q0, q1⟩ := hQ0 k hk.le
      rw [ofNat_toNat (by omega), Library.Numerics.Integration.ofNat_succ_toNat (by omega)]
      have hcd : (s.status == 0 && (cellError xs[k]! xs[k + 1]! d4[k]!).status == 0) = true := by
        simp [s0, cq]
      rw [ite_eq_left hcd]
      set q := value (cellError xs[k]! xs[k + 1]! d4[k]!).value.toBits
      change cellE xs d4 k ≤ q at lq
      change q ≤ cellE xs d4 k * (1 + 1 / 2 ^ 47) + 1 / 2 ^ 570 at uq
      have hkr : (k : ℝ) < 2 ^ 29 := by exact_mod_cast (lt_of_lt_of_le hk hn)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hsum : value s.value.toBits + q ≤ 2 ^ 899 := by
        have hQk : Q k ≤ 2 ^ 29 * 2 ^ 607 := q1.trans (by nlinarith)
        have h2k : 2 * (k : ℝ) / 2 ^ 51 ≤ 1 := by
          rw [div_le_one (by norm_num)]; nlinarith
        have : (1 + 2 * (k : ℝ) / 2 ^ 51) * Q k ≤ 2 * (2 ^ 29 * 2 ^ 607) := by nlinarith
        nlinarith
      have hsq0 : 0 ≤ value s.value.toBits + q := by linarith
      obtain ⟨cn, fn, nn⟩ := Library.Numerics.LinearAlgebra.Interval.outAdd_close true fs fq
        (by rw [abs_of_nonneg hsq0]; exact hsum)
      have un := (Library.Numerics.Integration.outAdd_up cn).2
      have hnn := (abs_le.mp nn).2
      rw [abs_of_nonneg hsq0] at hnn
      have eQ : Q (k + 1) = Q k + (cellE xs d4 k * (1 + 1 / 2 ^ 47) + 1 / 2 ^ 570) := by
        simp only [hQ]
        rw [Finset.sum_range_succ]
      refine ⟨cn, fn, by linarith, ?_⟩
      rw [eQ]
      push_cast
      nlinarith)
  obtain ⟨s0, -, -, su⟩ := key le_rfl
  refine ⟨s0, su.trans ?_⟩
  have hR : Q n.toNat = errorPart xs d4 n.toNat * (1 + 1 / 2 ^ 47) + n.toNat / 2 ^ 570 := by
    simp only [hQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [errorPart, Finset.sum_mul]
    unfold cellE
    ring
  rw [hR]
  have hNr : (n.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn
  have hE0 : 0 ≤ errorPart xs d4 n.toNat :=
    Finset.sum_nonneg fun i hi => (hE i (Finset.mem_range.mp hi)).1
  have hN0 : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
  nlinarith

/-! ### The values -/

/-- The larger magnitude of the ends `lo` and `hi`. -/
noncomputable abbrev emag (lo hi : Float) : ℝ := max |value lo.toBits| |value hi.toBits|

theorem add_ends {P Q : Interval} (h : (add P Q).status = 0) :
    P.status = 0 ∧ Q.status = 0 ∧ (outAdd false P.lo Q.lo).status = 0 ∧
      (outAdd true P.hi Q.hi).status = 0 ∧ (add P Q).lo = (outAdd false P.lo Q.lo).value ∧
      (add P Q).hi = (outAdd true P.hi Q.hi).value := by
  unfold add at h ⊢
  obtain ⟨hok, hl, hh, he⟩ := join_accepted h
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rw [he]
  exact ⟨hok.1, hok.2, hl, hh, rfl, rfl⟩

theorem add_near {P Q : Interval} (h : (add P Q).status = 0) :
    |value (add P Q).lo.toBits - (value P.lo.toBits + value Q.lo.toBits)| ≤
        |value P.lo.toBits + value Q.lo.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 ∧
      |value (add P Q).hi.toBits - (value P.hi.toBits + value Q.hi.toBits)| ≤
        |value P.hi.toBits + value Q.hi.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  obtain ⟨-, -, c1, c2, e1, e2⟩ := add_ends h
  rw [e1, e2]
  exact ⟨outAdd_near c1, outAdd_near c2⟩

theorem sixth_facts :
    0 < value (0.16666666666666666 : Float).toBits ∧
      value (0.16666666666666666 : Float).toBits ≤ value (0.16666666666666669 : Float).toBits ∧
      |value (0.16666666666666666 : Float).toBits - 1 / 6| ≤ 1 / 2 ^ 55 ∧
      |value (0.16666666666666669 : Float).toBits - 1 / 6| ≤ 1 / 2 ^ 55 := by
  have hb1 : (0.16666666666666666 : Float).toBits = 0x3FC5555555555555 := by decide +kernel
  have hb2 : (0.16666666666666669 : Float).toBits = 0x3FC5555555555556 := by decide +kernel
  rw [hb1, hb2, ← LeanExe.ProofKit.PolyBound.ratOfWord_cast,
    ← LeanExe.ProofKit.PolyBound.ratOfWord_cast]
  have q1 : 6004799503160661 / 36028797018963968 = LeanExe.ProofKit.PolyBound.ratOfWord 0x3FC5555555555555 := by
    decide +kernel
  have q2 : 3002399751580331 / 18014398509481984 = LeanExe.ProofKit.PolyBound.ratOfWord 0x3FC5555555555556 := by
    decide +kernel
  rw [← q1, ← q2]
  norm_num [abs_le]

/-- Two values within `e` of `z` have their smaller and their larger value within `e` of `z`. -/
theorem min_near {a b z e : ℝ} (ha : |a - z| ≤ e) (hb : |b - z| ≤ e) : |min a b - z| ≤ e := by
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

theorem max_near {a b z e : ℝ} (ha : |a - z| ≤ e) (hb : |b - z| ≤ e) : |max a b - z| ≤ e := by
  rcases max_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

/-- The corner products with an interval of positive numbers: for `t ≤ t'` and `0 < c ≤ c'`,
the smallest is `min (t c) (t c')` and the largest `max (t' c) (t' c')`. -/
theorem corners_pos {t t' c c' : ℝ} (ht : t ≤ t') (hc : 0 < c) (hcc : c ≤ c') :
    prodLow t t' c c' = min (t * c) (t * c') ∧ prodHigh t t' c c' = max (t' * c) (t' * c') := by
  have h1 : t * c ≤ t' * c := mul_le_mul_of_nonneg_right ht hc.le
  have h2 : t * c' ≤ t' * c' := mul_le_mul_of_nonneg_right ht (hc.le.trans hcc)
  unfold prodLow prodHigh
  constructor
  · exact min_eq_left (min_le_min h1 h2)
  · exact max_eq_right (max_le_max h1 h2)

/-- The real chain of one end of `cellValue`: the sums `t1` and `t` of the operands' ends,
rounded, are within `K 2^-49 + 2^-1071` of the exact sum. -/
theorem sum_chain {u v w m t1 t um vm wm : ℝ} (hu : |u| ≤ um) (hv : |v| ≤ vm) (hw : |w| ≤ wm)
    (hm : |m - 4 * v| ≤ 4 * vm / 2 ^ 51 + 1 / 2 ^ 1073)
    (h1 : |t1 - (u + m)| ≤ |u + m| / 2 ^ 51 + 1 / 2 ^ 1074)
    (h2 : |t - (t1 + w)| ≤ |t1 + w| / 2 ^ 51 + 1 / 2 ^ 1074) :
    |t - (u + 4 * v + w)| ≤ (um + 4 * vm + wm) / 2 ^ 49 + 1 / 2 ^ 1071 := by
  have vm0 : 0 ≤ vm := (abs_nonneg _).trans hv
  have am : |m| ≤ 4 * vm + 4 * vm / 2 ^ 51 + 1 / 2 ^ 1073 := by
    have := abs_sub_abs_le_abs_sub m (4 * v)
    have : |4 * v| = 4 * |v| := by rw [abs_mul]; norm_num
    linarith
  have aum : |u + m| ≤ um + 4 * vm + 4 * vm / 2 ^ 51 + 1 / 2 ^ 1073 :=
    (abs_add_le u m).trans (by linarith)
  have at1 : |t1| ≤ |u + m| + |u + m| / 2 ^ 51 + 1 / 2 ^ 1074 := by
    have := abs_sub_abs_le_abs_sub t1 (u + m)
    linarith
  have at1w : |t1 + w| ≤ |t1| + wm := (abs_add_le t1 w).trans (by linarith)
  have um0 : 0 ≤ um := (abs_nonneg _).trans hu
  have wm0 : 0 ≤ wm := (abs_nonneg _).trans hw
  rw [abs_le] at hm h1 h2 ⊢
  constructor <;> linarith [abs_nonneg (u + m), abs_nonneg (t1 + w), abs_nonneg t1]

/-- The real chain of the product by the interval of `1/6`. -/
theorem end_chain {V p t T K B mg : ℝ} (hK : 0 ≤ K) (hB : B = K * (1 + 1 / 2 ^ 49) + 1 / 2 ^ 1071)
    (hT : |t - T| ≤ K / 2 ^ 49 + 1 / 2 ^ 1071) (hmg : mg ≤ B * (1 / 6 + 1 / 2 ^ 55))
    (hV : |V - p| ≤ mg / 2 ^ 51 + 1 / 2 ^ 1073) (hp : |p - t / 6| ≤ B / 2 ^ 55) :
    |V - T / 6| ≤ K / 2 ^ 50 + 1 / 2 ^ 1072 := by
  subst hB
  rw [abs_le] at hT hV hp ⊢
  constructor <;> linarith

/-- The smaller and the larger corner product with the interval of `1/6` lie within
`|t| 2^-55` of `t/6`. -/
theorem sixth_corner {t : ℝ} :
    |min (t * value (0.16666666666666666 : Float).toBits)
        (t * value (0.16666666666666669 : Float).toBits) - t / 6| ≤ |t| / 2 ^ 55 ∧
      |max (t * value (0.16666666666666666 : Float).toBits)
        (t * value (0.16666666666666669 : Float).toBits) - t / 6| ≤ |t| / 2 ^ 55 := by
  obtain ⟨-, -, d1, d2⟩ := sixth_facts
  have k : ∀ c : ℝ, |c - 1 / 6| ≤ 1 / 2 ^ 55 → |t * c - t / 6| ≤ |t| / 2 ^ 55 := fun c hc => by
    rw [show t * c - t / 6 = t * (c - 1 / 6) by ring, abs_mul]
    calc |t| * |c - 1 / 6| ≤ |t| * (1 / 2 ^ 55) := mul_le_mul_of_nonneg_left hc (abs_nonneg t)
      _ = |t| / 2 ^ 55 := by ring
  exact ⟨min_near (k _ d1) (k _ d2), max_near (k _ d1) (k _ d2)⟩

/-- **The distance of a cell's value.**  The ends of an accepted `cellValue` of finite ordered
operands lie within `K 2^-50 + 2^-1072` of `(ul + 4 vl + wl)/6` and `(uh + 4 vh + wh)/6`, for `K`
the sum of the operands' magnitudes with the weights 1, 4, 1. -/
theorem cellValue_near {ul uh vl vh wl wh : Float} (h : (cellValue ul uh vl vh wl wh).status = 0)
    (fu : Finite ul.toBits) (fu' : Finite uh.toBits) (ou : value ul.toBits ≤ value uh.toBits)
    (fv : Finite vl.toBits) (fv' : Finite vh.toBits) (ov : value vl.toBits ≤ value vh.toBits)
    (fw : Finite wl.toBits) (fw' : Finite wh.toBits) (ow : value wl.toBits ≤ value wh.toBits) :
    |value (cellValue ul uh vl vh wl wh).lo.toBits -
        (value ul.toBits + 4 * value vl.toBits + value wl.toBits) / 6| ≤
        (emag ul uh + 4 * emag vl vh + emag wl wh) / 2 ^ 50 + 1 / 2 ^ 1072 ∧
      |value (cellValue ul uh vl vh wl wh).hi.toBits -
        (value uh.toBits + 4 * value vh.toBits + value wh.toBits) / 6| ≤
        (emag ul uh + 4 * emag vl vh + emag wl wh) / 2 ^ 50 + 1 / 2 ^ 1072 := by
  set K := emag ul uh + 4 * emag vl vh + emag wl wh with hK
  have K0 : 0 ≤ K := by positivity
  unfold cellValue at h ⊢
  set M := mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩ with hM
  set T1 := add ⟨0, ul, uh⟩ M with hT1
  set T := add T1 ⟨0, wl, wh⟩ with hT
  obtain ⟨sT, -, -⟩ := mul_sound h
  obtain ⟨sT1, -, -, -, -, -⟩ := add_ends sT
  obtain ⟨-, sM, -, -, -, -⟩ := add_ends sT1
  -- the product by 4
  have nM := mul_near sM
  have f4 := four_value
  simp only [f4.2] at nM
  have pl : prodLow 4 4 (value vl.toBits) (value vh.toBits) = 4 * value vl.toBits := by
    unfold prodLow; simp only [min_self]; exact min_eq_left (by linarith)
  have ph : prodHigh 4 4 (value vl.toBits) (value vh.toBits) = 4 * value vh.toBits := by
    unfold prodHigh; simp only [max_self]; exact max_eq_right (by linarith)
  have mg4 : mag2 (⟨0, 4.0, 4.0⟩ : Interval) ⟨0, vl, vh⟩ = 4 * emag vl vh := by
    simp only [mag2, f4.2, max_self]; norm_num
  rw [pl, ph, mg4] at nM
  -- the two sums
  have nT1 := add_near sT1
  have nT := add_near sT
  have hu : |value ul.toBits| ≤ emag ul uh := le_max_left _ _
  have hu' : |value uh.toBits| ≤ emag ul uh := le_max_right _ _
  have hv : |value vl.toBits| ≤ emag vl vh := le_max_left _ _
  have hv' : |value vh.toBits| ≤ emag vl vh := le_max_right _ _
  have hw : |value wl.toBits| ≤ emag wl wh := le_max_left _ _
  have hw' : |value wh.toBits| ≤ emag wl wh := le_max_right _ _
  have cl := sum_chain hu hv hw (by rw [mul_div_assoc] at nM ⊢; exact nM.1) nT1.1 nT.1
  have ch := sum_chain hu' hv' hw' (by rw [mul_div_assoc] at nM ⊢; exact nM.2) nT1.2 nT.2
  rw [← hK] at cl ch
  -- the ends of T are ordered and bounded
  have cT : Contains T (value ul.toBits + 4 * value vl.toBits + value wl.toBits) := by
    obtain ⟨-, -, ha⟩ := add_sound sT
    obtain ⟨-, -, hb⟩ := add_sound sT1
    obtain ⟨-, -, hm⟩ := mul_sound sM
    exact ha _ _ (hb _ _ ⟨rfl, fu, fu', le_rfl, ou⟩ (hm _ _ four_contains ⟨rfl, fv, fv', le_rfl, ov⟩))
      ⟨rfl, fw, fw', le_rfl, ow⟩
  have oT : value T.lo.toBits ≤ value T.hi.toBits := cT.2.2.2.1.trans cT.2.2.2.2
  set B := K * (1 + 1 / 2 ^ 49) + 1 / 2 ^ 1071 with hB
  have tK : |value ul.toBits + 4 * value vl.toBits + value wl.toBits| ≤ K := by
    have := abs_add_le (value ul.toBits + 4 * value vl.toBits) (value wl.toBits)
    have := abs_add_le (value ul.toBits) (4 * value vl.toBits)
    have : |4 * value vl.toBits| = 4 * |value vl.toBits| := by rw [abs_mul]; norm_num
    linarith
  have tK' : |value uh.toBits + 4 * value vh.toBits + value wh.toBits| ≤ K := by
    have := abs_add_le (value uh.toBits + 4 * value vh.toBits) (value wh.toBits)
    have := abs_add_le (value uh.toBits) (4 * value vh.toBits)
    have : |4 * value vh.toBits| = 4 * |value vh.toBits| := by rw [abs_mul]; norm_num
    linarith
  have bt : |value T.lo.toBits| ≤ B := by
    have := abs_sub_abs_le_abs_sub (value T.lo.toBits)
      (value ul.toBits + 4 * value vl.toBits + value wl.toBits)
    rw [hB]; linarith
  have bt' : |value T.hi.toBits| ≤ B := by
    have := abs_sub_abs_le_abs_sub (value T.hi.toBits)
      (value uh.toBits + 4 * value vh.toBits + value wh.toBits)
    rw [hB]; linarith
  -- the product by the interval of 1/6
  obtain ⟨c0, cc, d1, d2⟩ := sixth_facts
  have nV := mul_near h
  obtain ⟨pl6, ph6⟩ := corners_pos oT c0 cc
  have mgV : mag2 T ⟨0, 0.16666666666666666, 0.16666666666666669⟩ ≤ B * (1 / 6 + 1 / 2 ^ 55) := by
    unfold mag2
    have hmx : max |value T.lo.toBits| |value T.hi.toBits| ≤ B := max_le bt bt'
    have hc : max |value (0.16666666666666666 : Float).toBits|
        |value (0.16666666666666669 : Float).toBits| ≤ 1 / 6 + 1 / 2 ^ 55 := by
      rw [abs_le] at d1 d2
      refine max_le ?_ ?_
      · rw [abs_of_pos c0]; linarith
      · rw [abs_of_pos (c0.trans_le cc)]; linarith
    exact mul_le_mul hmx hc (by positivity) (by positivity)
  obtain ⟨sl, sh⟩ := sixth_corner (t := value T.lo.toBits)
  obtain ⟨sl', sh'⟩ := sixth_corner (t := value T.hi.toBits)
  refine ⟨end_chain K0 hB cl mgV (by rw [← pl6]; exact nV.1) (sl.trans ?_),
    end_chain K0 hB ch mgV (by rw [← ph6]; exact nV.2) (sh'.trans ?_)⟩
  · exact div_le_div_of_nonneg_right bt (by norm_num)
  · exact div_le_div_of_nonneg_right bt' (by norm_num)

/-- Finite ordered operands of magnitude at most `2^700` give an accepted `cellValue`. -/
theorem cellValue_accepts {ul uh vl vh wl wh : Float}
    (fu : Finite ul.toBits) (fu' : Finite uh.toBits)
    (fv : Finite vl.toBits) (fv' : Finite vh.toBits) (ov : value vl.toBits ≤ value vh.toBits)
    (fw : Finite wl.toBits) (fw' : Finite wh.toBits)
    (bu : emag ul uh ≤ 2 ^ 700) (bv : emag vl vh ≤ 2 ^ 700) (bw : emag wl wh ≤ 2 ^ 700) :
    (cellValue ul uh vl vh wl wh).status = 0 := by
  unfold cellValue
  have f4 := four_value
  have hu : |value ul.toBits| ≤ 2 ^ 700 := (le_max_left _ _).trans bu
  have hu' : |value uh.toBits| ≤ 2 ^ 700 := (le_max_right _ _).trans bu
  have hw : |value wl.toBits| ≤ 2 ^ 700 := (le_max_left _ _).trans bw
  have hw' : |value wh.toBits| ≤ 2 ^ 700 := (le_max_right _ _).trans bw
  -- the product by 4
  have sM : (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).status = 0 := by
    refine mul_accepts rfl rfl f4.1 f4.1 fv fv' ?_
    simp only [mag2, f4.2, max_self]
    have : |(4 : ℝ)| = 4 := by norm_num
    rw [this]
    linarith
  have nM := mul_near sM
  obtain ⟨fMl, fMh⟩ := mul_finite sM
  have pl : prodLow (value (4.0 : Float).toBits) (value (4.0 : Float).toBits) (value vl.toBits)
      (value vh.toBits) = 4 * value vl.toBits := by
    rw [f4.2]; unfold prodLow; simp only [min_self]; exact min_eq_left (by linarith)
  have ph : prodHigh (value (4.0 : Float).toBits) (value (4.0 : Float).toBits) (value vl.toBits)
      (value vh.toBits) = 4 * value vh.toBits := by
    rw [f4.2]; unfold prodHigh; simp only [max_self]; exact max_eq_right (by linarith)
  have mg4 : mag2 (⟨0, 4.0, 4.0⟩ : Interval) ⟨0, vl, vh⟩ ≤ 4 * 2 ^ 700 := by
    simp only [mag2, f4.2, max_self]
    have : |(4 : ℝ)| = 4 := by norm_num
    rw [this]; linarith
  simp only at nM
  rw [pl, ph] at nM
  have bMl : |value (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).lo.toBits| ≤ 2 ^ 703 := by
    have := abs_sub_abs_le_abs_sub (value (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).lo.toBits)
      (4 * value vl.toBits)
    have h4 : |4 * value vl.toBits| ≤ 4 * 2 ^ 700 := by
      rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans bv) (by norm_num)
    linarith [nM.1]
  have bMh : |value (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).hi.toBits| ≤ 2 ^ 703 := by
    have := abs_sub_abs_le_abs_sub (value (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).hi.toBits)
      (4 * value vh.toBits)
    have h4 : |4 * value vh.toBits| ≤ 4 * 2 ^ 700 := by
      rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans bv) (by norm_num)
    linarith [nM.2]
  -- the first sum
  obtain ⟨a1, g1, n1⟩ := Library.Numerics.LinearAlgebra.Interval.outAdd_close false fu fMl
    ((abs_add_le _ _).trans (by linarith))
  obtain ⟨a2, g2, n2⟩ := Library.Numerics.LinearAlgebra.Interval.outAdd_close true fu' fMh
    ((abs_add_le _ _).trans (by linarith))
  have sT1 : (add ⟨0, ul, uh⟩ (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩)).status = 0 := by
    unfold add
    rw [Library.Numerics.Interval.join_status]
    exact ⟨by simp [sM], a1, a2⟩
  obtain ⟨-, -, -, -, e1, e2⟩ := add_ends sT1
  have b1 : |value (add ⟨0, ul, uh⟩ (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩)).lo.toBits| ≤ 2 ^ 705 := by
    rw [e1]
    have := abs_sub_abs_le_abs_sub (value (outAdd false ul
      (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).lo).value.toBits)
      (value ul.toBits + value (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).lo.toBits)
    have := abs_add_le (value ul.toBits) (value (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).lo.toBits)
    linarith
  have b1' : |value (add ⟨0, ul, uh⟩ (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩)).hi.toBits| ≤ 2 ^ 705 := by
    rw [e2]
    have := abs_sub_abs_le_abs_sub (value (outAdd true uh
      (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).hi).value.toBits)
      (value uh.toBits + value (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).hi.toBits)
    have := abs_add_le (value uh.toBits) (value (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩).hi.toBits)
    linarith
  have f1 : Finite (add ⟨0, ul, uh⟩ (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩)).lo.toBits := by rw [e1]; exact g1
  have f1' : Finite (add ⟨0, ul, uh⟩ (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩)).hi.toBits := by rw [e2]; exact g2
  -- the second sum
  set T1 := add ⟨0, ul, uh⟩ (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩)
  obtain ⟨a3, g3, n3⟩ := Library.Numerics.LinearAlgebra.Interval.outAdd_close false f1 fw
    ((abs_add_le _ _).trans (by linarith))
  obtain ⟨a4, g4, n4⟩ := Library.Numerics.LinearAlgebra.Interval.outAdd_close true f1' fw'
    ((abs_add_le _ _).trans (by linarith))
  have sT : (add T1 ⟨0, wl, wh⟩).status = 0 := by
    unfold add
    rw [Library.Numerics.Interval.join_status]
    exact ⟨by simp [sT1], a3, a4⟩
  obtain ⟨-, -, -, -, e3, e4⟩ := add_ends sT
  have b2 : |value (add T1 ⟨0, wl, wh⟩).lo.toBits| ≤ 2 ^ 707 := by
    rw [e3]
    have := abs_sub_abs_le_abs_sub (value (outAdd false T1.lo wl).value.toBits)
      (value T1.lo.toBits + value wl.toBits)
    have := abs_add_le (value T1.lo.toBits) (value wl.toBits)
    linarith
  have b2' : |value (add T1 ⟨0, wl, wh⟩).hi.toBits| ≤ 2 ^ 707 := by
    rw [e4]
    have := abs_sub_abs_le_abs_sub (value (outAdd true T1.hi wh).value.toBits)
      (value T1.hi.toBits + value wh.toBits)
    have := abs_add_le (value T1.hi.toBits) (value wh.toBits)
    linarith
  -- the product by the interval of 1/6
  obtain ⟨c0, cc, d1, d2⟩ := sixth_facts
  refine mul_accepts sT rfl (by rw [e3]; exact g3) (by rw [e4]; exact g4) sixthLo_value.1
    sixthHi_value.1 ?_
  unfold mag2
  have hmx : max |value (add T1 ⟨0, wl, wh⟩).lo.toBits| |value (add T1 ⟨0, wl, wh⟩).hi.toBits| ≤
      2 ^ 707 := max_le b2 b2'
  have hc : max |value (0.16666666666666666 : Float).toBits|
      |value (0.16666666666666669 : Float).toBits| ≤ 1 := by
    rw [abs_le] at d1 d2
    refine max_le ?_ ?_
    · rw [abs_of_pos c0]; linarith
    · rw [abs_of_pos (c0.trans_le cc)]; linarith
  have := mul_le_mul hmx hc (by positivity) (by positivity)
  linarith

/-! ### The result -/

/-- The arithmetic of the distance of one end: `x` is the widened end of the panels' end `p`, `q`
the panels' exact end, `r` the rule's exact end, `R'` and `E'` the computed and the exact remainder
with the end's sign, `pm` and `vm` the panel integrator's magnitudes, `W = b - a`. -/
theorem end_dist {x p q r R R' E E' N S Z W pm vm : ℝ} (N0 : 0 ≤ N) (N1 : N ≤ 2 ^ 29)
    (S0 : 0 ≤ S) (Z0 : 0 ≤ Z) (E0 : 0 ≤ E) (W0 : 0 ≤ W) (W1 : W ≤ 2 ^ 101)
    (hx : |x - (p + R')| ≤ |p + R'| / 2 ^ 51 + 1 / 2 ^ 1074)
    (hp : |p - q| ≤ (N + 2) * (pm / 2 ^ 48 + 1 / 2 ^ 1071) + vm / 2 ^ 1073)
    (hq : |q - r| ≤ S / 2 ^ 50 + W / 2 ^ 1072) (hqm : |q| ≤ pm)
    (hR' : |R'| ≤ R) (hRE : |R' - E'| ≤ R - E)
    (hR : R ≤ E * (1 + 1 / 2 ^ 20) + N / 2 ^ 569)
    (hpm : pm ≤ S / 5 + W / 2 ^ 1072) (hvm : vm ≤ Z / 5 + N / 2 ^ 1072) :
    |x - (r + E')| ≤ (N + 3) * ((S + E) / 2 ^ 47 + 1 / 2 ^ 960) + E / 2 ^ 20 + N / 2 ^ 568 +
      Z / 2 ^ 1070 := by
  have t1 : (N + 2) * pm ≤ (N + 2) * (S / 5 + W / 2 ^ 1072) :=
    mul_le_mul_of_nonneg_left hpm (by linarith)
  have t2 : N * S ≥ 0 := mul_nonneg N0 S0
  have t3 : N * E ≥ 0 := mul_nonneg N0 E0
  have t4 : N * W ≤ 2 ^ 29 * 2 ^ 101 := mul_le_mul N1 W1 W0 (by norm_num)
  have t5 : N * W ≥ 0 := mul_nonneg N0 W0
  have ap : |p| ≤ pm + ((N + 2) * (pm / 2 ^ 48 + 1 / 2 ^ 1071) + vm / 2 ^ 1073) := by
    have := abs_sub_abs_le_abs_sub p q
    linarith
  have apR : |p + R'| ≤ pm + ((N + 2) * (pm / 2 ^ 48 + 1 / 2 ^ 1071) + vm / 2 ^ 1073) + R :=
    (abs_add_le p R').trans (by linarith)
  have tri : |x - (r + E')| ≤ |x - (p + R')| + |p - q| + |q - r| + |R' - E'| := by
    have e : x - (r + E') = (x - (p + R')) + (p - q) + (q - r) + (R' - E') := by ring
    rw [e]
    calc _ ≤ |x - (p + R') + (p - q) + (q - r)| + |R' - E'| := abs_add_le _ _
      _ ≤ |x - (p + R') + (p - q)| + |q - r| + |R' - E'| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  nlinarith

/-- The sum of the widths of a valid mesh is `b - a`. -/
theorem sum_width {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b) :
    ∑ i ∈ Finset.range mlo.size, width xs i = value b.toBits - value a.toBits := by
  have hx : xs.size = mlo.size + 1 := hV.1.1
  have h0 : node xs 0 = value a.toBits := hV.1.2.2.1.2.2.2.2.1
  have hn : node xs mlo.size = value b.toBits := by
    rw [← hV.1.2.2.1.2.2.2.2.2.1, hx]; rfl
  unfold width
  rw [Finset.sum_range_sub (fun i => node xs i), hn, h0]

/-- On valid input with accepted values, each value interval's ends lie within
`Kᵢ 2^-50 + 2^-1072` of the rule's exact ends on the cell and are at most `Kᵢ/5 + 2^-1072` in
magnitude. -/
theorem values_near {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float} (h4 : mlo.size < 2 ^ 64)
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b)
    (hvo : ∀ k < mlo.size,
      (cellValue vlo[k]! vhi[k]! mlo[k]! mhi[k]! vlo[k + 1]! vhi[k + 1]!).status = 0)
    {i : ℕ} (hi : i < mlo.size) :
    |value (vLo vlo vhi mlo mhi mlo.size.toUInt64)[i]!.toBits -
        (value vlo[i]!.toBits + 4 * value mlo[i]!.toBits + value vlo[i + 1]!.toBits) / 6| ≤
        cellMag vlo vhi mlo mhi i / 2 ^ 50 + 1 / 2 ^ 1072 ∧
      |value (vHi vlo vhi mlo mhi mlo.size.toUInt64)[i]!.toBits -
        (value vhi[i]!.toBits + 4 * value mhi[i]!.toBits + value vhi[i + 1]!.toBits) / 6| ≤
        cellMag vlo vhi mlo mhi i / 2 ^ 50 + 1 / 2 ^ 1072 ∧
      max |value (vLo vlo vhi mlo mhi mlo.size.toUInt64)[i]!.toBits|
        |value (vHi vlo vhi mlo mhi mlo.size.toUInt64)[i]!.toBits| ≤
        cellMag vlo vhi mlo mhi i / 5 + 1 / 2 ^ 1072 := by
  obtain ⟨-, -, hg⟩ := values_of vlo vhi mlo mhi h4
  obtain ⟨e1, e2⟩ := hg i hi
  rw [e1, e2]
  have hx : xs.size = mlo.size + 1 := hV.1.1
  obtain ⟨fv1, fv2, lv⟩ := hV.2.2.2.2.1 i (by omega)
  obtain ⟨fw1, fw2, lw⟩ := hV.2.2.2.2.1 (i + 1) (by omega)
  obtain ⟨fm1, fm2, lm⟩ := hV.1.2.2.2 i hi
  obtain ⟨nl, nh⟩ := cellValue_near (hvo i hi) fv1 fv2 lv fm1 fm2 lm fw1 fw2 lw
  have K0 : 0 ≤ cellMag vlo vhi mlo mhi i := by unfold cellMag endMag; positivity
  have ab : ∀ u v w : Float, |value u.toBits| ≤ endMag vlo vhi i →
      |value v.toBits| ≤ endMag mlo mhi i → |value w.toBits| ≤ endMag vlo vhi (i + 1) →
      |(value u.toBits + 4 * value v.toBits + value w.toBits) / 6| ≤
        cellMag vlo vhi mlo mhi i / 6 := fun u v w hu hv hw => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have := abs_add_le (value u.toBits + 4 * value v.toBits) (value w.toBits)
    have := abs_add_le (value u.toBits) (4 * value v.toBits)
    have : |4 * value v.toBits| = 4 * |value v.toBits| := by rw [abs_mul]; norm_num
    unfold cellMag
    linarith
  have al := ab vlo[i]! mlo[i]! vlo[i + 1]! (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  have ah := ab vhi[i]! mhi[i]! vhi[i + 1]! (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _)
  refine ⟨nl, nh, max_le ?_ ?_⟩
  · have := abs_sub_abs_le_abs_sub (value (cellValue vlo[i]! vhi[i]! mlo[i]! mhi[i]! vlo[i + 1]!
      vhi[i + 1]!).lo.toBits)
      ((value vlo[i]!.toBits + 4 * value mlo[i]!.toBits + value vlo[i + 1]!.toBits) / 6)
    have k : emag vlo[i]! vhi[i]! + 4 * emag mlo[i]! mhi[i]! + emag vlo[i + 1]! vhi[i + 1]! =
      cellMag vlo vhi mlo mhi i := rfl
    rw [k] at nl
    linarith
  · have := abs_sub_abs_le_abs_sub (value (cellValue vlo[i]! vhi[i]! mlo[i]! mhi[i]! vlo[i + 1]!
      vhi[i + 1]!).hi.toBits)
      ((value vhi[i]!.toBits + 4 * value mhi[i]!.toBits + value vhi[i + 1]!.toBits) / 6)
    have k : emag vlo[i]! vhi[i]! + 4 * emag mlo[i]! mhi[i]! + emag vlo[i + 1]! vhi[i + 1]! =
      cellMag vlo vhi mlo mhi i := rfl
    rw [k] at nh
    linarith

/-- The sums of the panels against the rule: on valid input with accepted values, the panel
integrator's exact ends of the panels lie within `ruleMag 2^-50 + (b - a) 2^-1072` of `ruleLow` and
`ruleHigh`, and the panel integrator's magnitudes are at most `ruleMag/5` and `valMag/5` plus
absolute terms. -/
theorem panels_facts {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float} (h4 : mlo.size < 2 ^ 64)
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b)
    (hvo : ∀ k < mlo.size,
      (cellValue vlo[k]! vhi[k]! mlo[k]! mhi[k]! vlo[k + 1]! vhi[k + 1]!).status = 0) :
    let fl := vLo vlo vhi mlo mhi mlo.size.toUInt64
    let fh := vHi vlo vhi mlo mhi mlo.size.toUInt64
    let W := value b.toBits - value a.toBits
    |Library.Numerics.Integration.panelLow xs fl - ruleLow xs vlo mlo| ≤
        ruleMag xs vlo vhi mlo mhi / 2 ^ 50 + W / 2 ^ 1072 ∧
      |Library.Numerics.Integration.panelHigh xs fl fh - ruleHigh xs vhi mhi| ≤
        ruleMag xs vlo vhi mlo mhi / 2 ^ 50 + W / 2 ^ 1072 ∧
      Library.Numerics.Integration.panelMag xs fl fh ≤
        ruleMag xs vlo vhi mlo mhi / 5 + W / 2 ^ 1072 ∧
      Library.Numerics.Integration.valueMag fl fh ≤
        valMag vlo vhi mlo mhi / 5 + mlo.size / 2 ^ 1072 ∧
      |Library.Numerics.Integration.panelLow xs fl| ≤ Library.Numerics.Integration.panelMag xs fl fh ∧
      |Library.Numerics.Integration.panelHigh xs fl fh| ≤
        Library.Numerics.Integration.panelMag xs fl fh := by
  intro fl fh W
  obtain ⟨z1, z2, -⟩ := values_of vlo vhi mlo mhi h4
  have hmh : mhi.size = mlo.size := hV.1.2.1
  have hw : ∀ i ∈ Finset.range mlo.size, 0 ≤ width xs i := fun i hi =>
    width_nonneg hV (Finset.mem_range.mp hi)
  have hsw := sum_width hV
  have hW : W = ∑ i ∈ Finset.range mlo.size, width xs i := hsw.symm
  have nr := fun i (hi : i ∈ Finset.range mlo.size) =>
    values_near h4 hV hvo (Finset.mem_range.mp hi)
  have key : ∀ (g : ℕ → ℝ), (∀ i ∈ Finset.range mlo.size,
      |g i| ≤ cellMag vlo vhi mlo mhi i / 2 ^ 50 + 1 / 2 ^ 1072) →
      |∑ i ∈ Finset.range mlo.size, width xs i * g i| ≤
        ruleMag xs vlo vhi mlo mhi / 2 ^ 50 + W / 2 ^ 1072 := fun g hg => by
    calc _ ≤ ∑ i ∈ Finset.range mlo.size, |width xs i * g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range mlo.size,
          width xs i * (cellMag vlo vhi mlo mhi i / 2 ^ 50 + 1 / 2 ^ 1072) :=
        Finset.sum_le_sum fun i hi => by
          rw [abs_mul, abs_of_nonneg (hw i hi)]
          exact mul_le_mul_of_nonneg_left (hg i hi) (hw i hi)
      _ = _ := by
        rw [ruleMag, hW, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : Library.Numerics.Integration.panelLow xs fl - ruleLow xs vlo mlo =
        ∑ i ∈ Finset.range mlo.size, width xs i * (value fl[i]!.toBits -
          (value vlo[i]!.toBits + 4 * value mlo[i]!.toBits + value vlo[i + 1]!.toBits) / 6) := by
      unfold Library.Numerics.Integration.panelLow ruleLow
      rw [z1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact key _ fun i hi => (nr i hi).1
  · have e : Library.Numerics.Integration.panelHigh xs fl fh - ruleHigh xs vhi mhi =
        ∑ i ∈ Finset.range mlo.size, width xs i * (value fh[i]!.toBits -
          (value vhi[i]!.toBits + 4 * value mhi[i]!.toBits + value vhi[i + 1]!.toBits) / 6) := by
      unfold Library.Numerics.Integration.panelHigh ruleHigh
      rw [z1, hmh, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact key _ fun i hi => (nr i hi).2.1
  · unfold Library.Numerics.Integration.panelMag
    rw [z1]
    calc _ ≤ ∑ i ∈ Finset.range mlo.size,
          width xs i * (cellMag vlo vhi mlo mhi i / 5 + 1 / 2 ^ 1072) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (nr i hi).2.2 (hw i hi)
      _ = _ := by
        rw [ruleMag, hW, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
  · unfold Library.Numerics.Integration.valueMag
    rw [z1]
    calc _ ≤ ∑ i ∈ Finset.range mlo.size, (cellMag vlo vhi mlo mhi i / 5 + 1 / 2 ^ 1072) :=
        Finset.sum_le_sum fun i hi => (nr i hi).2.2
      _ = _ := by
        rw [valMag, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
  · unfold Library.Numerics.Integration.panelLow Library.Numerics.Integration.panelMag
    rw [z1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i hi)
  · unfold Library.Numerics.Integration.panelHigh Library.Numerics.Integration.panelMag
    rw [z1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i hi)

/-- The facts of valid input within the limits: the points lie in `[-2^100, 2^100]`, the cells'
facts of the remainder hold, `0 ≤ b - a ≤ 2^101`, and `ruleMag ≤ (b - a) 6 2^700`. -/
theorem limits_facts {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b) (hL : SimpsonLimits xs vlo vhi mlo mhi d4 a b) :
    (∀ i ≤ mlo.size, |node xs i| ≤ 2 ^ 100) ∧ ErrFacts xs d4 mlo.size ∧
      0 ≤ value b.toBits - value a.toBits ∧ value b.toBits - value a.toBits ≤ 2 ^ 101 ∧
      ruleMag xs vlo vhi mlo mhi ≤ (value b.toBits - value a.toBits) * (6 * 2 ^ 700) ∧
      valMag vlo vhi mlo mhi ≤ mlo.size * (6 * 2 ^ 700) := by
  obtain ⟨hA, hB, -, hv, hm⟩ := hL
  have hx : xs.size = mlo.size + 1 := hV.1.1
  have mono : ∀ i < mlo.size, node xs i ≤ node xs (i + 1) := fun i hi =>
    hV.1.2.2.1.2.2.2.2.2.2 i (by omega)
  have h0 : node xs 0 = value a.toBits := hV.1.2.2.1.2.2.2.2.1
  have hn : node xs mlo.size = value b.toBits := by
    rw [← hV.1.2.2.1.2.2.2.2.2.1, hx]; rfl
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  have hK : ∀ i < mlo.size, cellMag vlo vhi mlo mhi i ≤ 6 * 2 ^ 700 := fun i hi => by
    have := hv i (by omega)
    have := hv (i + 1) (by omega)
    have := hm i hi
    unfold cellMag
    linarith
  have hK0 : ∀ i, 0 ≤ cellMag vlo vhi mlo mhi i := fun i => by
    unfold cellMag endMag; positivity
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, by linarith, ?_, ?_⟩
  · have l := Library.Numerics.Integration.seq_mono mono (Nat.zero_le i) hi
    have u := Library.Numerics.Integration.seq_mono mono hi le_rfl
    rw [h0] at l
    rw [hn] at u
    rw [abs_le]
    constructor <;> linarith
  · exact ⟨hV.1.2.2.1.2.2.2.1 i (by omega), hV.1.2.2.1.2.2.2.1 (i + 1) (by omega),
      (hV.2.2.2.2.2 i hi).1, mono i hi, (hV.2.2.2.2.2 i hi).2⟩
  · have := Library.Numerics.Integration.seq_mono mono (Nat.zero_le mlo.size) le_rfl
    rw [h0, hn] at this
    linarith
  · rw [ruleMag, ← sum_width hV, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hK i (Finset.mem_range.mp hi)) (width_nonneg hV (Finset.mem_range.mp hi))
  · calc valMag vlo vhi mlo mhi ≤ ∑ i ∈ Finset.range mlo.size, (6 * 2 ^ 700 : ℝ) :=
        Finset.sum_le_sum fun i hi => hK i (Finset.mem_range.mp hi)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Distance.**  Under `SimpsonLimits`, the ends of an accepted result lie within
`D = (N + 3) ((S + E) 2^-47 + 2^-960) + E 2^-20 + N 2^-568 + Z 2^-1070` of
`ruleLow - ruleError` and `ruleHigh + ruleError`, for `N` cells, `S = ruleMag`, `Z = valMag`, and
`E = ruleError`. -/
theorem integrateSimpson_near {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : vlo.size < 2 ^ 64) (h3 : vhi.size < 2 ^ 64)
    (h4 : mlo.size < 2 ^ 29) (h5 : mhi.size < 2 ^ 64) (h6 : d4.size < 2 ^ 64)
    (h : (integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 0)
    (hL : SimpsonLimits xs vlo vhi mlo mhi d4 a b) :
    let res := integrateSimpson xs vlo vhi mlo mhi d4 a b
    let N : ℝ := mlo.size
    let S := ruleMag xs vlo vhi mlo mhi
    let Z := valMag vlo vhi mlo mhi
    let E := ruleError xs d4
    let D := (N + 3) * ((S + E) / 2 ^ 47 + 1 / 2 ^ 960) + E / 2 ^ 20 + N / 2 ^ 568 + Z / 2 ^ 1070
    |value res.lo.toBits - (ruleLow xs vlo mlo - E)| ≤ D ∧
      |value res.hi.toBits - (ruleHigh xs vhi mhi + E)| ≤ D := by
  intro res N S Z E D
  have h4' : mlo.size < 2 ^ 64 := h4.trans (by norm_num)
  obtain ⟨hV, hvo, hr, hP, e⟩ := integrateSimpson_accepted h1 h2 h3 h4' h5 h6 h
  obtain ⟨fr, lr⟩ := errorSum_ruleError h4' hV hr
  obtain ⟨hnb, ef, W0, W1, -, -⟩ := limits_facts hV hL
  have hn : mlo.size.toUInt64.toNat = mlo.size := toNat_toUInt64 h4'
  obtain ⟨-, rc⟩ := errorSum_close (xs := xs) (d4 := d4) (n := mlo.size.toUInt64)
    (by rw [hn]; omega) (by rw [hn]; exact ef) (by rw [hn]; exact hnb)
    (by rw [hn]; exact hL.2.2.1)
  rw [hn] at rc
  have eE : errorPart xs d4 mlo.size = E := by
    show errorPart xs d4 mlo.size = ruleError xs d4
    rw [ruleError, hV.2.2.2.1]; rfl
  rw [eE] at rc
  obtain ⟨z1, z2, -⟩ := values_of vlo vhi mlo mhi h4'
  obtain ⟨pl, ph, pmb, vmb, aql, aqh⟩ := panels_facts h4' hV hvo
  obtain ⟨dl, dh⟩ := Library.Numerics.Integration.integratePanels_near h1 (by rw [z1]; exact h4)
    (by rw [z2]; exact h4') hP
  rw [z1] at dl dh
  set P := panels xs vlo vhi mlo mhi a b
  set R := (errorSum xs d4 mlo.size.toUInt64).value
  have hw : (widen P R).status = 0 := e ▸ h
  rw [widen_eq] at hw
  obtain ⟨wl, wh⟩ := add_near hw
  obtain ⟨-, vn⟩ := neg_value fr
  simp only [vn] at wl wh
  have E0 : 0 ≤ E := ruleError_nonneg hV
  have R0 : 0 ≤ value R.toBits := E0.trans lr
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i hi => mul_nonneg
    (width_nonneg hV (Finset.mem_range.mp hi)) (by unfold cellMag endMag; positivity)
  have Z0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => by unfold cellMag endMag; positivity
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have N1 : N ≤ 2 ^ 29 := by
    show ((mlo.size : ℕ) : ℝ) ≤ 2 ^ 29
    exact_mod_cast h4.le
  have er : value res.lo.toBits = value (add P ⟨0, -R, R⟩).lo.toBits ∧
      value res.hi.toBits = value (add P ⟨0, -R, R⟩).hi.toBits := by
    simp only [res]; rw [e, widen_eq]; exact ⟨rfl, rfl⟩
  rw [er.1, er.2]
  constructor
  · have := end_dist (x := value (add P ⟨0, -R, R⟩).lo.toBits) (R := value R.toBits)
      (R' := -value R.toBits) (E := E) (E' := -E) N0 N1 S0 Z0 E0 W0 W1 wl dl pl aql
      (by rw [abs_neg, abs_of_nonneg R0]) (by
        rw [show -value R.toBits - -E = E - value R.toBits by ring, abs_of_nonpos (by linarith)]
        linarith) rc pmb vmb
    rwa [← sub_eq_add_neg] at this
  · exact end_dist (x := value (add P ⟨0, -R, R⟩).hi.toBits) (R := value R.toBits)
      (R' := value R.toBits) (E := E) (E' := E) N0 N1 S0 Z0 E0 W0 W1 wh dh ph aqh
      (by rw [abs_of_nonneg R0]) (by rw [abs_of_nonneg (by linarith)]) rc pmb vmb

/-- **Acceptance.**  Valid input within `SimpsonLimits` is accepted. -/
theorem integrateSimpson_accepts {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h4 : mlo.size < 2 ^ 29) (h5 : mhi.size < 2 ^ 64)
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b) (hL : SimpsonLimits xs vlo vhi mlo mhi d4 a b) :
    (integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 0 := by
  have h4' : mlo.size < 2 ^ 64 := h4.trans (by norm_num)
  obtain ⟨hnb, ef, W0, W1, Sb, Zb⟩ := limits_facts hV hL
  have hx : xs.size = mlo.size + 1 := hV.1.1
  have hvo : ∀ k < mlo.size,
      (cellValue vlo[k]! vhi[k]! mlo[k]! mhi[k]! vlo[k + 1]! vhi[k + 1]!).status = 0 :=
    fun k hk => by
      obtain ⟨fv1, fv2, -⟩ := hV.2.2.2.2.1 k (by omega)
      obtain ⟨fw1, fw2, -⟩ := hV.2.2.2.2.1 (k + 1) (by omega)
      obtain ⟨fm1, fm2, lm⟩ := hV.1.2.2.2 k hk
      exact cellValue_accepts fv1 fv2 fm1 fm2 lm fw1 fw2 (hL.2.2.2.1 k (by omega))
        (hL.2.2.2.2 k hk) (hL.2.2.2.1 (k + 1) (by omega))
  have hn : mlo.size.toUInt64.toNat = mlo.size := toNat_toUInt64 h4'
  obtain ⟨hr, rc⟩ := errorSum_close (xs := xs) (d4 := d4) (n := mlo.size.toUInt64)
    (by rw [hn]; omega) (by rw [hn]; exact ef) (by rw [hn]; exact hnb)
    (by rw [hn]; exact hL.2.2.1)
  rw [hn] at rc
  have eE : errorPart xs d4 mlo.size = ruleError xs d4 := by rw [ruleError, hV.2.2.2.1]; rfl
  rw [eE] at rc
  obtain ⟨fr, lr⟩ := errorSum_ruleError h4' hV hr
  obtain ⟨z1, z2, -⟩ := values_of vlo vhi mlo mhi h4'
  obtain ⟨-, -, pmb, vmb, aql, aqh⟩ := panels_facts h4' hV hvo
  have hM := values_mesh h4' hV hvo
  have N0 : (0 : ℝ) ≤ mlo.size := Nat.cast_nonneg _
  have N1 : (mlo.size : ℝ) ≤ 2 ^ 29 := by exact_mod_cast h4.le
  have Sb' : ruleMag xs vlo vhi mlo mhi ≤ 2 ^ 804 := by
    have := mul_le_mul W1 (le_refl (6 * (2 : ℝ) ^ 700)) (by norm_num) (by norm_num)
    linarith
  have Zb' : valMag vlo vhi mlo mhi ≤ 2 ^ 733 := by
    have := mul_le_mul N1 (le_refl (6 * (2 : ℝ) ^ 700)) (by norm_num) (by norm_num)
    linarith
  have hP : (panels xs vlo vhi mlo mhi a b).status = 0 :=
    Library.Numerics.Integration.integratePanels_accepts h1 (by rw [z1]; exact h4)
      (by rw [z2]; exact h4') hM (by linarith) (by linarith)
  obtain ⟨f1, f2, -, -, -⟩ := Library.Numerics.Integration.integratePanels_ends h1
    (by rw [z1]; exact h4') (by rw [z2]; exact h4') hP
  obtain ⟨dl, dh⟩ := Library.Numerics.Integration.integratePanels_near h1 (by rw [z1]; exact h4)
    (by rw [z2]; exact h4') hP
  rw [z1] at dl dh
  set P := panels xs vlo vhi mlo mhi a b
  set R := (errorSum xs d4 mlo.size.toUInt64).value
  -- the bound of the remainder
  have Eb : ruleError xs d4 ≤ 2 ^ 29 * 2 ^ 605 := by
    rw [ruleError, hV.2.2.2.1]
    calc _ ≤ ∑ i ∈ Finset.range mlo.size, (2 : ℝ) ^ 605 := Finset.sum_le_sum fun i hi => by
          have hi' := Finset.mem_range.mp hi
          obtain ⟨-, -, -, l1, l2⟩ := ef i hi'
          exact (cellE_le (hnb i hi'.le) (hnb (i + 1) hi') l1 l2 (hL.2.2.1 i hi')).2
      _ = mlo.size * 2 ^ 605 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right N1 (by norm_num)
  have Rb : value R.toBits ≤ 2 ^ 640 := by
    have E0 := ruleError_nonneg hV
    have : ruleError xs d4 * (1 + 1 / 2 ^ 20) ≤ 2 ^ 29 * 2 ^ 605 * 2 := by nlinarith
    have : (mlo.size : ℝ) / 2 ^ 569 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    linarith
  have R0 : 0 ≤ value R.toBits := (ruleError_nonneg hV).trans lr
  -- the bounds of the panels' ends
  have pD : ((mlo.size : ℝ) + 2) *
      (Library.Numerics.Integration.panelMag xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64) / 2 ^ 48 + 1 / 2 ^ 1071) +
      Library.Numerics.Integration.valueMag (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64) / 2 ^ 1073 ≤ 2 ^ 840 := by
    have pm1 : Library.Numerics.Integration.panelMag xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64) ≤ 2 ^ 805 := by
      have : (value b.toBits - value a.toBits) / 2 ^ 1072 ≤ 1 := by
        rw [div_le_one (by norm_num)]; linarith
      linarith
    have vm1 : Library.Numerics.Integration.valueMag (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64) ≤ 2 ^ 734 := by
      have : (mlo.size : ℝ) / 2 ^ 1072 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
      linarith
    have pm0 : 0 ≤ Library.Numerics.Integration.panelMag xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64) := (abs_nonneg _).trans aql
    have := mul_le_mul (by linarith : (mlo.size : ℝ) + 2 ≤ 2 ^ 30)
      (by linarith : Library.Numerics.Integration.panelMag xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64) / 2 ^ 48 + 1 / 2 ^ 1071 ≤ 2 ^ 805)
      (by positivity) (by norm_num)
    linarith
  have bl : |value P.lo.toBits| ≤ 2 ^ 841 := by
    have := abs_sub_abs_le_abs_sub (value P.lo.toBits)
      (Library.Numerics.Integration.panelLow xs (vLo vlo vhi mlo mhi mlo.size.toUInt64))
    have : Library.Numerics.Integration.panelMag xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64) ≤ 2 ^ 805 := by
      have : (value b.toBits - value a.toBits) / 2 ^ 1072 ≤ 1 := by
        rw [div_le_one (by norm_num)]; linarith
      linarith
    linarith
  have bh : |value P.hi.toBits| ≤ 2 ^ 841 := by
    have := abs_sub_abs_le_abs_sub (value P.hi.toBits)
      (Library.Numerics.Integration.panelHigh xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64))
    have : Library.Numerics.Integration.panelMag xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64) ≤ 2 ^ 805 := by
      have : (value b.toBits - value a.toBits) / 2 ^ 1072 ≤ 1 := by
        rw [div_le_one (by norm_num)]; linarith
      linarith
    linarith
  -- the widening
  obtain ⟨fn, vn⟩ := neg_value fr
  obtain ⟨a1, -, -⟩ := Library.Numerics.LinearAlgebra.Interval.outAdd_close false f1 fn (by
    rw [vn]; refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_of_nonneg R0]; linarith)
  obtain ⟨a2, -, -⟩ := Library.Numerics.LinearAlgebra.Interval.outAdd_close true f2 fr (by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg R0]; linarith)
  have hw : (widen P R).status = 0 := by
    rw [widen_eq]
    unfold add
    rw [Library.Numerics.Interval.join_status]
    exact ⟨by simp [hP], a1, a2⟩
  have hv := (validSimpson_iff h1 (by rw [hV.2.1]; exact h1) (by rw [hV.2.2.1]; exact h1) h4' h5
    (by rw [hV.2.2.2.1]; exact h4')).mpr hV
  have hok : (valuesOk vlo vhi mlo mhi mlo.size.toUInt64 &&
      (errorSum xs d4 mlo.size.toUInt64).status == 0) = true := by
    have : valuesOk vlo vhi mlo mhi mlo.size.toUInt64 = true :=
      valuesOk_iff.mpr (by rw [hn]; exact hvo)
    rw [this, hr]; rfl
  rw [integrateSimpson_eq, ite_eq_left hv, ite_eq_left hok]
  exact hw

end Library.Numerics.Integration.Simpson
