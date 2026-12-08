module

public import Library.Numerics.Interval.Crown.ExactStep
public import Library.Numerics.Interval.Crown.ExactAlg

@[expose] public section

/-!
The distance of `crownBound`'s functional from the exact backward substitution, step by step.
`abs_facts` bounds the exact pass by the magnitude pass.  `affine_inv` and `tanh_inv` propagate
the bounds `κ μᵢ + τ` and `κ ν + τ'` through one affine step and one tanh step of the program, from
the distances of `ExactStep.lean` and the arithmetic of `ExactAlg.lean`.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset

set_option exponentiation.threshold 4096

/-! ### Sums -/

theorem sum_abs_mul_le {n : ℕ} {x μ c : ℕ → ℝ} {τ : ℝ} (h : ∀ i < n, |x i| ≤ 2 * μ i + τ) :
    ∑ i ∈ range n, |c i| * |x i| ≤ 2 * ∑ i ∈ range n, μ i * |c i| + τ * ∑ i ∈ range n, |c i| := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have := mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (abs_nonneg (c i))
  linarith

theorem sum_mul_abs_le {n : ℕ} {x μ c : ℕ → ℝ} {τ : ℝ} (h : ∀ i < n, |x i| ≤ 2 * μ i + τ) :
    ∑ i ∈ range n, |x i| * |c i| ≤ 2 * ∑ i ∈ range n, μ i * |c i| + τ * ∑ i ∈ range n, |c i| := by
  have := sum_abs_mul_le (c := c) h
  simpa only [mul_comm (|x _|)] using this

theorem sum_diff_le {n : ℕ} {x y μ c : ℕ → ℝ} {κ τ : ℝ} (h : ∀ i < n, |x i - y i| ≤ κ * μ i + τ) :
    |∑ i ∈ range n, x i * c i - ∑ i ∈ range n, y i * c i| ≤
      κ * ∑ i ∈ range n, μ i * |c i| + τ * ∑ i ∈ range n, |c i| := by
  refine (sum_sub_abs n _ _).trans ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sub_mul, abs_mul]
  have := mul_le_mul_of_nonneg_right (h i (mem_range.mp hi)) (abs_nonneg (c i))
  linarith

theorem sum_abs_le_const {n : ℕ} {c : ℕ → ℝ} {B : ℝ} (h : ∀ i < n, |c i| ≤ B) :
    ∑ i ∈ range n, |c i| ≤ n * B := by
  calc ∑ i ∈ range n, |c i| ≤ ∑ _i ∈ range n, B := sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ = n * B := by rw [sum_const, card_range, nsmul_eq_mul]

theorem dim_le_neurons {ns : Array UInt64} {k : ℕ} (hk : k < ns.size) :
    dim ns k ≤ neurons ns := by
  unfold neurons
  exact single_le_sum (f := fun j => dim ns j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)

/-! ### The exact pass and the magnitude pass -/

/-- The magnitude pass bounds the exact pass, and its entries are not negative. -/
theorem abs_facts (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (Ln : Lines)
    (hM : ∀ k i, 0 ≤ Ln.M k i) (d : ℝ) (p : ℕ → ℝ) (r : ℕ) :
    |(exactState W b ns Ln d p r).1| ≤ (absState W b ns lo hi Ln d p r).1 ∧
      ∀ i, |(exactState W b ns Ln d p r).2 i| ≤ (absState W b ns lo hi Ln d p r).2 i := by
  have tanhStep : ∀ (k : ℕ) (s a : ℝ × (ℕ → ℝ)), |s.1| ≤ a.1 → (∀ i, |s.2 i| ≤ a.2 i) →
      |(exactTanh ns Ln k s).1| ≤ (absTanh ns Ln k a).1 ∧
        ∀ i, |(exactTanh ns Ln k s).2 i| ≤ (absTanh ns Ln k a).2 i := fun k s a h1 h2 => by
    refine ⟨?_, fun i => ?_⟩
    · unfold exactTanh absTanh
      dsimp only
      refine (abs_add_le _ _).trans (add_le_add h1 ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun i _ => ?_)))
      rw [abs_mul]
      have e1 := mul_le_mul (h2 i) (sel_abs (s.2 i) (Ln.bL k i) (Ln.bU k i)) (abs_nonneg _)
        ((abs_nonneg _).trans (h2 i))
      have e2 : 0 ≤ a.2 i * max |Ln.aL k i| |Ln.aU k i| * Ln.M k i :=
        mul_nonneg (mul_nonneg ((abs_nonneg _).trans (h2 i)) (by positivity)) (hM k i)
      linarith
    · unfold exactTanh absTanh
      dsimp only
      rw [abs_mul]
      exact mul_le_mul (h2 i) (sel_abs _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (h2 i))
  have affineStep : ∀ (k : ℕ) (s a : ℝ × (ℕ → ℝ)), |s.1| ≤ a.1 → (∀ i, |s.2 i| ≤ a.2 i) →
      |(exactAffine W b ns k s).1| ≤ (absAffine W b ns lo hi k a).1 ∧
        ∀ j, |(exactAffine W b ns k s).2 j| ≤ (absAffine W b ns lo hi k a).2 j :=
    fun k s a h1 h2 => by
      have hc : ∀ j, |∑ i ∈ range (dim ns (k + 1)), s.2 i * wt W ns k i j| ≤
          ∑ i ∈ range (dim ns (k + 1)), a.2 i * |wt W ns k i j| := fun j =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h2 i) (abs_nonneg _))
      refine ⟨?_, hc⟩
      unfold exactAffine absAffine
      dsimp only
      have hb : |∑ i ∈ range (dim ns (k + 1)), s.2 i * bs b ns k i| ≤
          ∑ i ∈ range (dim ns (k + 1)), a.2 i * |bs b ns k i| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h2 i) (abs_nonneg _))
      have hI : 0 ≤ ∑ j ∈ range (dim ns k),
          (∑ i ∈ range (dim ns (k + 1)), a.2 i * |wt W ns k i j|) * inMag lo hi k j :=
        sum_nonneg fun j _ => mul_nonneg (sum_nonneg fun i _ =>
          mul_nonneg ((abs_nonneg _).trans (h2 i)) (abs_nonneg _))
          (by unfold inMag; split <;> positivity)
      have := abs_add_le (s.1) (∑ i ∈ range (dim ns (k + 1)), s.2 i * bs b ns k i)
      linarith
  induction r with
  | zero => exact ⟨le_rfl, fun i => le_rfl⟩
  | succ r ih =>
    have e1 : exactState W b ns Ln d p (r + 1) = exactAffine W b ns (depth ns - 1 - r)
        (if r = 0 then exactState W b ns Ln d p r
          else exactTanh ns Ln (depth ns - 1 - r) (exactState W b ns Ln d p r)) := rfl
    have e2 : absState W b ns lo hi Ln d p (r + 1) = absAffine W b ns lo hi (depth ns - 1 - r)
        (if r = 0 then absState W b ns lo hi Ln d p r
          else absTanh ns Ln (depth ns - 1 - r) (absState W b ns lo hi Ln d p r)) := rfl
    rw [e1, e2]
    by_cases r0 : r = 0
    · rw [ite_eq_left r0, ite_eq_left r0]
      exact affineStep _ _ _ ih.1 ih.2
    · rw [ite_eq_right r0, ite_eq_right r0]
      obtain ⟨t1, t2⟩ := tanhStep (depth ns - 1 - r) _ _ ih.1 ih.2
      exact affineStep _ _ _ t1 t2

/-! ### One affine step -/

/-- **The affine step.**  Bounds `κ μᵢ + τ` and `κ ν + τ'` of the held functional against an exact
functional `s` with magnitudes `a` become bounds against `exactAffine` with the magnitudes
`absAffine`, with `κ` increased by `(12 N + 4) 2^-49`. -/
theorem affine_inv {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16) {k : ℕ} (hk : k < depth ns)
    {S : Back} (hp : S.p.size = dim ns (k + 1))
    (h : (backAffine W b ns lo hi (UInt64.ofNat k) S).status = 0)
    {s a : ℝ × (ℕ → ℝ)} {κ τp τd : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) (hτp : 0 ≤ τp)
    (hd : |value S.d.toBits - s.1| ≤ κ * a.1 + τd)
    (hpv : ∀ i < dim ns (k + 1), |val S.p i - s.2 i| ≤ κ * a.2 i + τp)
    (hD : |s.1| ≤ a.1) (hP : ∀ i, |s.2 i| ≤ a.2 i) :
    |value (backAffine W b ns lo hi (UInt64.ofNat k) S).d.toBits - (exactAffine W b ns k s).1| ≤
        (κ + (12 * neurons ns + 4) / 2 ^ 49) * (absAffine W b ns lo hi k a).1 +
          (τd * (1 + 1 / 2 ^ 49) + 2 ^ 514 * τp + 1 / 2 ^ 1040) ∧
      ∀ j < dim ns k, |val (backAffine W b ns lo hi (UInt64.ofNat k) S).p j -
          (exactAffine W b ns k s).2 j| ≤
        (κ + (12 * neurons ns + 4) / 2 ^ 49) * (absAffine W b ns lo hi k a).2 j +
          (2 ^ 13 * τp + 1 / 2 ^ 1063) := by
  obtain ⟨hp', hd'⟩ := backAffine_close hN hbox hk hp h
  have hk1 : k + 1 < ns.size := by unfold depth at hk; omega
  have nN : ((dim ns (k + 1) : ℕ) : ℝ) ≤ (neurons ns : ℝ) := by
    exact_mod_cast dim_le_neurons hk1
  have n256 : ((dim ns (k + 1) : ℕ) : ℝ) ≤ 256 := by exact_mod_cast hN.small (k + 1)
  have m256 : ((dim ns k : ℕ) : ℝ) ≤ 256 := by exact_mod_cast hN.small k
  have hn0 : (0 : ℝ) ≤ (dim ns (k + 1) : ℕ) := by positivity
  have hμ : ∀ i, 0 ≤ a.2 i := fun i => (abs_nonneg _).trans (hP i)
  have pvb : ∀ i < dim ns (k + 1), |val S.p i| ≤ 2 * a.2 i + τp := fun i hi => by
    have h1 := abs_sub_abs_le_abs_sub (val S.p i) (s.2 i)
    have h2 := hpv i hi
    have h3 := hP i
    have h4 : κ * a.2 i ≤ a.2 i := by nlinarith [hμ i]
    linarith
  have IM : ∀ j < dim ns k, 0 ≤ inMag lo hi k j ∧ inMag lo hi k j ≤ 16 := fun j hj => by
    unfold inMag
    split
    · rename_i k0
      subst k0
      exact ⟨by positivity, max_le (hbox.2.2 j hj).2.2.2.1 (hbox.2.2 j hj).2.2.2.2⟩
    · norm_num
  have wsum : ∀ j < dim ns k, ∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| ≤ 2 ^ 12 :=
    fun j hj => by
      have := sum_abs_le_const (n := dim ns (k + 1)) (c := fun i => wt W ns k i j) (B := 16)
        fun i hi => (hN.wt hk hi hj).2.2
      nlinarith
  refine ⟨?_, fun j hj => ?_⟩
  · -- the constant
    have hSb : 0 ≤ ∑ i ∈ range (dim ns (k + 1)), a.2 i * |bs b ns k i| :=
      sum_nonneg fun i _ => mul_nonneg (hμ i) (abs_nonneg _)
    have hSI : 0 ≤ ∑ j ∈ range (dim ns k),
        (∑ i ∈ range (dim ns (k + 1)), a.2 i * |wt W ns k i j|) * inMag lo hi k j :=
      sum_nonneg fun j hj => mul_nonneg (sum_nonneg fun i _ => mul_nonneg (hμ i) (abs_nonneg _))
        (IM j (mem_range.mp hj)).1
    have hbs := sum_abs_le_const (n := dim ns (k + 1)) (c := fun i => bs b ns k i) (B := 16)
      fun i hi => (hN.bs hk hi).2.2
    have hbs' : ∑ i ∈ range (dim ns (k + 1)), |bs b ns k i| ≤ 2 ^ 12 := by nlinarith
    have hWI : ∑ j ∈ range (dim ns k),
        (∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j|) * inMag lo hi k j ≤ 2 ^ 24 := by
      calc _ ≤ ∑ _j ∈ range (dim ns k), (2 ^ 12 * 16 : ℝ) := sum_le_sum fun j hj =>
            mul_le_mul (wsum j (mem_range.mp hj)) (IM j (mem_range.mp hj)).2
              (IM j (mem_range.mp hj)).1 (by norm_num)
        _ ≤ 2 ^ 24 := by rw [sum_const, card_range, nsmul_eq_mul]; nlinarith
    have hIs : ∑ j ∈ range (dim ns k), inMag lo hi k j ≤ 2 ^ 12 := by
      calc _ ≤ ∑ _j ∈ range (dim ns k), (16 : ℝ) :=
            sum_le_sum fun j hj => (IM j (mem_range.mp hj)).2
        _ ≤ 2 ^ 12 := by rw [sum_const, card_range, nsmul_eq_mul]; nlinarith
    have h1 := sum_mul_abs_le (c := fun i => bs b ns k i) pvb
    have h2 : |∑ i ∈ range (dim ns (k + 1)), val S.p i * bs b ns k i| ≤
        ∑ i ∈ range (dim ns (k + 1)), |val S.p i| * |bs b ns k i| :=
      (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => abs_mul _ _))
    have h23 := sum_diff_le (c := fun i => bs b ns k i) hpv
    have h4 : ∑ j ∈ range (dim ns k), ((dim ns (k + 1) : ℕ) *
        ((∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| * |val S.p i|) / 2 ^ 49 +
          1 / 2 ^ 1071) + 1 / 2 ^ 1071) * inMag lo hi k j ≤
        ((neurons ns : ℝ) * (2 * ∑ j ∈ range (dim ns k),
          (∑ i ∈ range (dim ns (k + 1)), a.2 i * |wt W ns k i j|) * inMag lo hi k j) +
          256 * (τp * ∑ j ∈ range (dim ns k),
            (∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j|) * inMag lo hi k j)) / 2 ^ 49 +
          257 * (∑ j ∈ range (dim ns k), inMag lo hi k j) / 2 ^ 1071 := by
      rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, sum_div, sum_div,
        ← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      have hG := sum_abs_mul_le (c := fun i => wt W ns k i j) pvb
      obtain ⟨I0, I1⟩ := IM j hj'
      have hμ' : 0 ≤ ∑ i ∈ range (dim ns (k + 1)), a.2 i * |wt W ns k i j| :=
        sum_nonneg fun i _ => mul_nonneg (hμ i) (abs_nonneg _)
      have hw0 : 0 ≤ ∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| :=
        sum_nonneg fun i _ => abs_nonneg _
      have hG0 : 0 ≤ ∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| * |val S.p i| :=
        sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have e1 : ((dim ns (k + 1) : ℕ) : ℝ) * (∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| *
          |val S.p i|) ≤ (neurons ns : ℝ) * (2 * ∑ i ∈ range (dim ns (k + 1)),
            a.2 i * |wt W ns k i j|) + 256 * (τp * ∑ i ∈ range (dim ns (k + 1)),
              |wt W ns k i j|) := by
        have x1 := mul_le_mul_of_nonneg_left hG hn0
        have x2 := mul_le_mul_of_nonneg_right nN
          (show 0 ≤ 2 * ∑ i ∈ range (dim ns (k + 1)), a.2 i * |wt W ns k i j| by linarith)
        have x3 := mul_le_mul_of_nonneg_right n256 (mul_nonneg hτp hw0)
        nlinarith
      have e2 := mul_le_mul_of_nonneg_right e1 I0
      have e3 : ((dim ns (k + 1) : ℕ) : ℝ) * inMag lo hi k j ≤ 256 * inMag lo hi k j :=
        mul_le_mul_of_nonneg_right n256 I0
      nlinarith
    have hκN : (0 : ℝ) ≤ neurons ns := by positivity
    have hd'' := hd'
    have key := affine_const_alg hn0 nN n256 hκ0 hκ hτp hSb hSI
      (sum_nonneg fun i _ => abs_nonneg _) hbs' hWI hIs hd hD h1 h2 h23 h4 hd''
    unfold exactAffine absAffine
    exact key
  · -- the coefficients
    have hj' := hj
    have hG := sum_abs_mul_le (c := fun i => wt W ns k i j) pvb
    have hX := sum_diff_le (c := fun i => wt W ns k i j) hpv
    have r := affine_coef_alg hn0 nN n256 hτp
      (sum_nonneg fun i _ => mul_nonneg (hμ i) (abs_nonneg _))
      (sum_nonneg fun i _ => abs_nonneg _) (wsum j hj') hG hX (hp' j hj')
    have hμ' : 0 ≤ ∑ i ∈ range (dim ns (k + 1)), a.2 i * |wt W ns k i j| :=
      sum_nonneg fun i _ => mul_nonneg (hμ i) (abs_nonneg _)
    unfold exactAffine absAffine
    refine r.trans ?_
    have : (κ + 2 * (neurons ns : ℝ) / 2 ^ 49) ≤ κ + (12 * neurons ns + 4) / 2 ^ 49 := by
      have : (0 : ℝ) ≤ neurons ns := by positivity
      have : 2 * (neurons ns : ℝ) ≤ 12 * neurons ns + 4 := by linarith
      linarith [div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 2 ^ 49 by norm_num)]
    nlinarith

/-! ### One tanh step -/

/-- **The tanh step.**  Bounds against an exact functional `s` with magnitudes `a` become bounds
against `exactTanh` with the program's lines and the magnitudes `absTanh`, with `κ` increased by
`(2 N + 8) 2^-49`. -/
theorem tanh_inv {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float} {K : UInt64}
    (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16) {k : ℕ} (hk : k + 1 < depth ns)
    (hPs : P.size = 0 ∨ (P.size = 4 * bOff ns (depth ns - 1) ∧ ∀ i < P.size, |val P i| ≤ 16))
    {S : Back} (hp : S.p.size = dim ns (k + 1))
    (hpf : ∀ i < dim ns (k + 1), Finite S.p[i]!.toBits ∧ |val S.p i| ≤ 2 ^ 400)
    (hst : relaxStatus (relaxAt W b ns lo hi P K (UInt64.ofNat k))
      ns[(UInt64.ofNat k + 1).toNat]! = 0)
    (h : (backTanh (relaxAt W b ns lo hi P K (UInt64.ofNat k))
      (preBox W b ns lo hi (UInt64.ofNat k)) ns[(UInt64.ofNat k + 1).toNat]! S).status = 0)
    {s a : ℝ × (ℕ → ℝ)} {κ τp τd : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) (hτp : 0 ≤ τp)
    (hd : |value S.d.toBits - s.1| ≤ κ * a.1 + τd)
    (hpv : ∀ i < dim ns (k + 1), |val S.p i - s.2 i| ≤ κ * a.2 i + τp)
    (hD : |s.1| ≤ a.1) (hP : ∀ i, |s.2 i| ≤ a.2 i) :
    |value (backTanh (relaxAt W b ns lo hi P K (UInt64.ofNat k))
        (preBox W b ns lo hi (UInt64.ofNat k)) ns[(UInt64.ofNat k + 1).toNat]! S).d.toBits -
        (exactTanh ns (progLines W b ns lo hi P K) k s).1| ≤
        (κ + (2 * neurons ns + 8) / 2 ^ 49) * (absTanh ns (progLines W b ns lo hi P K) k a).1 +
          (τd * (1 + 1 / 2 ^ 49) + 2 ^ 514 * τp + 1 / 2 ^ 1040) ∧
      ∀ i < dim ns (k + 1), |val (backTanh (relaxAt W b ns lo hi P K (UInt64.ofNat k))
          (preBox W b ns lo hi (UInt64.ofNat k)) ns[(UInt64.ofNat k + 1).toNat]! S).p i -
          (exactTanh ns (progLines W b ns lo hi P K) k s).2 i| ≤
        (κ + (2 * neurons ns + 8) / 2 ^ 49) * (absTanh ns (progLines W b ns lo hi P K) k a).2 i +
          (33 * τp + 1 / 2 ^ 1073) := by
  have hD' := hN.dims
  have hk1 : k < 1024 := by have := hD'.1; unfold depth at hk; omega
  have hm : (ns[(UInt64.ofNat k + 1).toNat]!).toNat = dim ns (k + 1) := by
    rw [ek1_toNat hk1]; rfl
  obtain ⟨-, -, coefs⟩ := relax_accepts (W := W) (b := b) (lo := lo) (hi := hi) (K := K) hN hbox
    hk hPs rfl
  have cf := coefs hst
  obtain ⟨-, bY⟩ := preBox_accepts (W := W) (b := b) hN hbox (k := k) (by omega)
  set R := relaxAt W b ns lo hi P K (UInt64.ofNat k) with hR
  set Y := preBox W b ns lo hi (UInt64.ofNat k) with hYd
  set m := ns[(UInt64.ofNat k + 1).toNat]! with hmd
  have hs1 : k + 1 < ns.size := by unfold depth at hk; omega
  have nN : ((dim ns (k + 1) : ℕ) : ℝ) ≤ (neurons ns : ℝ) := by
    exact_mod_cast dim_le_neurons hs1
  have n256 : ((dim ns (k + 1) : ℕ) : ℝ) ≤ 256 := by exact_mod_cast hN.small (k + 1)
  have hn0 : (0 : ℝ) ≤ (dim ns (k + 1) : ℕ) := by positivity
  obtain ⟨hp', hd'⟩ := backTanh_close (R := R) (Y := Y) (m := m) (S := S)
    (by rw [hm]; exact hN.small _) (by rw [hm]; exact hp)
    (fun i hi => hpf i (by rw [hm] at hi; exact hi))
    (fun i hi => by
      rw [hm] at hi
      obtain ⟨f1, f2, f3, f4, b1, b2, -, -⟩ := cf i hi
      exact ⟨f1, f2, f3, f4, b1, b2⟩)
    (fun i hi => by
      rw [hm] at hi
      obtain ⟨f1, f2, le, -, -⟩ := bY.2.2 i hi
      exact ⟨f1, f2, le⟩) h
  rw [hm] at hp' hd'
  have hμ : ∀ i, 0 ≤ a.2 i := fun i => (abs_nonneg _).trans (hP i)
  have pvb : ∀ i < dim ns (k + 1), |val S.p i| ≤ 2 * a.2 i + τp := fun i hi => by
    have h1 := abs_sub_abs_le_abs_sub (val S.p i) (s.2 i)
    have h2 := hpv i hi
    have h3 := hP i
    have h4 : κ * a.2 i ≤ a.2 i := by nlinarith [hμ i]
    linarith
  -- the lines as reals
  set aL : ℕ → ℝ := fun i => value R[i]!.aL.toBits with haL
  set aU : ℕ → ℝ := fun i => value R[i]!.aU.toBits with haU
  set bL : ℕ → ℝ := fun i => value R[i]!.bL.toBits with hbL
  set bU : ℕ → ℝ := fun i => value R[i]!.bU.toBits with hbU
  set Mi : ℕ → ℝ := fun i => max |val Y.lo i| |val Y.hi i| with hMi
  have lines : ∀ i < dim ns (k + 1), |aL i| ≤ 16 ∧ |aU i| ≤ 16 ∧ |bL i| ≤ 2 ^ 503 ∧
      |bU i| ≤ 2 ^ 503 ∧ 0 ≤ Mi i ∧ Mi i ≤ 2 ^ 18 := fun i hi => by
    obtain ⟨-, -, -, -, b1, b2, b3, b4⟩ := cf i hi
    obtain ⟨-, -, -, y1, y2⟩ := bY.2.2 i hi
    exact ⟨b1, b2, b3, b4, le_max_of_le_left (abs_nonneg _), max_le y1 y2⟩
  have eA : ∀ i, selA R S.p i = if 0 ≤ val S.p i then aU i else aL i := fun i => rfl
  have eB : ∀ i, selB R S.p i = if 0 ≤ val S.p i then bU i else bL i := fun i => rfl
  refine ⟨?_, fun i hi => ?_⟩
  · -- the constant
    have Bt : ∀ i < dim ns (k + 1), max |bL i| |bU i| ≤ 2 ^ 504 := fun i hi => by
      obtain ⟨-, -, b3, b4, -, -⟩ := lines i hi
      exact max_le (b3.trans (by norm_num)) (b4.trans (by norm_num))
    have At : ∀ i < dim ns (k + 1), max |aL i| |aU i| ≤ 32 := fun i hi => by
      obtain ⟨b1, b2, -, -, -, -⟩ := lines i hi
      exact max_le (b1.trans (by norm_num)) (b2.trans (by norm_num))
    have h1 : ∑ i ∈ range (dim ns (k + 1)), |val S.p i| * |selB R S.p i| ≤
        2 * ∑ i ∈ range (dim ns (k + 1)), a.2 i * max |bL i| |bU i| +
          τp * ∑ i ∈ range (dim ns (k + 1)), max |bL i| |bU i| := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [eB]
      have x1 := mul_le_mul (pvb i (mem_range.mp hi)) (sel_abs (val S.p i) (bL i) (bU i))
        (abs_nonneg _) (by linarith [hμ i])
      nlinarith [abs_nonneg (bL i), abs_nonneg (bU i)]
    have h2 : |∑ i ∈ range (dim ns (k + 1)), val S.p i * selB R S.p i| ≤
        ∑ i ∈ range (dim ns (k + 1)), |val S.p i| * |selB R S.p i| :=
      (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => abs_mul _ _))
    have h23 : |∑ i ∈ range (dim ns (k + 1)), val S.p i * selB R S.p i -
        ∑ i ∈ range (dim ns (k + 1)), s.2 i * (if 0 ≤ s.2 i then bU i else bL i)| ≤
        κ * ∑ i ∈ range (dim ns (k + 1)), a.2 i * max |bL i| |bU i| +
          τp * ∑ i ∈ range (dim ns (k + 1)), max |bL i| |bU i| := by
      refine (sum_sub_abs _ _ _).trans ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [eB]
      have x1 := sel_mul_diff (val S.p i) (s.2 i) (bL i) (bU i)
      have x2 := mul_le_mul_of_nonneg_left (hpv i (mem_range.mp hi))
        (show 0 ≤ max |bL i| |bU i| by positivity)
      nlinarith
    have h4 : ∑ i ∈ range (dim ns (k + 1)), (|val S.p i| * |selA R S.p i| / 2 ^ 51 +
        1 / 2 ^ 1073 + 1 / 2 ^ 1071) * max |val Y.lo i| |val Y.hi i| ≤
        (2 * ∑ i ∈ range (dim ns (k + 1)), a.2 i * max |aL i| |aU i| * Mi i +
          τp * ∑ i ∈ range (dim ns (k + 1)), max |aL i| |aU i| * Mi i) / 2 ^ 51 +
          (∑ i ∈ range (dim ns (k + 1)), Mi i) / 2 ^ 1070 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      obtain ⟨-, -, -, -, M0, -⟩ := lines i hi'
      rw [eA]
      have x1 := mul_le_mul (pvb i hi') (sel_abs (val S.p i) (aL i) (aU i)) (abs_nonneg _)
        (by linarith [hμ i])
      have x2 : (|val S.p i| * |if 0 ≤ val S.p i then aU i else aL i| / 2 ^ 51 + 1 / 2 ^ 1073 +
          1 / 2 ^ 1071) * Mi i ≤ ((2 * a.2 i + τp) * max |aL i| |aU i| / 2 ^ 51 + 1 / 2 ^ 1070) *
            Mi i := by
        refine mul_le_mul_of_nonneg_right ?_ M0
        have := div_le_div_of_nonneg_right x1 (show (0 : ℝ) ≤ 2 ^ 51 by norm_num)
        linarith [show (1 : ℝ) / 2 ^ 1073 + 1 / 2 ^ 1071 ≤ 1 / 2 ^ 1070 by norm_num]
      have e : ((2 * a.2 i + τp) * max |aL i| |aU i| / 2 ^ 51 + 1 / 2 ^ 1070) * Mi i =
          (2 * (a.2 i * max |aL i| |aU i| * Mi i) + τp * (max |aL i| |aU i| * Mi i)) / 2 ^ 51 +
            Mi i / 2 ^ 1070 := by ring
      show (|val S.p i| * |if 0 ≤ val S.p i then aU i else aL i| / 2 ^ 51 + 1 / 2 ^ 1073 +
          1 / 2 ^ 1071) * Mi i ≤ _
      linarith
    have hBs : ∑ i ∈ range (dim ns (k + 1)), max |bL i| |bU i| ≤ 2 ^ 512 := by
      calc _ ≤ ∑ _i ∈ range (dim ns (k + 1)), (2 ^ 504 : ℝ) :=
            sum_le_sum fun i hi => Bt i (mem_range.mp hi)
        _ ≤ 2 ^ 512 := by rw [sum_const, card_range, nsmul_eq_mul]; nlinarith
    have hAMs : ∑ i ∈ range (dim ns (k + 1)), max |aL i| |aU i| * Mi i ≤ 2 ^ 31 := by
      calc _ ≤ ∑ _i ∈ range (dim ns (k + 1)), (32 * 2 ^ 18 : ℝ) := sum_le_sum fun i hi => by
            obtain ⟨-, -, -, -, M0, M1⟩ := lines i (mem_range.mp hi)
            exact mul_le_mul (At i (mem_range.mp hi)) M1 M0 (by norm_num)
        _ ≤ 2 ^ 31 := by rw [sum_const, card_range, nsmul_eq_mul]; nlinarith
    have hMs : ∑ i ∈ range (dim ns (k + 1)), Mi i ≤ 2 ^ 26 := by
      calc _ ≤ ∑ _i ∈ range (dim ns (k + 1)), (2 ^ 18 : ℝ) := sum_le_sum fun i hi =>
            (lines i (mem_range.mp hi)).2.2.2.2.2
        _ ≤ 2 ^ 26 := by rw [sum_const, card_range, nsmul_eq_mul]; nlinarith
    have key := tanh_const_alg hn0 nN n256 hκ0 hκ hτp
      (sum_nonneg fun i _ => mul_nonneg (hμ i) (by positivity))
      (sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hμ i) (by positivity))
        (lines i (mem_range.mp hi)).2.2.2.2.1)
      (sum_nonneg fun i _ => by positivity) hBs hAMs hMs hd hD h1 h2 h23 h4 hd'
    have eT : (absTanh ns (progLines W b ns lo hi P K) k a).1 =
        a.1 + ∑ i ∈ range (dim ns (k + 1)), a.2 i * max |bL i| |bU i| +
          ∑ i ∈ range (dim ns (k + 1)), a.2 i * max |aL i| |aU i| * Mi i := by
      show a.1 + ∑ i ∈ range (dim ns (k + 1)), (a.2 i * max |bL i| |bU i| +
        a.2 i * max |aL i| |aU i| * Mi i) = _
      rw [sum_add_distrib, add_assoc]
    rw [eT]
    exact key
  · -- the coefficients
    obtain ⟨b1, b2, -, -, -, -⟩ := lines i hi
    have r := tanh_coef_alg (x := val S.p i) (X := s.2 i) (μ := a.2 i) (p' := val (backTanh R Y m
      S).p i) (sa := selA R S.p i) (SA := if 0 ≤ s.2 i then aU i else aL i)
      (A := max |aL i| |aU i|) hκ hτp (hμ i)
      (max_le (b1.trans (by norm_num)) (b2.trans (by norm_num))) (hpv i hi) (hP i)
      (by rw [eA]; exact sel_abs _ _ _) (by rw [eA]; exact sel_mul_diff _ _ _ _) (hp' i hi)
    refine r.trans ?_
    have hA : 0 ≤ a.2 i * max |aL i| |aU i| := mul_nonneg (hμ i) (by positivity)
    have : (κ + 1 / 2 ^ 50) ≤ κ + (2 * (neurons ns : ℝ) + 8) / 2 ^ 49 := by
      have : (0 : ℝ) ≤ neurons ns := by positivity
      have : (1 : ℝ) / 2 ^ 50 ≤ (2 * (neurons ns : ℝ) + 8) / 2 ^ 49 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
      linarith
    show _ ≤ (κ + (2 * neurons ns + 8) / 2 ^ 49) * (a.2 i * max |aL i| |aU i|) + _
    nlinarith

end Library.Numerics.Interval.Crown
