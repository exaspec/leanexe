module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
The remainder theorem of the two-point Gauss–Legendre rule.  On a cell `[x, y]` of width `h` and
center `c`, the rule is `(h/2)(f(n₁) + f(n₂))` with the nodes `n₁,₂ = c ∓ (h/2)/√3`, the roots of the
Legendre polynomial `P₂(t) = (3t² - 1)/2` moved from `[-1, 1]` to the cell.  For `f` with four
derivatives on the open cell, each continuous on the closed cell (`Smooth4`), `gauss2_peano` writes
the remainder as `∫ K f⁗` with the rule's Peano kernel `K`, a polynomial of degree 4 on each of the
pieces `[x, n₁]`, `[n₁, n₂]`, `[n₂, y]`.  The proof applies the fundamental theorem of calculus on
each piece to `K f''' - K' f'' + K'' f' - K''' f`, whose derivative is `K f⁗ - f`: the kernel and
its first three derivatives vanish at `x` and `y`, the kernel and its first two derivatives are
continuous at the nodes, and its third derivative jumps there by `h/2`, which produces the rule's
values.  The kernel is nonnegative on each piece (`kernelL_nonneg`, `kernelM_nonneg`,
`kernelR_nonneg`), and its integral is the remainder of `(t - c)⁴/24`, which is `h⁵/4320`, so
`|∫ f - rule| ≤ M h⁵/4320` for `|f⁗| ≤ M` (`gauss2_remainder`).
-/

namespace Library.Numerics.Integration.Gauss

open MeasureTheory Set

/-! ### The nodes -/

/-- `1/√3`, the positive root of the Legendre polynomial `P₂(t) = (3t² - 1)/2`. -/
noncomputable def gq : ℝ := 1 / Real.sqrt 3

theorem gq_pos : 0 < gq := by unfold gq; positivity

theorem gq_sq : gq ^ 2 = 1 / 3 := by
  unfold gq
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem gq_bounds : 5 / 9 < gq ∧ gq < 7 / 12 := by
  have h := gq_sq
  have h0 := gq_pos
  constructor <;> nlinarith

/-- The first node `c - (h/2)/√3` of the two-point rule on `[x, y]`. -/
noncomputable def node1 (x y : ℝ) : ℝ := (x + y) / 2 - (y - x) / 2 * gq

/-- The second node `c + (h/2)/√3` of the two-point rule on `[x, y]`. -/
noncomputable def node2 (x y : ℝ) : ℝ := (x + y) / 2 + (y - x) / 2 * gq

/-- The two-point Gauss–Legendre rule on `[x, y]`: the weights `h/2` at the two nodes. -/
noncomputable def gauss2 (f : ℝ → ℝ) (x y : ℝ) : ℝ := (y - x) / 2 * (f (node1 x y) + f (node2 x y))

/-- `f` has the derivatives `f1`, `f2`, `f3`, `f4` on the open cell `(x, y)`, and these five
functions are continuous on the closed cell. -/
def Smooth4 (f f1 f2 f3 f4 : ℝ → ℝ) (x y : ℝ) : Prop :=
  ContinuousOn f (Icc x y) ∧ ContinuousOn f1 (Icc x y) ∧ ContinuousOn f2 (Icc x y) ∧
    ContinuousOn f3 (Icc x y) ∧ ContinuousOn f4 (Icc x y) ∧
    ∀ t ∈ Ioo x y, HasDerivAt f (f1 t) t ∧ HasDerivAt f1 (f2 t) t ∧ HasDerivAt f2 (f3 t) t ∧
      HasDerivAt f3 (f4 t) t

theorem Smooth4.mono {f f1 f2 f3 f4 : ℝ → ℝ} {x y p q : ℝ} (hs : Smooth4 f f1 f2 f3 f4 x y)
    (hxp : x ≤ p) (hqy : q ≤ y) : Smooth4 f f1 f2 f3 f4 p q := by
  obtain ⟨c0, c1, c2, c3, c4, hd⟩ := hs
  have s := Icc_subset_Icc hxp hqy
  exact ⟨c0.mono s, c1.mono s, c2.mono s, c3.mono s, c4.mono s,
    fun t ht => hd t (Ioo_subset_Ioo hxp hqy ht)⟩

/-! ### One piece of the kernel -/

/-- On a piece `[p, q]` of the cell and for a kernel piece `K` with `K'''' = 1`, the fundamental
theorem of calculus applied to `K f''' - K' f'' + K'' f' - K''' f`. -/
theorem piece_ftc {f f1 f2 f3 f4 K K1 K2 K3 : ℝ → ℝ} {x y p q : ℝ}
    (hs : Smooth4 f f1 f2 f3 f4 x y) (hxp : x ≤ p) (hpq : p ≤ q) (hqy : q ≤ y)
    (hK : ∀ t, HasDerivAt K (K1 t) t) (hK1 : ∀ t, HasDerivAt K1 (K2 t) t)
    (hK2 : ∀ t, HasDerivAt K2 (K3 t) t) (hK3 : ∀ t, HasDerivAt K3 1 t) :
    ∫ t in p..q, (K t * f4 t - f t) =
      (K q * f3 q - K1 q * f2 q + K2 q * f1 q - K3 q * f q) -
        (K p * f3 p - K1 p * f2 p + K2 p * f1 p - K3 p * f p) := by
  obtain ⟨c0, c1, c2, c3, c4, hd⟩ := hs
  have sub : Icc p q ⊆ Icc x y := Icc_subset_Icc hxp hqy
  have subo : Ioo p q ⊆ Ioo x y := Ioo_subset_Ioo hxp hqy
  have cK : Continuous K := continuous_iff_continuousAt.mpr fun t => (hK t).continuousAt
  have cK1 : Continuous K1 := continuous_iff_continuousAt.mpr fun t => (hK1 t).continuousAt
  have cK2 : Continuous K2 := continuous_iff_continuousAt.mpr fun t => (hK2 t).continuousAt
  have cK3 : Continuous K3 := continuous_iff_continuousAt.mpr fun t => (hK3 t).continuousAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => K t * f3 t - K1 t * f2 t + K2 t * f1 t - K3 t * f t) hpq ?_ ?_ ?_
  · exact (((cK.continuousOn.mul (c3.mono sub)).sub (cK1.continuousOn.mul (c2.mono sub))).add
      (cK2.continuousOn.mul (c1.mono sub))).sub (cK3.continuousOn.mul (c0.mono sub))
  · intro t ht
    obtain ⟨d0, d1, d2, d3⟩ := hd t (subo ht)
    have := ((((hK t).mul d3).sub ((hK1 t).mul d2)).add ((hK2 t).mul d1)).sub ((hK3 t).mul d0)
    convert this using 1
    ring
  · exact ((cK.continuousOn.mul (c4.mono sub)).sub (c0.mono sub)).intervalIntegrable_of_Icc hpq

/-! ### The kernel -/

/-- The kernel on the left piece `[x, n₁]`. -/
noncomputable def kernelL (x t : ℝ) : ℝ := (t - x) ^ 4 / 24

/-- The kernel on the middle piece `[n₁, n₂]`. -/
noncomputable def kernelM (x y t : ℝ) : ℝ :=
  (y - t) ^ 4 / 24 - (y - x) / 2 * (node2 x y - t) ^ 3 / 6

/-- The kernel on the right piece `[n₂, y]`. -/
noncomputable def kernelR (y t : ℝ) : ℝ := (y - t) ^ 4 / 24

theorem kernelL_nonneg (x t : ℝ) : 0 ≤ kernelL x t := by unfold kernelL; positivity

theorem kernelR_nonneg (y t : ℝ) : 0 ≤ kernelR y t := by unfold kernelR; positivity

/-- `(H + w)⁴ - 4H(Hq + w)³ ≥ 0` for `w² ≤ H²/3` and `q = 1/√3`: the middle piece of the kernel,
times 24, with `H = h/2` and `w = c - t`. -/
theorem mid_poly_nonneg {H w : ℝ} (hw : w ^ 2 ≤ H ^ 2 / 3) :
    0 ≤ (H + w) ^ 4 - 4 * H * (H * gq + w) ^ 3 := by
  have hq := gq_sq
  obtain ⟨q1, q2⟩ := gq_bounds
  have key : (H + w) ^ 4 - 4 * H * (H * gq + w) ^ 3 =
      (w ^ 2 - H ^ 2 / 3) * (w ^ 2 + H ^ 2 * (19 / 3 - 12 * gq)) + H ^ 4 * (28 / 9 - 16 * gq / 3) := by
    linear_combination (-4 * H ^ 4 * gq - 12 * H ^ 3 * w) * hq
  rw [key]
  have a : w ^ 2 - H ^ 2 / 3 ≤ 0 := by linarith
  have b : w ^ 2 + H ^ 2 * (19 / 3 - 12 * gq) ≤ 0 := by nlinarith [sq_nonneg H]
  have c : 0 ≤ H ^ 4 * (28 / 9 - 16 * gq / 3) := mul_nonneg (by positivity) (by linarith)
  nlinarith [mul_nonneg_of_nonpos_of_nonpos a b]

theorem kernelM_nonneg {x y t : ℝ} (ht : t ∈ Icc (node1 x y) (node2 x y)) : 0 ≤ kernelM x y t := by
  unfold kernelM
  set H := (y - x) / 2
  have hy : y - t = H + ((x + y) / 2 - t) := by simp only [H]; ring
  have hn : node2 x y - t = H * gq + ((x + y) / 2 - t) := by unfold node2; simp only [H]; ring
  have hw : ((x + y) / 2 - t) ^ 2 ≤ H ^ 2 / 3 := by
    obtain ⟨h1, h2⟩ := ht
    unfold node1 at h1
    unfold node2 at h2
    have e : (H * gq) ^ 2 = H ^ 2 / 3 := by rw [mul_pow, gq_sq]; ring
    have a : 0 ≤ H * gq - ((x + y) / 2 - t) := by simp only [H]; linarith
    have b : 0 ≤ H * gq + ((x + y) / 2 - t) := by simp only [H]; linarith
    nlinarith [mul_nonneg a b]
  rw [hy, hn]
  have := mid_poly_nonneg hw
  linarith

/-! ### The Peano identity -/

theorem node_order {x y : ℝ} (hxy : x ≤ y) :
    x ≤ node1 x y ∧ node1 x y ≤ node2 x y ∧ node2 x y ≤ y := by
  obtain ⟨q1, q2⟩ := gq_bounds
  have h0 : 0 ≤ (y - x) / 2 := by linarith
  unfold node1 node2
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **The Peano identity.**  The remainder of the two-point rule is the integral of the kernel times
the fourth derivative. -/
theorem gauss2_peano {f f1 f2 f3 f4 : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hs : Smooth4 f f1 f2 f3 f4 x y) :
    (∫ t in x..y, f t) - gauss2 f x y =
      (∫ t in x..node1 x y, kernelL x t * f4 t) +
        (∫ t in node1 x y..node2 x y, kernelM x y t * f4 t) +
          ∫ t in node2 x y..y, kernelR y t * f4 t := by
  obtain ⟨o1, o2, o3⟩ := node_order hxy
  set n1 := node1 x y with hn1
  set n2 := node2 x y with hn2
  set H := (y - x) / 2 with hH
  have hq := gq_sq
  -- the three pieces
  have IL := piece_ftc (K := fun t => (t - x) ^ 4 / 24) (K1 := fun t => (t - x) ^ 3 / 6)
    (K2 := fun t => (t - x) ^ 2 / 2) (K3 := fun t => t - x) hs le_rfl o1 (o2.trans o3)
    (fun t => by convert (((hasDerivAt_id' (x := t)).sub_const x).pow 4).div_const 24 using 1; simp; ring)
    (fun t => by convert (((hasDerivAt_id' (x := t)).sub_const x).pow 3).div_const 6 using 1; simp; ring)
    (fun t => by convert (((hasDerivAt_id' (x := t)).sub_const x).pow 2).div_const 2 using 1; simp)
    (fun t => by simpa using (hasDerivAt_id' (x := t)).sub_const x)
  have IM := piece_ftc (K := fun t => (y - t) ^ 4 / 24 - H * (n2 - t) ^ 3 / 6)
    (K1 := fun t => -(y - t) ^ 3 / 6 + H * (n2 - t) ^ 2 / 2)
    (K2 := fun t => (y - t) ^ 2 / 2 - H * (n2 - t)) (K3 := fun t => -(y - t) + H)
    hs o1 o2 o3
    (fun t => by
      convert ((((hasDerivAt_id' (x := t)).const_sub y).pow 4).div_const 24).sub
        ((((hasDerivAt_id' (x := t)).const_sub n2).pow 3).const_mul H |>.div_const 6) using 1; simp; ring)
    (fun t => by
      convert ((((hasDerivAt_id' (x := t)).const_sub y).pow 3).div_const 6).neg.add
        ((((hasDerivAt_id' (x := t)).const_sub n2).pow 2).const_mul H |>.div_const 2) using 1
      · funext s; simp; ring
      · simp; ring)
    (fun t => by
      convert ((((hasDerivAt_id' (x := t)).const_sub y).pow 2).div_const 2).sub
        (((hasDerivAt_id' (x := t)).const_sub n2).const_mul H) using 1; simp; ring)
    (fun t => by
      convert (((hasDerivAt_id' (x := t)).const_sub y).neg).add_const H using 1; simp)
  have IR := piece_ftc (K := fun t => (y - t) ^ 4 / 24) (K1 := fun t => -(y - t) ^ 3 / 6)
    (K2 := fun t => (y - t) ^ 2 / 2) (K3 := fun t => -(y - t)) hs (o1.trans o2) o3 le_rfl
    (fun t => by
      convert (((hasDerivAt_id' (x := t)).const_sub y).pow 4).div_const 24 using 1; simp; ring)
    (fun t => by
      convert ((((hasDerivAt_id' (x := t)).const_sub y).pow 3).div_const 6).neg using 1
      · funext s; simp; ring
      · simp; ring)
    (fun t => by
      convert (((hasDerivAt_id' (x := t)).const_sub y).pow 2).div_const 2 using 1; simp; ring)
    (fun t => by
      convert ((hasDerivAt_id' (x := t)).const_sub y).neg using 1; simp)
  -- integrability
  obtain ⟨c0, -, -, -, c4, -⟩ := hs
  have fint : ∀ p q, x ≤ p → p ≤ q → q ≤ y → IntervalIntegrable f volume p q := fun p q a b c =>
    (c0.mono (Icc_subset_Icc a c)).intervalIntegrable_of_Icc b
  have kint : ∀ (K : ℝ → ℝ), Continuous K → ∀ p q, x ≤ p → p ≤ q → q ≤ y →
      IntervalIntegrable (fun t => K t * f4 t) volume p q := fun K hK p q a b c =>
    (hK.continuousOn.mul (c4.mono (Icc_subset_Icc a c))).intervalIntegrable_of_Icc b
  rw [intervalIntegral.integral_sub (kint _ (by fun_prop) _ _ le_rfl o1 (o2.trans o3))
    (fint _ _ le_rfl o1 (o2.trans o3))] at IL
  rw [intervalIntegral.integral_sub (kint _ (by fun_prop) _ _ o1 o2 o3) (fint _ _ o1 o2 o3)] at IM
  rw [intervalIntegral.integral_sub (kint _ (by fun_prop) _ _ (o1.trans o2) o3 le_rfl)
    (fint _ _ (o1.trans o2) o3 le_rfl)] at IR
  have split : (∫ t in x..y, f t) = (∫ t in x..n1, f t) + (∫ t in n1..n2, f t) + ∫ t in n2..y, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (fint _ _ le_rfl o1 (o2.trans o3))
      (fint _ _ o1 o2 o3), intervalIntegral.integral_add_adjacent_intervals
      ((fint _ _ le_rfl o1 (o2.trans o3)).trans (fint _ _ o1 o2 o3)) (fint _ _ (o1.trans o2) o3 le_rfl)]
  -- the kernel pieces as the named kernels
  have eL : (∫ t in x..n1, (t - x) ^ 4 / 24 * f4 t) = ∫ t in x..n1, kernelL x t * f4 t := rfl
  have eM : (∫ t in n1..n2, ((y - t) ^ 4 / 24 - H * (n2 - t) ^ 3 / 6) * f4 t) =
      ∫ t in n1..n2, kernelM x y t * f4 t := rfl
  have eR : (∫ t in n2..y, (y - t) ^ 4 / 24 * f4 t) = ∫ t in n2..y, kernelR y t * f4 t := rfl
  rw [eL] at IL
  rw [eM] at IM
  rw [eR] at IR
  -- the boundary terms
  have hn1' : n1 = x + H - H * gq := by rw [hn1, hH]; unfold node1; ring
  have hn2' : n2 = x + H + H * gq := by rw [hn2, hH]; unfold node2; ring
  have hy' : y = x + 2 * H := by rw [hH]; ring
  have b1 : (n1 - x) ^ 4 / 24 = (y - n1) ^ 4 / 24 - H * (n2 - n1) ^ 3 / 6 := by
    rw [hn1', hn2', hy']; linear_combination (H ^ 4 * gq) * hq
  have b2 : (n1 - x) ^ 3 / 6 = -(y - n1) ^ 3 / 6 + H * (n2 - n1) ^ 2 / 2 := by
    rw [hn1', hn2', hy']; linear_combination (-H ^ 3) * hq
  have b3 : (n1 - x) ^ 2 / 2 = (y - n1) ^ 2 / 2 - H * (n2 - n1) := by
    rw [hn1', hn2', hy']; ring
  have b4 : n1 - x = -(y - n1) + H + H := by rw [hn1', hy']; ring
  unfold gauss2
  rw [← hn1, ← hn2, ← hH, split]
  have z1 : (x - x) ^ 4 / 24 * f3 x - (x - x) ^ 3 / 6 * f2 x + (x - x) ^ 2 / 2 * f1 x -
      (x - x) * f x = 0 := by ring
  have z2 : (y - y) ^ 4 / 24 * f3 y - -(y - y) ^ 3 / 6 * f2 y + (y - y) ^ 2 / 2 * f1 y -
      -(y - y) * f y = 0 := by ring
  rw [z1, sub_zero] at IL
  rw [z2, zero_sub] at IR
  rw [b1, b2, b3, b4] at IL
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    mul_zero, sub_zero, add_zero] at IM IR
  linear_combination -IL - IM - IR

/-! ### The remainder -/

theorem quartic_integral (x y : ℝ) :
    ∫ t in x..y, (t - (x + y) / 2) ^ 4 / 24 = (y - x) ^ 5 / 1920 := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun t => t ^ 4),
    integral_pow]
  ring

/-- The kernel's integral is `h⁵/4320`, the remainder of `(t - c)⁴/24`. -/
theorem kernel_integral {x y : ℝ} (hxy : x ≤ y) :
    (∫ t in x..node1 x y, kernelL x t) + (∫ t in node1 x y..node2 x y, kernelM x y t) +
      ∫ t in node2 x y..y, kernelR y t = (y - x) ^ 5 / 4320 := by
  set c := (x + y) / 2
  have hs : Smooth4 (fun t => (t - c) ^ 4 / 24) (fun t => (t - c) ^ 3 / 6) (fun t => (t - c) ^ 2 / 2)
      (fun t => t - c) (fun _ => 1) x y := by
    refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, fun t _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · convert (((hasDerivAt_id' (x := t)).sub_const c).pow 4).div_const 24 using 1; simp; ring
    · convert (((hasDerivAt_id' (x := t)).sub_const c).pow 3).div_const 6 using 1; simp; ring
    · convert (((hasDerivAt_id' (x := t)).sub_const c).pow 2).div_const 2 using 1; simp
    · simpa using (hasDerivAt_id' (x := t)).sub_const c
  have e := gauss2_peano hxy hs
  simp only [mul_one] at e
  rw [← e, quartic_integral]
  unfold gauss2 node1 node2
  have hq := gq_sq
  have hq4 : gq ^ 4 = 1 / 9 := by rw [show gq ^ 4 = (gq ^ 2) ^ 2 by ring, hq]; norm_num
  simp only [c]
  ring_nf
  rw [hq4]
  ring

theorem piece_bound {K f4 : ℝ → ℝ} {p q M : ℝ} (hpq : p ≤ q) (hK : ContinuousOn K (Icc p q))
    (hf : ContinuousOn f4 (Icc p q)) (h0 : ∀ t ∈ Icc p q, 0 ≤ K t)
    (hM : ∀ t ∈ Icc p q, |f4 t| ≤ M) :
    |∫ t in p..q, K t * f4 t| ≤ (∫ t in p..q, K t) * M := by
  rw [← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs hpq).trans
    (intervalIntegral.integral_mono_on hpq ((hK.mul hf).abs.intervalIntegrable_of_Icc hpq)
      ((hK.mul continuousOn_const).intervalIntegrable_of_Icc hpq) fun t ht => ?_)
  rw [abs_mul, abs_of_nonneg (h0 t ht)]
  exact mul_le_mul_of_nonneg_left (hM t ht) (h0 t ht)

/-- **The remainder theorem of the two-point Gauss–Legendre rule.**  For `f` with four derivatives
on the open cell `(x, y)`, continuous on the closed cell, and `|f⁗| ≤ M` there,
`|∫ₓʸ f - (h/2)(f(n₁) + f(n₂))| ≤ M h⁵/4320`. -/
theorem gauss2_remainder {f f1 f2 f3 f4 : ℝ → ℝ} {x y M : ℝ} (hxy : x ≤ y)
    (hs : Smooth4 f f1 f2 f3 f4 x y) (hM : ∀ t ∈ Icc x y, |f4 t| ≤ M) :
    |(∫ t in x..y, f t) - gauss2 f x y| ≤ M * (y - x) ^ 5 / 4320 := by
  obtain ⟨o1, o2, o3⟩ := node_order hxy
  have c4 := hs.2.2.2.2.1
  rw [gauss2_peano hxy hs]
  have bL := piece_bound (K := kernelL x) o1 (by unfold kernelL; fun_prop)
    (c4.mono (Icc_subset_Icc le_rfl (o2.trans o3))) (fun t _ => kernelL_nonneg x t)
    (fun t ht => hM t (Icc_subset_Icc le_rfl (o2.trans o3) ht))
  have bM := piece_bound (K := kernelM x y) o2 (by unfold kernelM; fun_prop)
    (c4.mono (Icc_subset_Icc o1 o3)) (fun t ht => kernelM_nonneg ht)
    (fun t ht => hM t (Icc_subset_Icc o1 o3 ht))
  have bR := piece_bound (K := kernelR y) o3 (by unfold kernelR; fun_prop)
    (c4.mono (Icc_subset_Icc (o1.trans o2) le_rfl)) (fun t _ => kernelR_nonneg y t)
    (fun t ht => hM t (Icc_subset_Icc (o1.trans o2) le_rfl ht))
  have hk := kernel_integral hxy
  calc _ ≤ |∫ t in x..node1 x y, kernelL x t * f4 t| + |∫ t in node1 x y..node2 x y, kernelM x y t * f4 t|
        + |∫ t in node2 x y..y, kernelR y t * f4 t| := abs_add_three _ _ _
    _ ≤ ((∫ t in x..node1 x y, kernelL x t) + (∫ t in node1 x y..node2 x y, kernelM x y t) +
          ∫ t in node2 x y..y, kernelR y t) * M := by linarith
    _ = M * (y - x) ^ 5 / 4320 := by rw [hk]; ring

/-- A function with four continuous derivatives on `ℝ` meets `Smooth4` on every cell with its
iterated derivatives. -/
theorem smooth4_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x y : ℝ) :
    Smooth4 f (iteratedDeriv 1 f) (iteratedDeriv 2 f) (iteratedDeriv 3 f) (iteratedDeriv 4 f) x y := by
  have c : ∀ k : ℕ, k ≤ 4 → Continuous (iteratedDeriv k f) := fun k hk =>
    hf.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have d : ∀ k : ℕ, k < 4 → ∀ t, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t :=
    fun k hk t => by
      rw [iteratedDeriv_succ]
      exact ((hf.differentiable_iteratedDeriv k (by exact_mod_cast hk)) t).hasDerivAt
  have d0 : ∀ t, HasDerivAt f (iteratedDeriv 1 f t) t := fun t => by
    simpa using d 0 (by norm_num) t
  refine ⟨hf.continuous.continuousOn, (c 1 (by norm_num)).continuousOn,
    (c 2 (by norm_num)).continuousOn, (c 3 (by norm_num)).continuousOn,
    (c 4 le_rfl).continuousOn, fun t _ => ⟨d0 t, d 1 (by norm_num) t, d 2 (by norm_num) t,
      d 3 (by norm_num) t⟩⟩

/-- `gauss2_remainder` for a function with four continuous derivatives on `ℝ`. -/
theorem gauss2_remainder_of_contDiff {f : ℝ → ℝ} {x y M : ℝ} (hxy : x ≤ y) (hf : ContDiff ℝ 4 f)
    (hM : ∀ t ∈ Icc x y, |iteratedDeriv 4 f t| ≤ M) :
    |(∫ t in x..y, f t) - gauss2 f x y| ≤ M * (y - x) ^ 5 / 4320 :=
  gauss2_remainder hxy (smooth4_of_contDiff hf x y) hM

end Library.Numerics.Integration.Gauss
