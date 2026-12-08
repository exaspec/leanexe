module

public import Library.Numerics.Interval.Jets.Spec
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
The calculus of the jet relation.  `JetOn.deriv_mem` and `JetOn.deriv2_mem` state what the
relation implies for `f'` and `f''` on the closed cell; `jetOn_of_differentiableOn` gives the
relation for a function twice differentiable on an open set around the cell, and
`jetOn_of_differentiable` and `jetOn_of_contDiff` for one twice differentiable everywhere.
`jetOn_coord` and `jetBox_of_coords` convert between a vector of jets and its coordinates.
`jetOn_const`, `jetOn_add`, `jetOn_mul`, `jetOn_tanh`, and `jetBox_affine` propagate the relation
through the operations from facts about the intervals of the result at every point of the
operands' intervals, which `Proof.lean` takes from the interval library's soundness theorems.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open scoped Matrix

/-- On the cell, the first derivative of `f` lies in the first interval. -/
theorem JetOn.deriv_mem {J : Jet2} {a b : ℝ} {f : ℝ → ℝ} (h : JetOn J a b f) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : Contains J.d1 (deriv f x) := by
  obtain ⟨f₁, f₂, hf⟩ := h
  obtain ⟨d, -, -, c1, -⟩ := hf x hx
  rw [d.self_of_nhds.deriv]; exact c1

/-- On the closed cell, the second derivative of `f` lies in the second interval. -/
theorem JetOn.deriv2_mem {J : Jet2} {a b : ℝ} {f : ℝ → ℝ} (h : JetOn J a b f) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : Contains J.d2 (deriv (deriv f) x) := by
  obtain ⟨f₁, f₂, hf⟩ := h
  obtain ⟨d, d2, -, -, c2⟩ := hf x hx
  have hev : deriv f =ᶠ[nhds x] f₁ := by
    filter_upwards [d] with y hy
    exact hy.deriv
  rw [hev.deriv_eq, d2.deriv]; exact c2

/-- A function twice differentiable on an open set around the cell, with `f`, `f'`, and `f''` in
the intervals on the cell, meets the relation with `f₁ = f'` and `f₂ = f''`. -/
theorem jetOn_of_differentiableOn {J : Jet2} {a b : ℝ} {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hsub : Set.Icc a b ⊆ U) (hf : DifferentiableOn ℝ f U)
    (hf' : DifferentiableOn ℝ (deriv f) U)
    (hc : ∀ x ∈ Set.Icc a b, Contains J.val (f x) ∧ Contains J.d1 (deriv f x) ∧
      Contains J.d2 (deriv (deriv f) x)) :
    JetOn J a b f := by
  refine ⟨deriv f, deriv (deriv f), fun x hx => ⟨?_, ?_, (hc x hx).1, (hc x hx).2.1,
    (hc x hx).2.2⟩⟩
  · filter_upwards [hU.mem_nhds (hsub hx)] with y hy
    exact ((hf y hy).differentiableAt (hU.mem_nhds hy)).hasDerivAt
  · exact ((hf' x (hsub hx)).differentiableAt (hU.mem_nhds (hsub hx))).hasDerivAt

/-- A function with a derivative everywhere whose derivative has a derivative everywhere, with
`f`, `f'`, and `f''` in the intervals on the cell, meets the relation with `f₁ = f'` and
`f₂ = f''`. -/
theorem jetOn_of_differentiable {J : Jet2} {a b : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f))
    (hc : ∀ x ∈ Set.Icc a b, Contains J.val (f x) ∧ Contains J.d1 (deriv f x) ∧
      Contains J.d2 (deriv (deriv f) x)) :
    JetOn J a b f :=
  ⟨deriv f, deriv (deriv f), fun x hx =>
    ⟨Filter.Eventually.of_forall fun y => (hf y).hasDerivAt, (hf' x).hasDerivAt, (hc x hx).1,
      (hc x hx).2.1, (hc x hx).2.2⟩⟩

/-- A function of class `C²` with `f`, `f'`, and `f''` in the intervals on the cell meets the
relation. -/
theorem jetOn_of_contDiff {J : Jet2} {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : ∀ x ∈ Set.Icc a b, Contains J.val (f x) ∧ Contains J.d1 (deriv f x) ∧
      Contains J.d2 (deriv (deriv f) x)) :
    JetOn J a b f := by
  have h2 : ContDiff ℝ (1 + 1) f := by norm_num; exact hf
  obtain ⟨d1, -, h1⟩ := contDiff_succ_iff_deriv.mp h2
  exact jetOn_of_differentiable d1 (h1.differentiable one_ne_zero) hc

/-- The constant `c` with intervals that contain `c`, 0, and 0. -/
theorem jetOn_const {J : Jet2} {c : ℝ} (hv : Contains J.val c) (h1 : Contains J.d1 0)
    (h2 : Contains J.d2 0) (a b : ℝ) : JetOn J a b fun _ => c :=
  ⟨fun _ => 0, fun _ => 0, fun _ _ =>
    ⟨Filter.Eventually.of_forall fun _ => hasDerivAt_const _ _, hasDerivAt_const _ _, hv, h1, h2⟩⟩

/-- The sum rule, from the sums of the points of the operands' intervals. -/
theorem jetOn_add {A B R : Jet2} {a b : ℝ} {f g : ℝ → ℝ}
    (hv : ∀ x y, Contains A.val x → Contains B.val y → Contains R.val (x + y))
    (h1 : ∀ x y, Contains A.d1 x → Contains B.d1 y → Contains R.d1 (x + y))
    (h2 : ∀ x y, Contains A.d2 x → Contains B.d2 y → Contains R.d2 (x + y))
    (hf : JetOn A a b f) (hg : JetOn B a b g) : JetOn R a b (f + g) := by
  obtain ⟨f₁, f₂, hf⟩ := hf
  obtain ⟨g₁, g₂, hg⟩ := hg
  refine ⟨f₁ + g₁, f₂ + g₂, fun x hx => ?_⟩
  obtain ⟨df, df1, cf, cf1, cf2⟩ := hf x hx
  obtain ⟨dg, dg1, cg, cg1, cg2⟩ := hg x hx
  refine ⟨?_, df1.add dg1, hv _ _ cf cg, h1 _ _ cf1 cg1, h2 _ _ cf2 cg2⟩
  filter_upwards [df, dg] with y h1 h2
  exact h1.add h2

/-- The product rules `f'g + fg'` and `f''g + 2f'g' + fg''`, from the corresponding combinations
of the points of the operands' intervals. -/
theorem jetOn_mul {A B R : Jet2} {a b : ℝ} {f g : ℝ → ℝ}
    (hv : ∀ x y, Contains A.val x → Contains B.val y → Contains R.val (x * y))
    (h1 : ∀ x x₁ y y₁, Contains A.val x → Contains A.d1 x₁ → Contains B.val y →
      Contains B.d1 y₁ → Contains R.d1 (x₁ * y + x * y₁))
    (h2 : ∀ x x₁ x₂ y y₁ y₂, Contains A.val x → Contains A.d1 x₁ → Contains A.d2 x₂ →
      Contains B.val y → Contains B.d1 y₁ → Contains B.d2 y₂ →
      Contains R.d2 (x₂ * y + 2 * (x₁ * y₁) + x * y₂))
    (hf : JetOn A a b f) (hg : JetOn B a b g) : JetOn R a b (f * g) := by
  obtain ⟨f₁, f₂, hf⟩ := hf
  obtain ⟨g₁, g₂, hg⟩ := hg
  refine ⟨fun t => f₁ t * g t + f t * g₁ t,
    fun t => f₂ t * g t + 2 * (f₁ t * g₁ t) + f t * g₂ t, fun x hx => ?_⟩
  obtain ⟨df, df1, cf, cf1, cf2⟩ := hf x hx
  obtain ⟨dg, dg1, cg, cg1, cg2⟩ := hg x hx
  refine ⟨?_, ?_, hv _ _ cf cg, h1 _ _ _ _ cf cf1 cg cg1,
    h2 _ _ _ _ _ _ cf cf1 cf2 cg cg1 cg2⟩
  · filter_upwards [df, dg] with y h1 h2
    exact h1.mul h2
  have := (df1.mul dg.self_of_nhds).add (df.self_of_nhds.mul dg1)
  convert this using 1
  ring

/-- The affine map `t ↦ W z(t) + b`, from the images of the points of the input boxes: its
derivatives are `W z'` and `W z''`, since the bias is constant. -/
theorem jetBox_affine {m n : ℕ} {W : Matrix (Fin m) (Fin n) ℝ} {c : Fin m → ℝ}
    {vlo vhi d1lo d1hi d2lo d2hi Vlo Vhi D1lo D1hi D2lo D2hi : Array Float} {a b : ℝ}
    {z : ℝ → Fin n → ℝ}
    (hv : ∀ v ∈ Set.Icc (vec n vlo) (vec n vhi), W *ᵥ v + c ∈ Set.Icc (vec m Vlo) (vec m Vhi))
    (h1 : ∀ v ∈ Set.Icc (vec n d1lo) (vec n d1hi), W *ᵥ v ∈ Set.Icc (vec m D1lo) (vec m D1hi))
    (h2 : ∀ v ∈ Set.Icc (vec n d2lo) (vec n d2hi), W *ᵥ v ∈ Set.Icc (vec m D2lo) (vec m D2hi))
    (hz : JetBox n vlo vhi d1lo d1hi d2lo d2hi a b z) :
    JetBox m Vlo Vhi D1lo D1hi D2lo D2hi a b fun t => W *ᵥ z t + c := by
  obtain ⟨z₁, z₂, hz⟩ := hz
  refine ⟨fun t => W *ᵥ z₁ t, fun t => W *ᵥ z₂ t, fun x hx => ?_⟩
  obtain ⟨d, d1, c0, c1, c2⟩ := hz x hx
  have e1 := hasDerivAt_affine W 0 d1
  simp only [add_zero] at e1
  refine ⟨?_, e1, hv _ c0, h1 _ c1, h2 _ c2⟩
  filter_upwards [d] with y hy
  exact hasDerivAt_affine W c hy

/-- `tanh' = 1 - tanh²`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  convert h using 1
  have hc := (Real.cosh_pos x).ne'
  have hs := Real.cosh_sq_sub_sinh_sq x
  field_simp

/-- The composition with `tanh`: `y = tanh z` has `y' = (1 - y²) z'` and
`y'' = (1 - y²)(z'' - 2 y z'²)`, from the corresponding combinations of the points of the
operand's intervals. -/
theorem jetOn_tanh {Z R : Jet2} {a b : ℝ} {z : ℝ → ℝ}
    (hv : ∀ x, Contains Z.val x → Contains R.val (Real.tanh x))
    (h1 : ∀ x x₁, Contains Z.val x → Contains Z.d1 x₁ →
      Contains R.d1 ((1 - Real.tanh x ^ 2) * x₁))
    (h2 : ∀ x x₁ x₂, Contains Z.val x → Contains Z.d1 x₁ → Contains Z.d2 x₂ →
      Contains R.d2 ((1 - Real.tanh x ^ 2) * (x₂ - 2 * Real.tanh x * x₁ ^ 2)))
    (hz : JetOn Z a b z) : JetOn R a b fun t => Real.tanh (z t) := by
  obtain ⟨z₁, z₂, hz⟩ := hz
  refine ⟨fun t => (1 - Real.tanh (z t) ^ 2) * z₁ t,
    fun t => (1 - Real.tanh (z t) ^ 2) * (z₂ t - 2 * Real.tanh (z t) * z₁ t ^ 2),
    fun x hx => ?_⟩
  obtain ⟨d, d1, c0, c1, c2⟩ := hz x hx
  have ht := (hasDerivAt_tanh (z x)).comp x d.self_of_nhds
  refine ⟨?_, ?_, hv _ c0, h1 _ _ c0 c1, h2 _ _ _ c0 c1 c2⟩
  · filter_upwards [d] with y hy
    exact (hasDerivAt_tanh (z y)).comp y hy
  have hg := ((ht.pow 2).const_sub 1).mul d1
  convert hg using 1
  · funext t
    simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  · simp only [Pi.pow_apply, Function.comp_apply]
    push_cast
    ring

/-- Coordinate `i` of a vector of jets as a jet of three accepted intervals. -/
def coordJet (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (i : ℕ) : Jet2 :=
  ⟨⟨0, vlo[i]!, vhi[i]!⟩, ⟨0, d1lo[i]!, d1hi[i]!⟩, ⟨0, d2lo[i]!, d2hi[i]!⟩⟩

/-- Every coordinate of a vector function in the boxes of a vector of jets meets the relation of
`JetOn` with the coordinate's jet, when the coordinate's ends are finite. -/
theorem jetOn_coord {n : ℕ} {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {a b : ℝ}
    {z : ℝ → Fin n → ℝ} (hz : JetBox n vlo vhi d1lo d1hi d2lo d2hi a b z) (i : Fin n)
    (hf : ∀ xs ∈ [vlo, vhi, d1lo, d1hi, d2lo, d2hi], Finite xs[i.val]!.toBits) :
    JetOn (coordJet vlo vhi d1lo d1hi d2lo d2hi i) a b fun t => z t i := by
  obtain ⟨z₁, z₂, hz⟩ := hz
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hf
  refine ⟨fun t => z₁ t i, fun t => z₂ t i, fun x hx => ?_⟩
  obtain ⟨d, d1, c0, c1, c2⟩ := hz x hx
  refine ⟨?_, hasDerivAt_pi.mp d1 i, ⟨rfl, f1, f2, c0.1 i, c0.2 i⟩, ⟨rfl, f3, f4, c1.1 i, c1.2 i⟩,
    ⟨rfl, f5, f6, c2.1 i, c2.2 i⟩⟩
  filter_upwards [d] with y hy
  exact hasDerivAt_pi.mp hy i

/-- Coordinates that meet the relation with the jets of a vector of jets form a vector function in
its boxes. -/
theorem jetBox_of_coords {n : ℕ} {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {a b : ℝ}
    {z : Fin n → ℝ → ℝ} (h : ∀ i : Fin n, JetOn (coordJet vlo vhi d1lo d1hi d2lo d2hi i) a b (z i)) :
    JetBox n vlo vhi d1lo d1hi d2lo d2hi a b fun t i => z i t := by
  choose f₁ f₂ hf using h
  refine ⟨fun t i => f₁ i t, fun t i => f₂ i t, fun x hx => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have hall : ∀ᶠ y in nhds x, ∀ i, HasDerivAt (z i) (f₁ i y) y :=
      Filter.eventually_all.mpr fun i => (hf i x hx).1
    filter_upwards [hall] with y hy
    exact hasDerivAt_pi.mpr hy
  · exact hasDerivAt_pi.mpr fun i => (hf i x hx).2.1
  · exact ⟨fun i => (hf i x hx).2.2.1.2.2.2.1, fun i => (hf i x hx).2.2.1.2.2.2.2⟩
  · exact ⟨fun i => (hf i x hx).2.2.2.1.2.2.2.1, fun i => (hf i x hx).2.2.2.1.2.2.2.2⟩
  · exact ⟨fun i => (hf i x hx).2.2.2.2.2.2.2.1, fun i => (hf i x hx).2.2.2.2.2.2.2.2⟩

end Library.Numerics.Interval.Jets
