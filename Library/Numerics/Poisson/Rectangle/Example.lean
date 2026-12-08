module

public import Library.Numerics.Poisson.Rectangle.Stability

@[expose] public section

/-!
An example on the unit square.  `regular2_mul` gives the regularity and the
Laplacian `f'' g + f g''` of a product `f(x) g(y)` of functions with derivatives everywhere.
`example2_solves` states that `u = x (1 - x) y (1 - y)` solves `-Δu = 2 [x (1 - x) + y (1 - y)]` with
zero boundary values, and `example2_shifted` that `u + c` has residual 0, boundary error `|c|`, and
error `|c|` everywhere, the bound with `δ = |c|` and `ε = 0`.  `example2_candidate` states that the candidate `(1 + q) u` meets the hypotheses
of `poisson2_stability` with `ε = |q|` and `δ = 0`, since the forcing lies in `[0, 1]`, and that its
error at the center is `|q| / 16`, half of the bound `|q| / 8`.
-/

namespace Library.Numerics.Poisson.Rectangle

open Set

/-- A product `f(x) g(y)` of functions with first and second derivatives everywhere is regular on
every rectangle, with Laplacian `f''(x) g(y) + f(x) g''(y)`. -/
theorem regular2_mul {f f' f'' g g' g'' : ℝ → ℝ} (hf1 : ∀ x, HasDerivAt f (f' x) x)
    (hf2 : ∀ x, HasDerivAt f' (f'' x) x) (hg1 : ∀ y, HasDerivAt g (g' y) y)
    (hg2 : ∀ y, HasDerivAt g' (g'' y) y) (Lx Ly : ℝ) :
    Regular2 Lx Ly (fun x y => f x * g y) ∧
      ∀ x y, laplacian (fun x y => f x * g y) x y = f'' x * g y + f x * g'' y := by
  have sx1 : ∀ y x, HasDerivAt (fun s => f s * g y) (f' x * g y) x :=
    fun y x => (hf1 x).mul_const (g y)
  have sx2 : ∀ y x, HasDerivAt (fun s => f' s * g y) (f'' x * g y) x :=
    fun y x => (hf2 x).mul_const (g y)
  have sy1 : ∀ x y, HasDerivAt (fun t => f x * g t) (f x * g' y) y :=
    fun x y => (hg1 y).const_mul (f x)
  have sy2 : ∀ x y, HasDerivAt (fun t => f x * g' t) (f x * g'' y) y :=
    fun x y => (hg2 y).const_mul (f x)
  have dx : ∀ y, deriv (fun s => f s * g y) = fun s => f' s * g y :=
    fun y => funext fun s => (sx1 y s).deriv
  have dy : ∀ x, deriv (fun t => f x * g t) = fun t => f x * g' t :=
    fun x => funext fun t => (sy1 x t).deriv
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf1 x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.2 fun y => (hg1 y).continuousAt
  refine ⟨⟨?_, fun y _ x _ => (sx1 y x).differentiableAt.differentiableWithinAt,
    fun y _ x _ => by rw [dx]; exact (sx2 y x).differentiableAt.differentiableWithinAt,
    fun x _ y _ => (sy1 x y).differentiableAt.differentiableWithinAt,
    fun x _ y _ => by rw [dy]; exact (sy2 x y).differentiableAt.differentiableWithinAt⟩, ?_⟩
  · exact ((cf.comp continuous_fst).mul (cg.comp continuous_snd)).continuousOn
  · intro x y
    unfold laplacian
    rw [dx, dy, (sx2 y x).deriv, (sy2 x y).deriv]

theorem hasDerivAt_bump (x : ℝ) : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * x) x := by
  have h := (hasDerivAt_id' x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))
  convert h using 1
  simp only [Pi.sub_apply]
  ring

theorem hasDerivAt_bump' (x : ℝ) : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)
  convert h using 1
  ring

/-- The bump `x (1 - x) y (1 - y)` is regular on the unit square, with Laplacian
`-2 [x (1 - x) + y (1 - y)]`. -/
theorem bump_regular :
    Regular2 1 1 (fun x y => x * (1 - x) * (y * (1 - y))) ∧
      ∀ x y, laplacian (fun x y => x * (1 - x) * (y * (1 - y))) x y =
        -(2 * (x * (1 - x) + y * (1 - y))) := by
  obtain ⟨hr, hl⟩ := regular2_mul hasDerivAt_bump hasDerivAt_bump' hasDerivAt_bump
    hasDerivAt_bump' 1 1
  exact ⟨hr, fun x y => by rw [hl]; ring⟩

/-- `x (1 - x) y (1 - y)` solves `-Δu = 2 [x (1 - x) + y (1 - y)]` on the unit square with zero
boundary values. -/
theorem example2_solves :
    Solves2 1 1 (fun x y => 2 * (x * (1 - x) + y * (1 - y))) (fun _ _ => 0)
      (fun x y => x * (1 - x) * (y * (1 - y))) := by
  obtain ⟨hr, hl⟩ := bump_regular
  refine ⟨hr, fun x _ y _ => by rw [hl]; ring, fun x _ y _ hb => ?_⟩
  rcases hb with h | h | h | h <;> subst h <;> ring

/-- The candidate `(1 + q) x (1 - x) y (1 - y)` is regular, has residual at most `|q|` in the open
unit square and boundary values 0, lies within `0 + min(1, 1)² / 8 · |q|` of the solution of
`example2_solves` on the closed square, and its error at the center is `|q| / 16`. -/
theorem example2_candidate (q : ℝ) :
    Regular2 1 1 (fun x y => (1 + q) * (x * (1 - x) * (y * (1 - y)))) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
        |-laplacian (fun x y => (1 + q) * (x * (1 - x) * (y * (1 - y)))) x y -
          2 * (x * (1 - x) + y * (1 - y))| ≤ |q|) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, OnBoundary 1 1 x y →
        (1 + q) * (x * (1 - x) * (y * (1 - y))) = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |(1 + q) * (x * (1 - x) * (y * (1 - y))) - x * (1 - x) * (y * (1 - y))| ≤
          0 + min 1 1 ^ 2 / 8 * |q|) ∧
      |(1 + q) * (1 / 2 * (1 - 1 / 2) * (1 / 2 * (1 - 1 / 2))) -
        1 / 2 * (1 - 1 / 2) * (1 / 2 * (1 - 1 / 2))| = |q| / 16 := by
  obtain ⟨hr, hl⟩ := regular2_mul (f := fun s => (1 + q) * (s * (1 - s)))
    (f' := fun s => (1 + q) * (1 - 2 * s)) (f'' := fun _ => (1 + q) * (-2))
    (fun x => (hasDerivAt_bump x).const_mul (1 + q)) (fun x => (hasDerivAt_bump' x).const_mul (1 + q))
    hasDerivAt_bump hasDerivAt_bump' 1 1
  have hfun : (fun x y => (1 + q) * (x * (1 - x) * (y * (1 - y)))) =
      fun x y => (1 + q) * (x * (1 - x)) * (y * (1 - y)) := by
    funext x y; ring
  have hres : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      |-laplacian (fun x y => (1 + q) * (x * (1 - x) * (y * (1 - y)))) x y -
        2 * (x * (1 - x) + y * (1 - y))| ≤ |q| := by
    intro x hx y hy
    rw [hfun, hl]
    have e : -((1 + q) * -2 * (y * (1 - y)) + (1 + q) * (x * (1 - x)) * -2) -
        2 * (x * (1 - x) + y * (1 - y)) = q * (2 * (x * (1 - x) + y * (1 - y))) := by ring
    rw [e, abs_mul]
    have h0 : 0 ≤ 2 * (x * (1 - x) + y * (1 - y)) := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h1 : 2 * (x * (1 - x) + y * (1 - y)) ≤ 1 := by
      nlinarith [sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 1)]
    rw [abs_of_nonneg h0]
    nlinarith [abs_nonneg q]
  have hreg : Regular2 1 1 (fun x y => (1 + q) * (x * (1 - x) * (y * (1 - y)))) := hfun ▸ hr
  refine ⟨hreg, hres, fun x _ y _ hb => ?_, ?_, ?_⟩
  · rcases hb with h | h | h | h <;> subst h <;> ring
  · exact poisson2_stability example2_solves hreg hres
      (fun x _ y _ hb => by
        rcases hb with h | h | h | h <;> subst h <;> simp)
  · rw [show (1 + q) * (1 / 2 * (1 - 1 / 2) * (1 / 2 * (1 - 1 / 2))) -
      1 / 2 * (1 - 1 / 2) * (1 / 2 * (1 - 1 / 2)) = q / 16 by ring, abs_div]
    norm_num

theorem regular2_add_const {Lx Ly : ℝ} {u : ℝ → ℝ → ℝ} (h : Regular2 Lx Ly u) (c : ℝ) :
    Regular2 Lx Ly (fun x y => u x y + c) ∧
      ∀ x y, laplacian (fun x y => u x y + c) x y = laplacian u x y := by
  have ex : ∀ y, (deriv fun s => u s y + c) = deriv fun s => u s y :=
    fun y => funext fun s => deriv_add_const c
  have ey : ∀ x, (deriv fun t => u x t + c) = deriv fun t => u x t :=
    fun x => funext fun t => deriv_add_const c
  refine ⟨⟨h.continuousOn.add continuousOn_const, fun y hy => (h.dx y hy).add_const c,
    fun y hy => by rw [ex]; exact h.dxx y hy, fun x hx => (h.dy x hx).add_const c,
    fun x hx => by rw [ey]; exact h.dyy x hx⟩, fun x y => ?_⟩
  unfold laplacian
  rw [ex, ey]

/-- The shifted candidate `u + c` for the solution of `example2_solves` has residual 0 and boundary
error `|c|`, and its error equals the bound `|c| + min(1, 1)² / 8 · 0` of `poisson2_stability`
with `δ = |c|` and `ε = 0` at every point of the closed square. -/
theorem example2_shifted (c : ℝ) :
    Regular2 1 1 (fun x y => x * (1 - x) * (y * (1 - y)) + c) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
        |-laplacian (fun x y => x * (1 - x) * (y * (1 - y)) + c) x y -
          2 * (x * (1 - x) + y * (1 - y))| = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, OnBoundary 1 1 x y →
        |x * (1 - x) * (y * (1 - y)) + c - 0| = |c|) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |(x * (1 - x) * (y * (1 - y)) + c) - x * (1 - x) * (y * (1 - y))| =
          |c| + min 1 1 ^ 2 / 8 * 0 := by
  obtain ⟨hr, hl⟩ := bump_regular
  obtain ⟨hr', hl'⟩ := regular2_add_const hr c
  refine ⟨hr', fun x _ y _ => by rw [hl', hl]; ring_nf; simp, fun x _ y _ hb => ?_,
    fun x _ y _ => by ring_nf⟩
  rcases hb with h | h | h | h <;> subst h <;> ring_nf

end Library.Numerics.Poisson.Rectangle
