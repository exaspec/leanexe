module

public import Library.Numerics.Poisson.Stability

@[expose] public section

/-!
Solutions and candidates that make the hypotheses of `poisson_stability` hold and its bound an
equality.  `example_solves` states that `x (1 - x)` solves `-u'' = 2` on `(0, 1)` with zero boundary
values.  The candidate `x (1 - x) + q x (1 - x)` has residual `2 q`, of magnitude `2 |q|`, and no
boundary error, and `example_attained` states that
`poisson_stability` applies to it with `ε = 2 |q|` and `δ = 0` and that its error at `1/2` equals
the bound `|q| / 4`.  `example_shifted` states that the candidate `x (1 - x) + c` has residual 0,
boundary errors `|c|`, and error `|c|` everywhere, the bound with `δ = |c|` and `ε = 0`.
`poisson_stability_sharp` states that the bound is attained for every `L ≥ 0`, `ε ≥ 0`, and
`δ ≥ 0`, with `u = 0`, `a = 0`, zero boundary values, and the candidate `δ + ε x (L - x) / 2`, so
that no smaller multiple of `ε` or of `δ` bounds the error.
-/

namespace Library.Numerics.Poisson

open Set

theorem hasDerivAt_quadratic (c₀ c₁ c₂ y : ℝ) :
    HasDerivAt (fun x => c₀ + c₁ * x + c₂ * (x * x)) (c₁ + 2 * c₂ * y) y := by
  have h := ((hasDerivAt_const y c₀).add ((hasDerivAt_id' y).const_mul c₁)).add
    (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_mul c₂)
  convert h using 1
  ring

theorem hasDerivAt_affine (c₀ c₁ y : ℝ) : HasDerivAt (fun x => c₀ + c₁ * x) c₁ y := by
  have h := (hasDerivAt_const y c₀).add ((hasDerivAt_id' y).const_mul c₁)
  convert h using 1
  ring

/-- A quadratic `c₀ + c₁ x + c₂ x²` is regular on every `[0, L]` and has second derivative
`2 c₂`. -/
theorem quadratic_regular (L c₀ c₁ c₂ : ℝ) :
    Regular L (fun x => c₀ + c₁ * x + c₂ * (x * x)) ∧
      ∀ x, deriv (deriv (fun x => c₀ + c₁ * x + c₂ * (x * x))) x = 2 * c₂ := by
  have h₁ := hasDerivAt_quadratic c₀ c₁ c₂
  have h₂ : ∀ y, HasDerivAt (fun x => c₁ + 2 * c₂ * x) (2 * c₂) y := hasDerivAt_affine c₁ (2 * c₂)
  exact ⟨Regular.of_hasDerivAt h₁ h₂, deriv_deriv_of_hasDerivAt h₁ h₂⟩

/-- `x (1 - x)` solves `-u'' = 2` on `(0, 1)` with `u 0 = 0` and `u 1 = 0`. -/
theorem example_solves : Solves 1 (fun _ => 2) 0 0 (fun x => x * (1 - x)) := by
  have hf : (fun x : ℝ => x * (1 - x)) = fun x => 0 + 1 * x + (-1) * (x * x) := by
    funext x
    ring
  obtain ⟨hr, hd⟩ := quadratic_regular 1 0 1 (-1)
  rw [hf]
  exact ⟨hr, fun x _ => by rw [hd]; norm_num, by norm_num, by norm_num⟩

/-- The candidate `v = u + q x (1 - x)` meets the hypotheses of `poisson_stability` for the
solution of `example_solves` with `ε = 2 |q|` and `δ = 0`, and its error at `1/2` equals the bound
`0 + 1² / 8 · 2 |q| = |q| / 4`. -/
theorem example_attained (q : ℝ) :
    Regular 1 (fun x => x * (1 - x) + q * (x * (1 - x))) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        |-deriv (deriv (fun x => x * (1 - x) + q * (x * (1 - x)))) x - 2| = 2 * |q|) ∧
      (fun x => x * (1 - x) + q * (x * (1 - x))) 0 = 0 ∧
      (fun x => x * (1 - x) + q * (x * (1 - x))) 1 = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |(x * (1 - x) + q * (x * (1 - x))) - x * (1 - x)| ≤
        0 + 1 ^ 2 / 8 * (2 * |q|)) ∧
      |((1 / 2) * (1 - 1 / 2) + q * ((1 / 2) * (1 - 1 / 2))) - (1 / 2) * (1 - 1 / 2)| =
        0 + 1 ^ 2 / 8 * (2 * |q|) := by
  have hf : (fun x : ℝ => x * (1 - x) + q * (x * (1 - x))) =
      fun x => 0 + (1 + q) * x + (-(1 + q)) * (x * x) := by
    funext x
    ring
  obtain ⟨hr, hd⟩ := quadratic_regular 1 0 (1 + q) (-(1 + q))
  have hreg : Regular 1 (fun x : ℝ => x * (1 - x) + q * (x * (1 - x))) := hf ▸ hr
  have hres : ∀ x ∈ Ioo (0 : ℝ) 1,
      |-deriv (deriv (fun x => x * (1 - x) + q * (x * (1 - x)))) x - 2| = 2 * |q| := by
    intro x _
    rw [hf, hd, show -(2 * -(1 + q)) - 2 = 2 * q by ring, abs_mul]
    norm_num
  refine ⟨hreg, hres, by norm_num, by norm_num, ?_, ?_⟩
  · exact poisson_stability example_solves hreg (fun x hx => (hres x hx).le) (by norm_num)
      (by norm_num)
  · rw [show (1 / 2 : ℝ) * (1 - 1 / 2) + q * ((1 / 2) * (1 - 1 / 2)) - (1 / 2) * (1 - 1 / 2) =
      q / 4 by ring, abs_div]
    norm_num
    ring

/-- The shifted candidate `v = u + c` for the solution of `example_solves` has residual 0 and
boundary errors `|c|`, and its error equals the bound `|c| + 1² / 8 · 0` of `poisson_stability`
with `δ = |c|` and `ε = 0` at every point of `[0, 1]`. -/
theorem example_shifted (c : ℝ) :
    Regular 1 (fun x => x * (1 - x) + c) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, |-deriv (deriv (fun x => x * (1 - x) + c)) x - 2| = 0) ∧
      |(fun x => x * (1 - x) + c) 0 - 0| = |c| ∧ |(fun x => x * (1 - x) + c) 1 - 0| = |c| ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |(x * (1 - x) + c) - x * (1 - x)| = |c| + 1 ^ 2 / 8 * 0 := by
  have hf : (fun x : ℝ => x * (1 - x) + c) = fun x => c + 1 * x + (-1) * (x * x) := by
    funext x
    ring
  obtain ⟨hr, hd⟩ := quadratic_regular 1 c 1 (-1)
  refine ⟨hf ▸ hr, fun x _ => by rw [hf, hd]; norm_num, by norm_num, by norm_num, ?_⟩
  intro x _
  rw [add_sub_cancel_left]
  ring

/-- The bound of `poisson_stability` is attained for every `L ≥ 0`, `ε ≥ 0`, and `δ ≥ 0`: the
solution `u = 0` of `-u'' = 0` with zero boundary values and the candidate
`v x = δ + ε x (L - x) / 2` meet its hypotheses, and `|v (L/2) - u (L/2)| = δ + L² ε / 8`. -/
theorem poisson_stability_sharp {L ε δ : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ∃ (a u v : ℝ → ℝ) (g₀ g₁ : ℝ), Solves L a g₀ g₁ u ∧ Regular L v ∧
      (∀ x ∈ Ioo 0 L, |-deriv (deriv v) x - a x| ≤ ε) ∧ |v 0 - g₀| ≤ δ ∧ |v L - g₁| ≤ δ ∧
      L / 2 ∈ Icc 0 L ∧ |v (L / 2) - u (L / 2)| = δ + L ^ 2 / 8 * ε := by
  have hv : (fun x : ℝ => δ + ε * (x * (L - x) / 2)) =
      fun x => δ + (ε * L / 2) * x + (-(ε / 2)) * (x * x) := by
    funext x
    ring
  have hu : (fun _ : ℝ => (0 : ℝ)) = fun x => 0 + 0 * x + 0 * (x * x) := by
    funext x
    ring
  obtain ⟨hvr, hvd⟩ := quadratic_regular L δ (ε * L / 2) (-(ε / 2))
  obtain ⟨hur, hud⟩ := quadratic_regular L 0 0 0
  refine ⟨fun _ => 0, fun _ => 0, fun x => δ + ε * (x * (L - x) / 2), 0, 0,
    ⟨hu ▸ hur, fun x _ => by rw [hu, hud]; ring, rfl, rfl⟩, hv ▸ hvr, ?_, ?_, ?_,
    ⟨by linarith, by linarith⟩, ?_⟩
  · intro x _
    rw [hv, hvd, show -(2 * -(ε / 2)) - 0 = ε by ring, abs_of_nonneg hε]
  · simp [abs_of_nonneg hδ]
  · simp [abs_of_nonneg hδ]
  · rw [show δ + ε * (L / 2 * (L - L / 2) / 2) - 0 = δ + L ^ 2 / 8 * ε by ring]
    exact abs_of_nonneg (by positivity)

end Library.Numerics.Poisson
