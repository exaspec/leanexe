# A maximum-principle bound for rectangular Poisson problems

## Problem and scope

This family proves a bound on the error of a predicted solution of the Poisson equation on a rectangle by its residual and its boundary error.  The problem is `-u_xx - u_yy = a` in the open rectangle `(0, Lx) × (0, Ly)` with `u = g` on its boundary.  A candidate `v` whose residual `-Δv - a` stays within `ε` in the open rectangle and whose values lie within `δ` of `g` on the whole boundary satisfies `|v - u| ≤ δ + min(Lx, Ly)² ε / 8` at every point of the closed rectangle.  The one-dimensional bound of [the Poisson family](../README.md) is the case of an interval.

Every statement concerns the exact real problem and arbitrary functions of two variables with the stated regularity and involves no program.  [A checker of bivariate polynomial candidates](Checker/README.md) has its own README.  The modules are registered in [the library's root](../../../../Library.lean), so that the build checks every theorem.

## Specification and proof

Functions of two variables are curried, `u x y`.  [The stability module](Stability.lean) states regularity through the sections of a function.  `Regular2 Lx Ly u` holds when `u` is continuous on the closed rectangle and, for each line through the open rectangle, the sections `x ↦ u x y` and `y ↦ u x y` are differentiable on the open interval with derivatives that are themselves differentiable there.  `laplacian u x y` is the sum of the two sections' second derivatives, written with Mathlib's `deriv`.  This regularity is weaker than continuous second partial derivatives: it requires neither mixed derivatives nor joint differentiability, and it is all the maximum principle below uses.  `OnBoundary Lx Ly x y` is `x = 0 ∨ x = Lx ∨ y = 0 ∨ y = Ly`, which includes the four edges with their corners, and `Solves2 Lx Ly a g u` adds the equation in the open rectangle and `u = g` at every boundary point of the closed rectangle.  The forcing `a` and the boundary data `g` are arbitrary functions.

The maximum principle, `nonneg_of_laplacian_nonpos`, states that a function continuous on the closed rectangle, with sectional derivatives in the open rectangle and Laplacian at most 0 there, that is nonnegative on the boundary is nonnegative everywhere.  The proof perturbs the function to `w - η (x² + y²)` for `η > 0`, whose Laplacian is at most `-4η`.  The perturbed function attains its minimum on the compact closed rectangle.  At an interior minimum each section has a local minimum, where its second derivative is nonnegative: were it negative, Mathlib's `isLocalMax_of_deriv_deriv_neg` would make the point also a local maximum, the section would be constant near it, and its second derivative would be 0 (`deriv2_nonneg_of_isLocalMin`).  The sum of the two second derivatives would then be nonnegative, against `-4η`.  The minimum therefore lies on the boundary, which gives `w ≥ -η (Lx² + Ly²)` for every `η > 0`, and so `w ≥ 0`.

For `σ = ±1` the function `δ + ε x (Lx - x)/2 + σ (v - u)` has Laplacian `-ε - σ r ≤ 0`, where `r = -Δv - a`, and is nonnegative on the boundary for `ε ≥ 0`, so the maximum principle bounds `|v - u|` by `δ + ε x (Lx - x)/2` (`poisson2_barrier_x`).  Exchanging the coordinates (`swap`, `Solves2.swap`) gives the same bound with `y (Ly - y)/2`, and `poisson2_barrier` states the smaller of the two.  The barrier along the shorter side alone gives the constant `min(Lx, Ly)²/8`.  Both bounds hold at every point, and their minimum is the sharper statement.  Since `x (Lx - x)/2 ≤ Lx²/8` and `y (Ly - y)/2 ≤ Ly²/8`, `poisson2_stability` gives the bound `δ + min(Lx, Ly)² ε / 8`.  The residual hypothesis forces `ε ≥ 0` when the open rectangle is not empty, and a degenerate rectangle has only boundary points, so no theorem assumes `Lx > 0`, `Ly > 0`, `ε ≥ 0`, or `δ ≥ 0`.

For a polynomial forcing, a particular polynomial solution of `-Δu = a` exists, but the harmonic function that corrects its boundary values to `g` is in general not a polynomial, so this family proves no general existence theorem.  The bound holds for every solution, and the statements are conditional on one; `poisson2_unique` makes a solution unique on the closed rectangle, and the example below supplies one.

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `poisson2_stability` | [`Stability.lean`](Stability.lean) | If `Solves2 Lx Ly a g u`, `Regular2 Lx Ly v`, `\|-Δv - a\| ≤ ε` in `(0, Lx) × (0, Ly)`, and `\|v - g\| ≤ δ` at every boundary point, then `\|v - u\| ≤ δ + min(Lx, Ly)²/8 · ε` at every point of `[0, Lx] × [0, Ly]`. |
| `poisson2_barrier` | [`Stability.lean`](Stability.lean) | Under the same hypotheses, `\|v - u\| ≤ δ + ε min(x (Lx - x)/2, y (Ly - y)/2)`. |
| `poisson2_unique` | [`Stability.lean`](Stability.lean) | Two solutions of the same problem agree on the closed rectangle. |
| `nonneg_of_laplacian_nonpos` | [`Stability.lean`](Stability.lean) | The maximum principle for sectional derivatives. |
| `deriv2_nonneg_of_isLocalMin` | [`Stability.lean`](Stability.lean) | At a local minimum of a function continuous there, `deriv (deriv f) ≥ 0`. |
| `example2_solves` | [`Example.lean`](Example.lean) | `x (1 - x) y (1 - y)` solves `-Δu = 2 [x (1 - x) + y (1 - y)]` on the unit square with zero boundary values. |
| `example2_candidate` | [`Example.lean`](Example.lean) | For every real `q`, `(1 + q) x (1 - x) y (1 - y)` is regular, has residual at most `\|q\|` and boundary values 0, lies within `\|q\|/8` of the solution, and its error at the center is `\|q\|/16`. |
| `example2_shifted` | [`Example.lean`](Example.lean) | For every real `c`, `x (1 - x) y (1 - y) + c` has residual 0 and boundary error `\|c\|`, and its error equals the bound `\|c\|` at every point. |

The supporting theorems are `Regular2.hasDerivAt_x` and its three siblings, which turn the clauses of `Regular2` into derivatives; `deriv2_sub_sq`, the second derivative of a section minus `η (s² + k)`; `laplacian_swap`, `onBoundary_swap`, `Regular2.swap`, and `Solves2.swap` for the exchange of the coordinates; `regular2_mul`, the regularity and Laplacian of a product `f(x) g(y)`; `regular2_add_const`; and `bump_regular`.  The barrier derivatives `hasDerivAt_barrier` and `hasDerivAt_barrier_deriv` come from the one-dimensional family.  Every theorem of the table reports only `propext`, `Classical.choice`, and `Quot.sound` under `#print axioms`.

## Evidence

`example2_solves` exhibits the solution `u = x (1 - x) y (1 - y)` of the unit-square example, and `example2_candidate` applies `poisson2_stability` to the candidates `(1 + q) u`: the residual is `q · 2 [x (1 - x) + y (1 - y)]`, whose forcing factor lies in `[0, 1]` on the square, so `ε = |q|`, the boundary error is 0, and the bound is `|q|/8`.  The error at the center is `|q|/16`, half the bound.  `example2_shifted` tests the boundary term: `u + c` has residual 0 and boundary error `|c|`, and its error equals the bound `|c|` at every point, so the coefficient 1 of `δ` cannot be lowered.  For the residual term this family states no attainment theorem: the barrier `x (1 - x)/2` is not 0 on the edges `y = 0` and `y = 1`, so the one-dimensional witness does not apply, and no theorem of this family states whether `min(Lx, Ly)²/8` can be lowered for a finite rectangle.

The checks ran with Lean v4.36.0 and Mathlib `fc4f59e57`.  `lake build Library.Numerics.Poisson.Rectangle.Example`, which builds the stability module, completed without warnings.

## Limits and follow-on

The theorem needs the two sections of the candidate and of the solution to be twice differentiable on every line through the open rectangle, and the residual bound at every point of the open rectangle.  Candidates with kinks, weak solutions, and other domains are outside it, and so are an `L²` bound on the error and other equations.  The bound uses the barrier of a strip, which depends on one coordinate only; a sharper constant for a given rectangle would need the torsion function of that rectangle.  [The checker](Checker/README.md) encloses the residual of a bivariate polynomial candidate on boxes and its boundary error on edge cells and applies `poisson2_stability`.

## References

- [Ryan Hsiang, Robert Joseph George, and Anima Anandkumar, Function-Space Certification for Neural Operators, arXiv:2611.09038v1, 6 November 2026, Appendix G.1, equation (55)](https://arxiv.org/abs/2611.09038v1)
