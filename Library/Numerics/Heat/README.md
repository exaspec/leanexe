# Stability certificates for the heat equation

This family proves a stability theorem for the heat equation with Dirichlet data by the weak maximum principle, and it compiles a checker that bounds the residual and the boundary discrepancies of a polynomial candidate with outward-rounded interval arithmetic and combines them into a bound on the error against every classical solution.  The checker uses the outward-rounded operations of [the interval library](../Interval/README.md), and its proof uses the Horner partial sums of [the polynomial family](../Polynomial/README.md).

## Problem and scope

A small residual of a predicted field does not by itself bound its distance from the exact solution, and a stability estimate combines certified bounds on the residual, the boundary mismatch, and the initial mismatch through constants that depend on the equation and the domain.  [The Poisson family](../Poisson/README.md) derives such an estimate in one dimension from a quadratic barrier and the maximum principle, with the residual constant `L²/8`, [the Helmholtz family](../Helmholtz/README.md) derives one for periodic data from a Green's function, and [the Burgers family](../Burgers/README.md) and [the Kuramoto–Sivashinsky family](../KuramotoSivashinsky/README.md) derive energy estimates whose constants grow exponentially in time.  This family derives a heat-equation estimate from the barrier argument of the Poisson estimate with the barriers `t` and `x(L - x)/(2κ)`, and the parabolic maximum principle gives it the residual constant `min(T, L²/(8κ))`, which grows linearly in the horizon up to the elliptic constant `L²/(8κ)`, with no exponential factor.

The setting is the rectangle `[0, L] × [0, T]` with `L > 0`, `T > 0`, and a diffusivity `κ > 0`, the equation `u_t - κ u_xx = f` in the open rectangle `(0, L) × (0, T)`, and `u = g` on the parabolic boundary: the bottom `t = 0, 0 ≤ x ≤ L` and the sides `x = 0` and `x = L, 0 ≤ t ≤ T`.  A classical solution (`IsHeatSolution`) is continuous on the closed rectangle and has, at every point of the open rectangle, a derivative in `t`, a derivative in `x`, and a derivative in `x` of that derivative, with the equation holding at each such point.  The derivative orders are therefore one in `t` and two in `x`; the time regularity is one derivative in `t` inside the rectangle and continuity up to `t = 0` and `t = T`; the norm is the maximum over the closed rectangle.  No continuity of the derivatives is assumed, so the class contains the classical `C^{2,1}` solutions.

The statements distinguish four objects.  The exact solution `u` is any classical solution of the problem; the theorems quantify over it and do not assert its existence.  The candidate `v` is the polynomial whose coefficients are the real values of binary64 words, as are the source `f` and the data `g`.  The checker computes binary64 bounds with the outward rounding of [the interval library](../Interval/README.md), and the compiled module is the verified compiler's WebAssembly with its translation to C.  The residual bound and the solution-error bound are separate fields of the result and separate clauses of the specification.

## Specification and algorithm

[The specification](Spec.lean) states everything against Mathlib.  `bpoly m n c x t` is `Σ_{i<m} Σ_{j<n} c_{ij} xⁱ tʲ` with `c_{ij}` the value of the word `c[i n + j]`, and `residual κ m n v f` is `v_t - κ v_xx - f` with Mathlib's `deriv`.  `Valid` states valid input: finite `κ`, `L`, `T`, and `tol` with `κ`, `L`, and `T` positive, counts `m`, `n`, `nx`, `nt` between 1 and `2^16`, and arrays `v`, `f`, `g` of exactly `m n` finite words.  `Bounds κ L T m n v f g ε δ₀ δ_b B` states the residual bound `|residual| ≤ ε` on the closed rectangle, `|v - g| ≤ δ₀` on the bottom, `|v - g| ≤ δ_b` on both sides, `max(δ₀, δ_b) + ε min(T, L²/(8κ)) ≤ B`, and `|v - u| ≤ B` on the closed rectangle for every classical solution `u`.  `Certifies` gives each status its meaning, as the table states.

| Status | Meaning |
|---|---|
| 0 | Valid input; `resid`, `init`, `side`, `bound` are finite and `Bounds` holds with their values; `bound ≤ tol`. |
| 1 | Exactly the invalid inputs. |
| 2 | As 0, with `tol < bound`: a sound bound that misses the tolerance. |
| 3 | Valid input, with no claim.  The program returns it when an interval operation of a scan or of the final sum is rejected, which the specification does not state. |

[The program](Program.lean) forms the coefficients of the residual, `(j + 1) v_{i,j+1} - κ (i + 2)(i + 1) v_{i+2,j} - f_{ij}`, and of `v - g` as outward-rounded intervals from the coefficients, so that the cancellation between `v_t` and `κ v_xx` happens in the coefficients before any range is enclosed.  Cell `k` of `N` along an axis of length `ℓ` is the hull of the interval enclosures of the grid points `ℓ k / N` and `ℓ (k + 1) / N`, so no fact about the rounding of the grid enters the proofs, and every real point of the axis lies in some cell.  On each cell of the rectangle the residual polynomial is enclosed twice by nested interval Horner, rows in `t` first (`boxI`) and columns in `x` first (`boxC`), and the smaller of the two magnitudes `max(-lo, hi)` enters the running maximum `ε`.  The bottom bound `δ₀` takes `boxI` at the point `t = 0` over the `x` cells, and the side bound `δ_b` takes `boxC` at the points `x = 0` and `x = L` over the `t` cells, which keeps the cancellation between rows at a fixed `x`.  The bound is the upper end of the interval sum `max(δ₀, δ_b) + ε · min(T, hi(L²/(8κ)))`, with `T` in place of the minimum when the interval of `L²/(8κ)` overflows, as it does for a subnormal `κ`, and its comparison with `tol` selects status 0 or 2.  No function allocates, and the generated allocation bound is 0 (`heatCheck_bound`).

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `heatCheck_master` | [`Master.lean`](Master.lean) | The export `heatCheck` of `compiled.module`, called from a ready store on any arguments, returns without a trap and with a room bound of 0 bytes a result that meets `Certifies`. |
| `heatCheck_example` | [`Example.lean`](Example.lean) | The export on the example's arguments returns a result that meets `Certifies` with status 0 and the bound `0.00488281250000012`, `5/1024 + 69 · 2^-59`, of `example_check`. |
| `heatCheck_sound` | [`Proof.lean`](Proof.lean) | `heatCheck` meets `Certifies` for arrays of fewer than `2^64` elements. |
| `heat_stability` | [`Stability.lean`](Stability.lean) | For `κ > 0`, `L > 0`, `T > 0`, a classical solution `u`, and a regular `v` with `\|v_t - κ v_xx - f\| ≤ ε` in the open rectangle, `\|v - g\| ≤ δ₀` on the bottom, and `\|v - g\| ≤ δ_b` on the sides: `\|v - u\| ≤ max(δ₀, δ_b) + ε min(t, x(L - x)/(2κ))` at every point of the closed rectangle. |
| `heat_stability_uniform` | [`Stability.lean`](Stability.lean) | The same with `ε min(T, L²/(8κ))`. |
| `nonneg_of_heat` | [`Stability.lean`](Stability.lean) | The weak maximum principle: a regular `w` with `w_t - κ w_xx ≥ 0` in the open rectangle, `κ ≥ 0`, and `w ≥ 0` on the parabolic boundary is nonnegative on the closed rectangle. |
| `heat_unique` | [`Stability.lean`](Stability.lean) | For `κ > 0`, `L > 0`, and `T > 0`, two classical solutions with the same data agree on the closed rectangle. |
| `deriv2_nonneg_of_min`, `deriv_nonpos_of_min_left` | [`Stability.lean`](Stability.lean) | At a minimum over an open interval the second derivative is nonnegative; at a minimum over earlier times the derivative is not positive. |
| `residual_eq`, `regular_bpoly` | [`Bivariate.lean`](Bivariate.lean) | The residual is the polynomial of the shifted coefficients; the polynomial of an array is regular on every rectangle. |
| `boxI_encloses`, `boxC_encloses`, `residualCoef_encloses` | [`Proof.lean`](Proof.lean) | Both orders of nested interval Horner enclose the polynomial at every point of the box; each coefficient interval encloses the exact coefficient. |
| `valid_iff` | [`Proof.lean`](Proof.lean) | The program's input check is `Valid`. |
| `example_check`, `example_tight`, `example_solution`, `example_error`, `example_true_error` | [`Example.lean`](Example.lean) | The kernel evaluates the checker on a candidate for the known solution `x² + 2t`: status 0 at the tolerance `2^-7` with a bound below `2^-7` on `\|v - u\|` over the unit square, and status 2 at `2^-9`; the true error is `x(1 - x)/256`, at most `2^-10`. |
| `heat_file`, `heat_file_decode` | [`File.lean`](File.lean) | `build/verified/heat.wasm` holds the encoding of `compiled.module` and decodes to it. |

Every theorem of the table depends on `propext`, `Classical.choice`, and `Quot.sound` only.  This family proves the stability theorems, the bivariate calculus, the cell and Horner lemmas, and the checker's proofs.  It imports the interval enclosures (`Interval.encloses_add`, `encloses_mul`, `encloses_div`), the exact conversion `Reductions.Binary64.toFloat_exact`, the Horner partial sums `Polynomial.hseq`, `LeanExe.Dialect.loop_induction`, and the compiler's generated theorems.

The proof of the maximum principle takes no second derivative of a two-variable function at a point.  For `η > 0` and `T' < T`, `w + η t` attains its minimum over the compact `[0, L] × [0, T']` (`IsCompact.exists_isMinOn`).  A negative minimum cannot lie on the parabolic boundary, so it lies at `(x₀, t₀)` with `0 < x₀ < L` and `0 < t₀ < T`; there `w_xx ≥ 0` by `deriv2_nonneg_of_min`, whose proof applies the mean value theorem on the side where a negative second derivative would make the first derivative negative, and `w_t + η ≤ 0` by `deriv_nonpos_of_min_left`, from the slopes on the left.  These contradict `w_t - κ w_xx ≥ 0`, so `w ≥ -η t` below `T` for every `η`, and continuity in `t` gives `w ≥ 0` at `t = T`.  `heat_stability` applies the principle to `max(δ₀, δ_b) + ε ψ ± (v - u)` with the barriers `ψ = t` and `ψ = x(L - x)/(2κ)`, each with `ψ_t - κ ψ_xx = 1` and `ψ ≥ 0`; `ε ≥ 0` follows from the residual bound at an interior point.  The checker's proof composes the interval enclosures through each Horner loop, shows with a discrete intermediate value lemma (`exists_bracket`) that every point of the rectangle, the bottom, and the sides lies in a scanned cell, and proves an invariant of the running maximum (`Good`) for each scan with `loop_induction`.

## Evidence

The modules build with `lake build Library.Numerics.Heat.Master Library.Numerics.Heat.Example`, and the checks are make targets.

```sh
make file-heat cases-heat heat
make native-verified-heat baremetal-verified-heat
```

`make cases-heat` runs 43 cases of [the case inputs](../../../tests/TestSupport/Heat/Cases.lean) in Wasmtime against native Lean, `make native-verified-heat` runs them on the module's translation to C compiled with CompCert 3.18, and `make baremetal-verified-heat` runs them on AArch64 bare metal under QEMU with the stack of each call checked against its static bound.  `make heat` runs [the exact check](../../../tests/heat/check.py) on 168 cases: 29 constructed cases, which hold the families of the case inputs, the two overflows, two inputs for which `L²/(8κ)` overflows, and the truncated series below, 19 invalid inputs, and 120 random polynomials.  It evaluates the input check in Python's `fractions`, and for status 0 and 2 it requires each bound to be at least the exact rational interval evaluation over the exact cells in the program's order, which every outward-rounded enclosure contains, and at least the exact values at sample points; it checks the combination into `bound`, the comparison with `tol`, and `|v - u| ≤ bound` for the known polynomial solutions.  Every case passed.

For the known solutions the table gives the ratio of `bound` to the largest sampled `|v - u|`, which bounds from below the true maximum error, so the ratio bounds the overestimation from above.

| Case | Mesh | `ε` | `δ₀` | `bound` | `\|v - u\|` | Ratio |
|---|---|---|---|---|---|---|
| `x² + 2t` plus `2^-8 x(1-x)`, `κ = L = T = 1` | 1 × 1 | `7.81e-3` | `3.91e-3` | `4.88e-3` | `9.77e-4` | 5.0 |
| same | 4 × 4 | `7.81e-3` | `1.46e-3` | `2.44e-3` | `9.77e-4` | 2.5 |
| same | 64 × 16 | `7.81e-3` | `1.01e-3` | `1.98e-3` | `9.77e-4` | 2.03 |
| `x(1-x)(1+t)` with source, plus `2^-13 t`, `T = 2` | 3 × 3 | `1.22e-4` | 0 | `2.59e-4` | `2.44e-4` | 1.06 |
| `x³ + 6κxt` plus `0.25`, `κ = 0.5`, `L = 2` | 4 × 4 | `2.7e-15` | `0.25` | `0.25` | `0.25` | 1 |
| `2^-12 t x(1-x)`, `κ = 2^-10`, `T = 64` | 4 × 8 | `1.22e-4` | 0 | `7.81e-3` | `3.91e-3` | 2.0 |

For the first candidate the error `2^-8 x(1-x)` is constant in time, its residual is the constant `2^-7`, and the estimate adds `ε min(T, L²/(8κ)) = 2^-10` to the bottom bound `2^-10`, so the factor 2 of the finest mesh is the stability estimate's, and the coarser meshes add the interval overestimation of `δ₀`.  The last row is a long horizon with a small diffusivity: the residual stays below `9.2e-5` while the error grows to `3.9e-3`, and the residual constant is `min(64, 128) = 64`.  With `tol = 4e-3` the checker returns status 2 and the bound `7.8e-3`, although the true error lies below the tolerance; the factor 2 combines the estimate's 1.5, for the largest residual over the horizon, with the residual bound's 1.33.  The exact candidate `x³ + 6κxt` and the solution with a source give residual bounds of order `10^-15`, the rounding of the coefficients.

A residual that vanishes at the grid points `0`, `1/2`, and `1` of a two-cell mesh, `x(2x - 1)(x - 1)/64`, gets `ε = 1.6e-2` on two cells and `2.8e-3` on sixteen, against a sampled maximum of `1.5e-3`, so the cell enclosures give a positive bound where samples at the grid points would give 0.

The truncated series is a candidate without a closed-form solution.  For `u_t = u_xx` with `u = x(1 - x)` at `t = 0` and `u = 0` on the sides, the candidate keeps the modes up to 1 or 3 of the sine series, with each factor replaced by its Taylor polynomial about `x = 1/2` and `t = T/2` and expanded in monomials, on `T = 0.05`.  The reference error comes from the series summed to 2000 terms in binary64, an estimate and no enclosure; the theorem gives the bound for the classical solution, whose existence the family does not prove.

| Candidate | Degrees | Mesh | `ε` | `δ₀` | `bound` | `\|v - u\|` estimate | Status at `tol` |
|---|---|---|---|---|---|---|---|
| Mode 1 | 12 × 10 | 16 × 4 | `1.5e-2` | `7.3e-2` | `7.4e-2` | `1.06e-2` | 2 at `2e-2` |
| Mode 1 | 12 × 10 | 64 × 4 | `4.0e-3` | `2.4e-2` | `2.5e-2` | `1.06e-2` | 2 at `2e-2` |
| Mode 1 | 12 × 10 | 256 × 4 | `1.0e-3` | `1.39e-2` | `1.40e-2` | `1.06e-2` | 0 at `2e-2` |
| Modes 1 and 3 | 20 × 14 | 256 × 4 | `2.9e3` | `0.20` | `1.4e2` | `3.0e-3` | 2 at `1e-2` |

The sampled residual of the one-mode candidate is about `1.2e-6`, and its bound shrinks only in proportion to the cell width.  The expansion in monomials gives large coefficients of alternating sign for a polynomial whose values stay below 1 in magnitude, and interval Horner over a cell of width `h` adds about `h Σ i |cᵢ| |x|^(i-1)` where the polynomial varies by `h |p'(x)|`.  On 256 cells the one-mode candidate is certified within a factor 1.31 of the estimated error, while the three-mode candidate stays at bounds above `10²` that no useful tolerance accepts.  The side bound, evaluated by columns at `x = 0` and `x = L`, is `1.6e-9` for the one-mode candidate and `2.0e-8` for the three-mode candidate.

## Limits and follow-on

The theorems state soundness and acceptance on one input only: a checker that returned status 3 on every other valid input would meet `Certifies`, and `heatCheck_example` with the cases shows status 0.  They bound `bound` from below by its components and not from above, and they bound no width, so only the tests show the overestimation above.  A negative `tol` is valid input that no bound meets, so it gives status 2.  The enclosures depend on the monomial basis, and a high-degree candidate needs cells fine enough that `h Σ i |cᵢ|` falls below the tolerance; a Taylor shift of the polynomial to each cell's corner, or a Bernstein form, would replace that term by the variation over the cell.  The setting is one space dimension with Dirichlet data given by a polynomial on the parabolic boundary; periodic conditions, Neumann conditions, energy (`L²`) estimates, and data that are not polynomials are outside it.  The theorems quantify over classical solutions and prove uniqueness (`heat_unique`) but not existence, which `example_solution` supplies for its polynomial data only.  The estimate takes the maximum of the boundary and initial bounds, each with the constant 1, rather than their sum, and with the residual constant `min(T, L²/(8κ))` its bound exceeds the examples' errors by a factor of about 2.  A solution-error bound for a candidate that is not a polynomial would need a polynomial or otherwise enclosed representation of the candidate over the rectangle.

## References

- [Ryan Hsiang, Robert Joseph George, and Anima Anandkumar, Function-Space Certification for Neural Operators, arXiv:2611.09038v1, 6 November 2026, Section 2.6 and Appendix G](https://arxiv.org/abs/2611.09038v1)
