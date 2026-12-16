# Energy certificates for the viscous Burgers equation

This family proves an energy estimate for the viscous Burgers equation with periodic data, and it compiles a checker that bounds the residual, the slope, and the initial error of a trigonometric candidate with outward-rounded interval arithmetic and chains them over slabs of times into a bound on the error in the `L²` norm against every classical solution.  The checker uses the cells of [the heat family](../Heat/README.md) and the outward-rounded operations and enclosures of `sin`, `cos`, and `exp` of [the interval library](../Interval/README.md).

## Problem and scope

An energy estimate bounds the error of a predicted field for the viscous Burgers equation with period `L`.  Writing the error `e = v - u` against the solution `u`, the estimate multiplies the error's equation by `e` and integrates over a period, where the terms `∫ e² e_x` and the boundary terms vanish.  With the residual `r = v_t + v v_x - ν v_xx - f` the error satisfies `e_t = r - v e_x - v_x e + e e_x + ν e_xx`, and the resulting identity, `energy_identity`, states `∫₀ᴸ 2 e e_t = ∫₀ᴸ (2 e r - v_x e² - 2ν e_x²)`, so `d‖e‖²/dt` is the sum of the residual term, the transport term `-∫ v_x e²`, and the viscous dissipation `-2ν ∫ e_x²`.  A Galerkin eigenvalue estimate keeps the viscosity in the growth rate, which this family's rate drops, and a recursion over slabs of times derives from the growth bound a bound on the error over `[0, T]`.  The estimate needs bounds on the candidate alone: the cubic term in `e` integrates to zero, so no bound on the unknown solution enters.  This family proves an estimate of that form and a checker that supplies its hypotheses.

The setting is the equation `u_t + u u_x - ν u_xx = f` on `ℝ × (0, T)` with `ν > 0`, `L > 0`, and `T > 0`, `u` of period `L` in `x`, and `u(x, 0) = u0(x)`.  A classical solution (`IsBurgersSolution`) is continuous on `ℝ × [0, T]`, has derivatives `u_t`, `u_x`, `u_xx` that are continuous on `ℝ × (0, T)` (`Smooth`), has period `L` at every time of `[0, T]`, and satisfies the equation at every point of `ℝ × (0, T)` and the initial condition at every `x`.  The derivative orders are one in `t` and two in `x`; the time regularity is `C¹` inside `(0, T)` with continuity up to `t = 0` and `t = T`; the norm is `‖w(t)‖ = (∫₀ᴸ w(x, t)² dx)^(1/2)` at every time of `[0, T]`.  The only a priori bound that the estimate needs is an upper bound `γ` on `-v_x / 2` for the candidate `v` on each slab of times.  The energy theorems hold for `ν ≥ 0`, but for `ν = 0` a classical solution of smooth periodic data ceases to exist when a shock forms, after which their conclusion is vacuous, and the checker's input check requires `ν > 0`.

The statements distinguish the objects of the problem.  The solution `u` is any classical solution; the theorems quantify over it and do not assert that one exists.  The candidate `v`, the source `f`, and the initial data `u0` are trigonometric polynomials whose coefficients are the real values of binary64 words.  The checker computes binary64 bounds with the outward rounding of [the interval library](../Interval/README.md) and its enclosures of `sin` and `cos`, and the compiled module is the verified compiler's WebAssembly with its translation to C.  The residual bound, the initial bound, the slope bound, and the error bound are separate fields of the result and separate clauses of the specification.

## Specification and algorithm

With `ω = 2π/L`, [the specification](Spec.lean) defines the candidate `tpoly K n L c` as `Σ_{k<K} Σ_{j<n} (c[2k n + j] cos(k ω x) + c[(2k + 1) n + j] sin(k ω x)) tʲ`, the initial data `tpoly0 K L u0` as `Σ_{k<K} (u0[2k] cos(k ω x) + u0[2k + 1] sin(k ω x))`, and `residual` as `v_t + v v_x - ν v_xx - f` with Mathlib's `deriv`.  `Valid` states valid input: finite `ν`, `L`, `T`, and `tol` with `ν`, `L`, and `T` positive; `K` and `n` between 1 and `2^12`; `nx` and `nt` between 1 and `2^16`; arrays `v` and `f` of `2 K n` finite words and `u0` of `2 K`.  `Bounds ν L T K n v f u0 ρ δ γ B` states `ρ ≥ 0` with `∫₀ᴸ r² ≤ ρ²` at every time of `[0, T]`, `δ ≥ 0` with `∫₀ᴸ (v(x, 0) - u0(x))² ≤ δ²`, `γ ≥ 0` with `-v_x ≤ 2γ` on `[0, L] × [0, T]`, and `B ≥ 0` with `∫₀ᴸ (v - u)² ≤ B²` at every time of `[0, T]` for every classical solution `u`.  `Certifies` gives the statuses their meanings.

| Status | Meaning |
|---|---|
| 0 | Valid input; `resid`, `init`, `growth`, `bound` are finite and `Bounds` holds with their values; `bound ≤ tol`. |
| 1 | Exactly the invalid inputs. |
| 2 | As 0, with `tol < bound`: a sound bound that misses the tolerance. |
| 3 | Valid input, with no claim.  The program returns it when an interval operation is rejected, as when `exp(γ_j Δ)` or the error bound overflows, which the specification does not state. |

[The program](Program.lean) divides one period into `nx` cells and `[0, T]` into `nt` slabs of width `Δ = T/nt`, each cell the hull of enclosures of its grid points, as in [the heat family](../Heat/README.md), whose cell functions it calls unchanged.  It evaluates every series that it needs, the derivative of order `p ≤ 3` in `x` and `q ≤ 2` in `t` of the candidate or the source, as `Σ_k (kω)ᵖ (A_k(T) cos(kωX + pπ/2) + B_k(T) sin(kωX + pπ/2))`, with the rows `A_k` and `B_k` by Horner's rule over the time interval and the shifted cosine and sine from the interval library's `cosI` and `sinI` of `kωX`.  On each cell it bounds the residual by the mean-value form `|r(c)| + |x - c_x| sup |r_x| + |t - c_t| sup |r_t|` at the cell's center `c`, where `r(c)` is evaluated at the center's point intervals and `r_x = v_tx + v_x² + v v_xx - ν v_xxx - f_x` and `r_t = v_tt + v_t v_x + v v_tx - ν v_txx - f_t` are enclosed over the cell, and it encloses `-v_x / 2` over the cell.  For slab `j` the largest cell bound `ε_j` gives `R_j = √L ε_j`, the largest of 0 and the slope's upper ends gives `γ_j`, and the error bound advances as `Q_{j+1} = E_j (Q_j + R_j Δ)`, the upper end of an interval product in which `E_j` is the interval library's enclosure `expIWith` of `exp(γ_j Δ)`, from `Q_0 = √L Σ_k (|c_k| + |s_k|)` for the coefficients `c_k` and `s_k` of `v(·, 0) - u0`.  The result reports the largest `R_j`, `Q_0`, the largest `γ_j`, and `Q_nt`, and the comparison of `Q_nt` with `tol` selects status 0 or 2.

## Budgeted entry point

`burgersCheckBudget` takes a `UInt64` budget after `nt` and before the three arrays.
It returns status 1 for dimensions outside the permitted ranges and status 4 with zeroed
fields if the reservation exceeds the budget.  With enough budget it returns the original
result.  The checker tests all three array lengths before it reads any coefficients, even
for the finiteness checks.  A bound above tolerance leaves the error undecided.  The
forecast gate uses code 3 for a bound above threshold and 2 for inconclusive, the reverse
of the Burgers convention.

[The cost model](Budget.lean) reserves one unit per coefficient read.  Validation and
initialization reserve `4Kn + 6K`.  On each cell, [the program](Program.lean) evaluates
five series at the center and shares one enclosure of `v_x` across both residual derivatives
and the slope.  The spatial derivative needs five more series and the time derivative six.
Per mode, these 17 series use ten full row pairs, six first time derivative pairs, and one
second time derivative pair.  The published reservation includes one extra full pair per
mode and cell.  It totals

`4Kn + 6K + (22n + 12(n−1) + 2 max(n−2,0)) K nx nt`.

`budgetCost_exact` proves that the word computation equals this natural number.
`coefficient_bound` proves the inequality for the counts above, which come from inspecting
the series calls.  The proof does not count instructions in the emitted module.  Argument
copying, fixed work per cell, trigonometry, and host startup fall outside the budget.
`budget_decision` proves the admitted and refused branches, and `failed_suffix` proves
that skipping slabs after a failed slab preserves the entire state.

[The finite-certificate examples](BudgetFamily.lean) separate a successful run from its
tolerance comparison. Given a successful run, changing the finite tolerance preserves the
bound and returns 0 or 2. In particular, for the second example below, with a sinusoidal
perturbation on one cell, `sine_family` proves the exact finite bound for every finite
tolerance and every budget of at least 64. The solution premise of the error guarantee
remains in force.

`make burgers-benchmark` runs the [frozen inputs](../../../tests/burgers/benchmark.json).
The first three rows reproduce the published cases.  The other four vary viscosity, horizon,
mode count, and degree.  The [driver](../../../tests/burgers/benchmark.py) compares all five
returned words with the original checker on admitted cases and checks the rejection record
on the rest.  A [separate copy of the Wasm module](../../../tests/burgers/reads.mjs) counts
loads from the coefficient arrays.  The test checks those counts against the reservation
and requires zero reads on refusal or a length mismatch.  The driver records the reads,
the unmodified module's elapsed time, and the outcomes in `build/verified/burgers-benchmark.json`.

### Comparison on the frozen inputs

Run `make burgers-compare` on a built tree. The [comparison program](../../../tests/TestSupport/Burgers/Compare.lean)
checks its baseline against the actual Wasm output, then varies one calculation at a time.
The spatial experiment uses the square root of the average squared cell bounds on the unit
period. The [time experiment](../../../tests/burgers/compare.py) shifts each polynomial to
each slab's left endpoint in rational arithmetic, then rounds the new coefficients to binary64.
It adds the coefficient differences at each join and a uniform allowance for rounding within
each slab. [TimeShift.lean](TimeShift.lean) proves the binomial translation and the two
pointwise bounds for arbitrary rounded rows and bases bounded by one.
[ShiftEnergy.lean](ShiftEnergy.lean) transfers the pointwise allowances to the
spatial L² norm. Given a local stability bound, `corrected_step` applies the
join allowance before the growth factor and the displacement after it. The conversion
to binary64 and the loop that chains the slabs remain outside these proofs.
[CellEnergy.lean](CellEnergy.lean) bounds the integral of the squared residual
by the average squared cell bound on the unit period and applies it in `burgers_slab`
for every time in the slab. This result assumes continuous residuals, pointwise
cell enclosures, the slope bound and a classical solution. The experimental code
that constructs the enclosures has no end-to-end theorem. Only the baseline column
contains certified bounds.

| Input in corpus order | Limit | Measured reads | Baseline reservation | Shift reservation | Baseline | Spatial experiment | Time experiment |
|---|---:|---:|---:|---:|---:|---:|---:|
| Published 1 | 1,000,000 | 891,132 | 946,428 | 965,820 | 0.615309 | 0.542833 | 0.023453 |
| Published 2 | 4,000,000 | 3,563,772 | 3,784,956 | 3,823,740 | 0.116299 | 0.104338 | 0.005720 |
| Published 3 | 1,000,000 | 891,132 | 946,428 | 965,820 | 0.060265 | 0.048085 | 0.043261 |
| Held-out 1 | 1,000,000 | 568,490 | 604,330 | 615,850 | 0.003278 | 0.002978 | 0.002633 |
| Held-out 2 | 1,000,000 | 917,770 | 975,114 | 994,378 | 0.024986 | 0.021592 | 0.017383 |
| Held-out 3 | 1,000,000 | 385,144 | 409,720 | 417,272 | 0.003042 | 0.002728 | 0.002495 |
| Held-out 4 | 4,000,000 | 0 | 5,046,608 | 5,098,320 | Refused | Skipped | Skipped |

The tolerance was 0.01 throughout. Neither experiment improved the held-out count of two out
of four, so the verified export retains the baseline. Time shifting crossed tolerance on the
second published case, where the separately sampled solution error was about 0.00000529.
The spatial variant reserves the same coefficient reads as the baseline. The estimated
additional charge for time shifting covers translation and joins. Neither estimate measures
the cost of rational arithmetic or other fixed work.

On Linux AArch64 with Wasmtime 44.0.0, one run of the budgeted baseline took
258, 988, 249, 166, 262, 117, and 1 ms respectively, including process startup.
These single-run timings do not set limits.

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `burgersCheckBudget_master` | [`BudgetMaster.lean`](BudgetMaster.lean) | The budgeted export is trap-free and returns the result of the natural-number budget decision. |
| `burgersCheck_master` | [`Master.lean`](Master.lean) | The export `burgersCheck`, a wrapper that passes the tables of `sin`, `cos`, and `exp` to `burgersCheckWith`, called from a ready store on any arguments, returns without a trap a result that meets `Certifies`; the room bound is 0 (`burgersCheck_bound`). |
| `burgersCheck_example`, `burgersCheck_exampleB` | [`Example.lean`](Example.lean) | The export on the first example's arguments returns a result that meets `Certifies` with status 0 and the bound of `exampleA_check`; on the second example's at the tolerance `2^-7`, status 2 and the bound of `exampleB_tight`. |
| `burgersCheck_sound` | [`Proof.lean`](Proof.lean) | `burgersCheck` meets `Certifies` for arrays of fewer than `2^64` elements. |
| `burgers_stability` | [`Energy.lean`](Energy.lean) | For `ν ≥ 0`, `L ≥ 0`, `T > 0`, `N ≥ 1` slabs `[T j / N, T (j + 1) / N]`, a classical solution `u`, and a candidate `v` with the same regularity and period, `-v_x ≤ 2γ_j` with `γ_j ≥ 0` and `∫₀ᴸ r² ≤ R_j²` with `R_j ≥ 0` inside slab `j` for `j < N`, `‖v(·, 0) - u0‖ ≤ Q_0`, and `exp(γ_j T/N) (Q_j + R_j T/N) ≤ Q_{j+1}`: `‖v - u‖(t) ≤ Q_N` at every time of `[0, T]`. |
| `burgers_slab` | [`Energy.lean`](Energy.lean) | For `ν ≥ 0`, `L ≥ 0`, `γ ≥ 0`, `R ≥ 0`, a classical solution `u`, and a candidate `v` with the same regularity and period, on a slab `[a, b] ⊆ [0, T]` with `-v_x ≤ 2γ` and `∫₀ᴸ r² ≤ R²` inside: `‖v - u‖(t) ≤ exp(γ (t - a)) (‖v - u‖(a) + R (t - a))`. |
| `energy_identity` | [`Energy.lean`](Energy.lean) | For functions with derivatives that take the same values at `0` and `L`: `∫₀ᴸ 2e (r - v e_x - v_x e + e e_x + ν e_xx) = ∫₀ᴸ (2 e r - v_x e² - 2ν e_x²)`. |
| `slab_growth`, `hasDerivAt_energy`, `continuousOn_energy` | [`Energy.lean`](Energy.lean) | The growth bound from `E' ≤ 2γE + 2(R + η)√(E + η²)`; the energy's derivative under the integral; its continuity on `[0, T]`. |
| `hasDerivAt_serD_x`, `hasDerivAt_serD_t`, `smooth_tpoly`, `periodic_tpoly` | [`Series.lean`](Series.lean) | The derivatives of the series, and the candidate's regularity and period. |
| `seriesI_encloses`, `residualI_encloses`, `residualXI_encloses`, `residualTI_encloses` | [`Enclose.lean`](Enclose.lean) | The series and the residual with its two derivatives are enclosed at every real point of a box. |
| `cellBound_sound`, `slabStep_good`, `valid_iff` | [`Proof.lean`](Proof.lean) | The mean-value bound of a cell; one slab of the recursion through `burgers_slab`; the input check. |
| `exampleA_solution`, `exampleA_check`, `exampleA_error`, `exampleA_true_error`, `exampleB_solution`, `exampleB_check`, `exampleB_tight`, `exampleB_error`, `exampleB_true_error` | [`Example.lean`](Example.lean) | Two known solutions, the kernel's evaluation of the checker on candidates for them, and the candidates' true errors. |
| `burgers_file`, `burgers_file_decode` | [`File.lean`](File.lean) | `build/verified/burgers.wasm` holds the encoding of `compiled.module` and decodes to it. |

Every theorem of the table depends on `propext`, `Classical.choice`, and `Quot.sound` only.  This family proves the energy estimate, the series calculus, the enclosures, and the checker's proofs.  It imports the interval enclosures and `encloses_sinI`, `encloses_cosI`, `encloses_expI`, `encloses_pi`, and `reach_sound` of the interval library, `Polynomial.center_mem`, the cells and the Horner lemma `horner_loop_encloses` of [the heat family](../Heat/README.md), and the compiler's generated theorems.

The energy estimate fixes a time `t` inside `(0, T)` and differentiates `E(s) = ∫₀ᴸ e(x, s)²` under the integral by dominated convergence (`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`), with a bound from the compactness of `[0, L] × [t - δ, t + δ]`.  Substituting the solution's equation gives `E' = ∫₀ᴸ 2e(r - v e_x - v_x e + e e_x + ν e_xx)`, and `energy_identity` removes the exact derivatives of `v e²`, `e³`, and `e e_x`, whose values at `0` and `L` agree because `u`, `v`, and their derivatives in `x` have period `L` (`periodic_deriv`).  With `-v_x ≤ 2γ`, `ν ≥ 0`, and `2er ≤ (R'/F) e² + (F/R') r²` for `F = √(E + η²)` and `R' = R + η`, the derivative is at most `2γE + 2R'F`.  The continuity of `f` on `ℝ × (0, T)`, which the integrals need, follows from the equation and the solution's regularity.  `slab_growth` shows that `exp(-γ (s - a)) F(s) - R'(s - a)` decreases on the slab by `antitoneOn_of_deriv_nonpos`, which needs derivatives only inside the slab, and lets `η` tend to 0.  `continuousOn_energy` extends the solution by `Set.projIcc` to a continuous function on `ℝ × ℝ`, so that `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` gives the continuity of `E` at the ends of `[0, T]`.

The checker's proof encloses each term of each series (`termI_encloses`) from the rows' Horner loops and the phase `cos(θ + pπ/2)` of `p` quarter turns, bounds the residual on a cell by two mean value theorems, in `x` at a fixed time and in `t` at the center's `x`, and proves the cells' bounds, the slopes, and the error bound as invariants of the loops with `LeanExe.Dialect.loop_induction`.  Each slab applies `burgers_slab` and bounds `exp(γ(t - t_j))` by `exp(γΔ)`, which the program's interval `E_j` encloses by `encloses_expI`.

## Evidence

The modules build with `lake build Library.Numerics.Burgers.Master Library.Numerics.Burgers.Example`, and the checks are make targets.

```sh
make file-burgers cases-burgers burgers
make native-verified-burgers baremetal-verified-burgers
```

`make cases-burgers` runs 33 cases of [the case inputs](../../../tests/TestSupport/Burgers/Cases.lean) in Wasmtime against native Lean, `make native-verified-burgers` runs them on the module's translation to C compiled with CompCert 3.18, and `make baremetal-verified-burgers` runs them on AArch64 bare metal under QEMU with the stack of each call checked against its static bound.  `make burgers` runs [the check](../../../tests/burgers/check.py) on 75 cases: 20 constructed cases, 15 invalid inputs, among them `ν = 0` and `ν = -0`, and 40 random trigonometric polynomials.  Status 3 occurs on the two constructed cases in which an enclosure overflows, and on no random case.  The check encloses `π` by Machin's formula and `cos` and `sin` at sample points by Taylor series with their remainders in Python's `fractions`, and it requires each reported bound to be at least the corresponding rigorous lower bound at 120 sample points: `resid² ≥ L |r|²`, `growth ≥ -v_x / 2`, and `init² ≥` the exact Parseval norm of `v(·, 0) - u0`.  For known solutions it requires `bound² ≥` the exact Parseval norm of the error at sample times.  Every case passed.

| Case | Mesh | `resid` | `growth` | `bound` | `‖v - u‖` | Ratio |
|---|---|---|---|---|---|---|
| `u = 1 + t/2`, `f = 1/2`, `v = 1 + (1/2 + 2^-8) t`, `L = T = 1` | 1 × 1 | `3.91e-3` | `1e-323` | `3.906e-3` | `3.906e-3` | 1.00 |
| same with `-2^-10`, `L = 2`, `T = 4` | 1 × 4 | `1.38e-3` | `1e-323` | `5.524e-3` | `5.524e-3` | 1.00 |
| `u = 1`, `v = 1 + 2^-8 sin 2πx`, `ν = 1/2` | 1 × 1 | `0.345` | `0.0123` | `0.353` | `2.76e-3` | 128 |
| same | 16 × 4 | `0.0861` | `0.0123` | `0.0907` | `2.76e-3` | 33 |
| same | 64 × 4 | `0.0813` | `0.0123` | `0.0859` | `2.76e-3` | 31 |
| same with `ν = 0.01` | 64 × 4 | `0.0247` | `0.0123` | `0.0288` | `2.76e-3` | 10 |

The first rows have errors that grow linearly in time and residuals constant in `x`, and the bound equals the error at `t = T` to the outward roundings: the estimate is tight when the error comes from the residual alone.  In the perturbed constant the error `2^-8 sin 2πx` does not grow, while the residual `2^-8 (2π cos + 2π 2^-8 sin cos + 4π²ν sin)` reaches about `0.081` for `ν = 1/2`: in the identity of `energy_identity` the transport term vanishes and the residual term `2 ∫ e r` equals the dissipation `2ν ∫ e_x²`, but the estimate bounds the residual term by `2 ‖r‖ ‖e‖` and drops the dissipation.  The residual bound is within 1% of the sampled maximum on 64 cells.  A sound bound of `0.086` against an error of `0.0028` is too large for a tolerance of `0.01`, and refining the mesh does not help, since the factor comes from the estimate.

The slab recursion multiplies by `exp(γ_j Δ)` once per slab of length `Δ`, so for constant `γ_j = γ > 0` and `R_j = R` the bound approaches `Q_0 exp(γT) + R (exp(γT) - 1)/γ` as the slabs shrink, while with a single slab the factor `exp(γT)` multiplies the whole residual integral.

A manufactured solution tests the residual's enclosure.  For `u = ¼(1 + t) sin 2πx` with `ν = 0.05`, `T = 1/2`, and the source `f = u_t + u u_x - ν u_xx` rounded to binary64, the candidate `v = u` has a residual of the order `10^-16`, the rounding of `f`; its distance from the manufactured `u` is of that order in binary64 evaluation, and the solution of the rounded problem differs from `u` by an amount that the same rounding causes.  The bounds come from the interval enclosure alone and fall by a factor of 4 when the cells halve, as the mean-value form predicts.

| Mesh | `resid` | `bound` |
|---|---|---|
| 32 × 8 | `7.83e-2` | `4.26e-2` |
| 64 × 16 | `1.98e-2` | `1.04e-2` |
| 128 × 32 | `4.96e-3` | `2.56e-3` |
| 256 × 64 | `1.24e-3` | `6.37e-4` |

The growth bound `1.178` equals the largest `-v_x/2 = ¼ · 1.5 · π` to three digits.  The constant of the second-order term is large because each derivative of `sin 2πx` multiplies by `2π`, and the natural interval forms of `r_x` and `r_t` add the widths of their terms.

Fourier-Galerkin candidates that the check computes in binary64 show the limits.  For `u0 = ¼ sin 2πx`, `f = 0`, `T = 1/2`, a pseudo-spectral Galerkin solution with 6 modes and RK4 in time, fitted by polynomials of degree 8 in `t` and written as monomials, is compared with a reference of 12 modes and half the time step, an estimate from binary64 arithmetic.  With `ν = 0.1` the estimated error is `5.3e-6`, while the residual bound is `0.83` on 64 × 32 cells, 306 times the sampled residual, and the bound is `0.116`; with `ν = 0.01` the residual bound is `0.188`, 8.6 times the sampled residual, and the bound `0.060` is 95 times the estimated error `6.4e-4`.  Two causes add: the monomials in `t` of degree 8 have large alternating coefficients, which widen the enclosures of `v_tt` and `v_tx`, and the truncated modes leave a residual at high frequencies, which the viscosity damps, while the estimate, whose growth rate omits the viscosity, bounds that residual with no reduction for the damping.  No useful tolerance accepts these candidates.

## Limits and follow-on

The theorems state soundness, and the finite-certificate results cover the examples and finite changes of tolerance (`burgersCheck_example`, `exampleB_check`, `burgersCheck_exampleB`): a checker that returned status 3 on other valid inputs would meet `Certifies`.  They bound no width, so only the tests show the overestimation above.  The growth rate drops the viscosity, which a Galerkin eigenvalue estimate keeps; the slab recursion uses `exp(γΔ) (Q + RΔ)`, which for `γ > 0` exceeds the closed form `exp(γΔ) Q + R (exp(γΔ) - 1)/γ` by at most the factor `γΔ exp(γΔ) / (exp(γΔ) - 1)`, and the interval exponential overflows when `γΔ` exceeds about 709.  The residual's `L²` norm is bounded by `√L` times its maximum, and the initial error by `√L` times the sum of the coefficients' magnitudes, where Parseval's identity would give the exact norm.  The candidates are trigonometric in `x` and polynomial in `t` over the whole horizon; a candidate given by pieces in time, a basis better conditioned than monomials in `t`, or a Taylor form of the cells' enclosures would address the Galerkin results.  The setting is one dimension with periodic data; the theorems quantify over classical solutions and prove no existence, which the examples supply for their data.  Since `ω = 2π/L` is transcendental, no source with binary64 coefficients makes a trigonometric polynomial that varies in `x` an exact solution, so the examples' solutions are constant in `x` and the manufactured case of the evidence uses a rounded source.  The first example's candidate has `v_x = 0`, so its run exercises neither the nonlinear term nor the growth factor; the second exercises both.

The family imports `Library.Numerics.Heat.Program`, `Library.Numerics.Heat.Cells`, and `Library.Numerics.Heat.Proof` of [the heat family](../Heat/README.md).

## References

- [Ryan Hsiang, Robert Joseph George, and Anima Anandkumar, Function-Space Certification for Neural Operators, arXiv:2611.09038v1, 6 November 2026, Appendix G.3, equations (59) to (64)](https://arxiv.org/abs/2611.09038v1)
