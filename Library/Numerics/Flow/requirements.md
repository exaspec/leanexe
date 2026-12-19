# Flow enclosure requirements

Lean proves the enclosure over the reals for [one segment](Segment.lean), [a knot](Knot.lean), [a step](Step.lean), and [the horizon](Chain.lean).  [The time-shift estimates](Time.lean) apply to a solution in physical time.  The compiled checker and its theorems remain proposals.  [The measurements](#measurements) come from [a Python prototype](../../../tests/flow/width.py).  [The journal](journal.md) records the changes to the model and the prototype.  [Open decisions](#open-decisions) concern the program and its first application.

## Purpose and scope

The program checks a piecewise polynomial candidate for one solution of a system `x' = F(x)` in `ℝⁿ`, whose field `F` is a polynomial, and returns bounds that hold for every solution from a set of initial states.  The theorems cover every continuous function whose right derivative lies within the stated disturbance box about `F(x)` before the endpoint.  For each segment of time the program returns a bound on the distance between the candidate and every such solution, component by component, and at each knot it returns an affine form: the state as the candidate's value, plus a matrix applied to the parameters of the initial set, plus a remainder in a box.

The family extends [the trajectory checker](../Trajectory/README.md) from a scalar field and one Grönwall estimate over the whole horizon to a vector field and a set of solutions carried through the linearized flow.  A Grönwall estimate with a Lipschitz constant grows as `exp(K t)`.  For two-body motion the Jacobian of the field has the real eigenvalue `√(2μ/r³)` at every point, which is `√2 n` on a circular orbit of mean motion `n`, so such an estimate grows by at least `exp(2π√2)`, about 7,200, in one orbit, while the distance between two orbits grows linearly.  This family applies Grönwall's reasoning inside one segment, where it costs a factor near 1, and carries the set between segments by a matrix that the program checks.

The first user is orbit propagation under the Earth's point mass and zonal harmonics with a bounded acceleration outside the model, for screening, event windows, and the avoidance authorizer, which now take Kepler orbits and a padding from the caller.  That user needs its own requirements: the conversion of a box of positions and velocities to the state of [the regularized field](#the-regularized-field-of-the-first-user), the bound of the disturbance in that state, and the passage from the fictitious time to the physical time.  This document covers the checker of a polynomial field and records the measurements that fix the field of the first user.

## The model

A field of dimension `n` is a table of terms.  Term `j` has a component `i_j < n`, a binary64 coefficient `c_j`, and exponents `e_j ∈ ℕⁿ`, and `F_i(x)` is the sum over the terms of component `i` of `c_j Π_m x_m^(e_j,m)`, with the real values of the coefficients.  The horizon is `S` segments of length `h`, and a disturbance bound `W_k ∈ ℝⁿ` with nonnegative entries belongs to segment `k`.

`Solves F W x T` means that each component of `x : ℝ → ℝⁿ` is continuous on `[0, T]` and has a right derivative on `[0, T)`.  For `0 ≤ t < T`, the segment `k` with `k h ≤ t < (k + 1) h` supplies the bound `|x′(t) − F(x(t))|_i ≤ W_k,i` for each component `i`.  At an interior knot only the new segment's bound applies.  A disturbance may jump when the trajectory has the required right derivative.  Continuity extends the enclosure to `T`.

The model theorems also accept a disturbance bound that holds only while `x(k h + s)` lies in the tube about `p_k(s)`.  They require `0 ≤ W_k,i` separately.  This form applies when a known acceleration enters the equations multiplied by functions of the state.  The comparison uses the disturbance inequality before a possible exit, and the strict radius test then excludes that exit.  The `Solves` premise in T1 and T2 supplies the inequality throughout the segment.

The candidate has, for each segment `k` and component `i`, a polynomial `p_k,i` in the local time `s = t − k h` with `N` binary64 coefficients.  The initial set is `X₀ = { p_0(0) + A₀ r + z : |r_j| ≤ ρ_j, |z_i| ≤ δ₀,i }` for a matrix `A₀` of `n` rows and `m` columns of binary64 values and nonnegative binary64 vectors `ρ` and `δ₀`.  The parameters `r` are those of the caller's set, such as errors of position and velocity, and `δ₀` covers the error of the caller's linear map from the parameters to the state.

## Interface

| Input | Meaning |
|---|---|
| `n`, the term table | The field |
| `S`, `N`, `h` | The segments, the coefficients per polynomial, and the segment's length |
| `p` | The candidate, `S n N` values |
| `m`, `A₀`, `ρ`, `δ₀` | The initial set |
| `W` | The disturbance bounds, `S n` values |
| `rad` | The tube radii, `S n` positive values |

| Output | Meaning |
|---|---|
| Status | 0 when every segment passed, 1 for an invalid input, 2 when a segment failed |
| `E` | For each segment that passed, the bounds `E_k,i` on `\|x_i(k h + s) − p_k,i(s)\|` over `s ∈ [0, h]` |
| `L`, `b` | For each knot reached, the matrix `L_k` of `n` rows and `m` columns and the vector `b_k` of the affine form |

`Valid` requires `S ≥ 1`, `N ≥ 1`, consistent sizes, finite values, `h > 0`, nonnegative entries of `ρ`, `δ₀`, and `W`, and positive radii.  Status 1 occurs exactly when `Valid` fails.  A segment fails if an interval operation fails, a bound reaches its radius, or the knot's matrices fail their test.  When `q` segments pass before the first failure, status 2 returns segments `0 ≤ k < q` and knots `0 ≤ k ≤ q`.  Status 0 returns the same ranges with `q = S`.  The center `c_k` is `p_k(0)` for `k < S`, including the last knot of a partial result, and `c_S = p_{S−1}(h)`.

## Method

For segment `k` the program holds a matrix `L_k` of `n` rows and `m` columns, matrices `C_k` and `B_k` of order `n`, and a vector `δ_k`, with `L_0 = A₀` and `C_0` and `B_0` the identity, such that every solution has `x(k h) = c_k + L_k r + ζ` for the parameters `r` of its initial state and some `ζ` with `|C_k ζ| ≤ δ_k`.  The matrix `C_k` approximates the inverse of the linearized flow from the initial time, so `C_k ζ` is the remainder in the coordinates of that time, and `B_k` approximates the inverse of `C_k`.  A step proposes a binary64 polynomial matrix `M` with `M(0)` the identity that approximates the fundamental matrix of the linearization along `p_k`, by the recurrence of its Taylor coefficients from those of the Jacobian.  It also computes `L_{k+1}` and `B_{k+1}`, the rounded `M(h) L_k` and `M(h) B_k`, and `C_{k+1}`, an approximate inverse of `B_{k+1}`.  The interval computations that follow check them, so an error in them widens the bounds or fails the segment.

1. The residual `p' − F(p)` as polynomials with interval coefficients, in the manner of the trajectory checker, and its bound `R_p` on `[0, h]`, component by component.
2. At each `s ∈ [0,h)`, a set `K s` enclosing the Jacobian on `p(s) ± rad`, represented by polynomials in `s` with interval coefficients.  The matrix `Ā` bounds the magnitudes of all entries for all `s`.  The componentwise mean value theorem may use a different evaluation point in each row.
3. The entrywise bound `R_M` on `A M(s) − M′(s)` for every `s ∈ [0,h)` and every `A ∈ K s`.  The product and subtraction use the same polynomial variable before the bound over time.
4. The bound `ζ̄ = |B_k| δ_k + (η_k/(1 − η_k)) max_i (|B_k| δ_k)_i` of `|ζ|`, where `η_k < 1` bounds the row sums of `|I − B_k C_k|`, the box `e₀ = |L_k| ρ + ζ̄` of `x − p` at the segment's start, and `R = R_M e₀ + R_p + W_k`.
5. The bound `m = M̃ ρ + M̂ δ_k + M̌ ζ̄` of `M(s) (x − p)(k h)` on the segment, where `M̃`, `M̂`, and `M̌` bound the entries of `M(s) L_k`, of `M(s) B_k`, and of `M(s) (I − B_k C_k)`.
6. The bound `G = Σ_{j<J} Ā^j R h^(j+1)/(j+1)! + Ā^J u h^J/J!`, for a fixed `J ≥ 1`, where `u = rad + m`, the bound `E = m + G`, and the test `E < rad` in every component.
7. An interval bound `η_{k+1}` of the row sums of `|I − B_{k+1} C_{k+1}|`, the test `η_{k+1} < 1`, the vector `q = G + |p_k(h) − c_{k+1}|`, and `δ_{k+1} = δ_k + |C_{k+1} (M(h) L_k − L_{k+1})| ρ + |C_{k+1} M(h) − C_k| ζ̄ + |C_{k+1}| q`.

The outputs of a knot are `L_k` and `b_k = ζ̄`, rounded outward.  All bounds are entry by entry, with no norm of a matrix except the row sums of steps 4 and 7.  A row of the Jacobian that is zero, as that of a conserved quantity carried as a state, then receives no remainder from the other rows, and [the measurements](#measurements) depend on this.  The second and third terms of `δ_{k+1}` have the size of the rounding errors of `L_{k+1}` and `C_{k+1}`, and the fourth maps the segment's bound and the candidate's jump to the coordinates of the initial time.

The proof of a step is elementary.  With `e = x − p` and while `e` stays within the tube, the mean value theorem gives `F_i(x) − F_i(p) = (A e)_i` for a matrix `A(s)` whose row `i` is the gradient of `F_i` at a point of the tube.  The function `Δ(s) = e(s) − M(s) e(0)` has `Δ(0) = 0` and `Δ' = A Δ + (A M − M') e(0) + (x' − F(x)) − (p' − F(p))`, so `|Δ'| ≤ Ā |Δ| + R`.  Induction on `J` from `|Δ| ≤ u` gives `|Δ(s)| ≤ G`, since each step compares `Δ` with a polynomial whose derivative bounds `|Δ'|`.  The set of times before which `e` lies in the tube is closed, and at such a time the bound `E < rad` and continuity extend it, so `e` stays in the tube.  The test is strict because the hypotheses say nothing of `F` outside the tube: for `F(y) = √(y − 1)` above 1 and 0 elsewhere, `p = 0`, `M = 1`, and `rad = 1`, the solution `1 + (s/2)²` from 1 leaves the tube, while `m = 1`, `G = 0`, and `E = rad`.

At a knot the identity `ζ = B (C ζ) + (I − B C) ζ` bounds the largest entry of `|ζ|` by `max_i (|B| δ)_i` plus `η` times that entry, which gives `ζ̄`.  The difference at the next knot is `M(h) e(0) + Δ(h) + p_k(h) − c_{k+1}`, and `C_{k+1}` maps its remainder against `L_{k+1} r` to `C_k ζ + C_{k+1} (M(h) L_k − L_{k+1}) r + (C_{k+1} M(h) − C_k) ζ + C_{k+1} (Δ(h) + p_k(h) − c_{k+1})`.  The proof uses no inverse of a matrix, no fundamental matrix of the linearized system, and no regularity of `A(s)` in `s`.

## Theorems

| Code | Layer | Statement |
|---|---|---|
| M1 | Model | `Segment.enclosure`, the lemma of one segment: under the bounds of steps 1 to 6 as hypotheses over the reals, with a mean-value matrix in `K s` for each point in the tube at `s`, every function that solves the inclusion on the segment stays within `E` of `p`, with `x(s) − p(s) − M(s)(x(0) − p(0))` within the bound of step 6 at `s`. |
| M2 | Model | `abs_le_of_left_inverse` and `knot_step`, the lemmas of one knot: under `η < 1`, `\|C ζ\| ≤ δ` gives `\|ζ\| ≤ ζ̄`, and the remainder at the next knot meets the inequality of step 7 for every `L_{k+1}` and `C_{k+1}`. |
| M3 | Model | `Certificate.step`, the two joined: for every solution from the set of states at the start of a segment, the claims of M1 and M2 from the facts of the segment that mention no solution. |
| M4 | Model | `chain`, the induction over the segments, which is the model's form of T1 and T2: from the hypotheses on the segments, the inequalities at the knots, and the facts of `B` at the last knot, every function that solves the inclusion on the horizon from a state of `X₀` meets `\|x(k h + s) − p_k(s)\| ≤ m_k + G_k` on every segment and `\|x(k h) − c_k − L_k r\| ≤ b_k` at every knot. |
| T1 | Program | For status 0 or 2, every returned segment `k`, every `x` with `Solves F W x ((k + 1) h)` and `x(0) ∈ X₀`, every `s ∈ [0, h]`, and every component `i`: `\|x_i(k h + s) − p_k,i(s)\| ≤ E_k,i < rad_k,i`. |
| T2 | Program | For status 0 or 2, every returned knot `k`, and every `x` with `Solves F W x (k h)`, `x(0) = c_0 + A₀ r + z₀`, `\|r\| ≤ ρ`, and `\|z₀\| ≤ δ₀`, the bound `\|x(k h) − c_k − L_k r\| ≤ b_k` holds in every component. |
| T3 | Program | With `W = 0`, a solution of `x' = F(x)` on `[0, (k + 1) h]` exists from every point of `X₀`, for every returned segment `k`. |
| T4 | Program | Status 1 occurs exactly for the inputs that fail `Valid`, and then the outputs are empty. |
| C1 | Compilation | The module's entry, called with the inputs, returns the outputs of the Lean program without a trap from a store with room for the generated allocation bound. |

Lean proves M1 to M4.  For T1 or T2 on a prefix, M4 uses `Piece.Certified.inverts` at its last knot if another segment follows.  [Two examples](Example.lean) check the hypotheses.  An affine field attains the bounds on the first segment and at the final knot of a two-segment horizon.  A cubic solution uses a varying Jacobian and a residual bound that a single set of matrices for the whole segment cannot satisfy.  With a disturbance bounded by `w ≤ 1/512` in the second equation on the tube, its second component stays within `15/512 + w/2` of the candidate.  The program still needs proofs that the term table supplies the mean-value matrices, that the interval arithmetic establishes the hypotheses, and that solutions exist as stated in T3.

T2 states that the flow is affine in the initial parameters up to `b_k`.  A user that holds a Gaussian distribution of `r` obtains from it a bound on the probability of a set of states at time `k h`: the probability under the Gaussian image `c_k + L_k r` of the set widened by `b_k`, plus the mass outside the box `|r| ≤ ρ`.  The same form gives the avoidance authorizer the effect of a burn as a linear map of `Δv` with a proved remainder.

## Measurements

[The Python prototype](../../../tests/flow/width.py) evaluates degree-16 candidates and the order-16 comparison at `h = 0.2`.  The polynomial variable is `s/h`.  The comparison includes all 16 forcing terms and the componentwise final term in step 6.  Each segment starts with trial radii `1.01 m + 10⁻¹³`.  On failure the script raises each radius to at least `1.01 E + 10⁻¹³` and repeats the calculation, for at most eight trials.  [The diagonal estimate](Series.lean) rules out the strict test when `(h Āᵢᵢ)^J ≥ J!` for any component.  At order 16 the script checks the sufficient condition `h Āᵢᵢ ≥ 7`.

The initial position and velocity of the nominal orbit are binary64 values.  The script rounds the decimal SI half-widths upward in the orbit's units.  It bounds the error in the initial map by enclosing the value at the center and the gradient on the box.  For each trial tube it evaluates the coefficients multiplying the external acceleration over the segment.  The sum of their absolute bounds in each row times the acceleration half-width gives that row's `W`.

The arithmetic assumes binary64 operations rounded to nearest with gradual underflow.  Each polynomial carries a uniform absolute error on `[0,1]`.  Products include the discarded coefficients and rounding of the convolution.  Sums at a knot use TwoSum to recover each rounding residual.  Matrix products include an allowance proportional to the sum of absolute products and a separate allowance for underflow.  The candidates and proposed changes of basis need no accuracy assumption.  The Python bounds and the orbit equations have no Lean proof.

### Position at a fixed physical time

For a solution at a knot let `s` be its physical time, `t` the nominal physical time, `v₀` the nominal velocity, and `Δ` a bound on `|s − t|`.  The projection `D` sends state deviations to `δx − v₀ δt`.  The prediction is `c_pos + P r`, where `P` is the stored product of `D` and `L`.  For `e = L r + ζ`, [the knot projection](Knot.lean) gives

`|D e − P r| ≤ |D B| δ + |D| |I − B C| ζ̄ + |D L − P| ρ`.

The script adds `dvᵢ Δ + Aᵢ Δ²/2` in component `i`, where `dvᵢ` bounds the velocity error at `s` and `Aᵢ` bounds the acceleration throughout the shift.  [The time-shift theorem](Time.lean) uses forward right derivatives for either order of `s` and `t`.  The motion and its acceleration bound must extend through the shift, including any part past the last knot.

In normalized units, at radii at least `b > 0`, the magnitude of the modeled acceleration is at most `g(b) = b⁻²(1 + 6 |J2| b⁻²)`.  In each coordinate the J2 factor contains `d − 5 z²/r²` with `d = 1` or `3`, of magnitude at most 4.  Let `a` be the per-axis bound on external acceleration, `b₀` the lower radius at the knot, and `V` a bound on the absolute radial velocity there.  Using `A = g(b₀/2) + √3 a`, the script requires `loss = V Δ + A Δ²/2 < b₀/2`.  The theorem `radius_lower` applied to displacement along the radial direction at the knot gives `b = b₀ − loss` as a lower bound throughout the shift.  Let `Xᵢ` and `Uᵢ` bound the absolute position and velocity coordinates at the knot.  The absolute position coordinate throughout the shift is at most `Yᵢ = Xᵢ + Uᵢ Δ + A Δ²/2`.  The script uses `Aᵢ = g(b) min(1, Yᵢ/b) + a`.

### Orbit and results

The orbit has semimajor axis 7,000 km, eccentricity 0.001, inclination 98°, ascending node 30°, argument of periapsis 40°, and true anomaly 10°.  The field includes the point mass and J2.  The three formulations use different independent variables.

| Field | State | Independent variable |
|---|---|---|
| `cart` | Position, velocity, and `u = 1/r` | Physical time `t` |
| `sb` | Sperling–Burdet variables with the total energy as a state | `s` with `dt = r ds` |
| `ea` | The same variables scaled by `λ`, with `λ` as a state | `τ` with `dt = λ r dτ` |

The checkpoint is the first nominal knot at or past the requested day.  For `ea` these knots occur after 466, 1,396, and 3,256 steps at days 1.00186, 3.00123, and 7.00002.  At each knot the script integrates the center and all 64 corners in Cartesian coordinates to the same physical time.  Extent is the largest distance from the sampled center.  Error is the largest distance between a sample and its own affine prediction.  Remainder is the Euclidean norm of the component bounds.  The ratio is the largest absolute error divided by its bound over all samples and coordinates.  A ratio above one fails the test.

| Half-widths per axis | Day | Extent (km) | Error (m) | Remainder (m) | Ratio |
|---|---:|---:|---:|---:|---:|
| 10 m, 1 mm/s | 1 | 4.959 | 1.743 | 2.106 | 0.909 |
| | 3 | 14.681 | 15.412 | 18.978 | 0.887 |
| | 7 | 34.351 | 84.088 | 114.849 | 0.867 |
| 10 m, 1 cm/s | 1 | 9.025 | 5.761 | 7.059 | 0.899 |
| | 3 | 26.653 | 50.801 | 64.328 | 0.873 |
| | 7 | 62.392 | 277.287 | 441.216 | 0.816 |
| 100 m, 10 cm/s | 1 | 90.256 | 576.069 | 720.181 | 0.889 |
| | 3 | 266.528 | 5,080.135 | 7,582.843 | 0.787 |
| | 7 | | | Rejected after 4.2503 days | |

The `cart` runs stopped after 0.0672, 0.0542, and 0.0336 days in box order.  The `sb` remainders at the first checkpoint were 22.1 m, 74.0 m, and 10.84 km.  The runs stopped after 3.7563, 3.1634, and 1.4771 days.  At equal fictitious time the first box had a position bound of 1.96 km in `sb` and 46 m in `ea` at the first checkpoint.  In `ea` the two-body frequency is one for every energy, and differences in physical time accumulate in a state that the field never reads.

A separate test compares each of the 14 coordinates at equal `τ` with its affine form, at 0.5, 1, 3, and 7 days.  Over the eleven completed checkpoints the largest ratio was 0.324 in `λ`, and the largest in any other component was 0.137.  The third box retained the first three results when the run stopped.

### Bounded acceleration

For the 10 m and 1 cm/s box the sampler tries both `a sign(v)` and `−a sign(v)` at every corner, holding each vector constant for one Cartesian step.  The estimates allow a separate disturbance in each equation up to its transformed bound.  The `ea` calculation includes the whole comparison bound in step 7.  The variant `ea+g` carries the first term `h W` as a separate signed generator for each nonzero row of each segment.  It maps earlier generators by `M(h)` before taking magnitudes.  The remaining terms and the errors of these products enter the box.  The number of generators grows linearly with the segment count, and the total work to map them grows quadratically.

| Per-axis bound (m/s²) | Day | Sample error (m) | Box remainder (m) | Signed remainder (m) |
|---|---:|---:|---:|---:|
| 10⁻⁷ | 1 | 1,694.6 | 5,874.1 | 1,951.9 |
| | 3 | 15,159.6 | 54,795.7 | 17,427.7 |
| | 7 | | Rejected after 4.0160 days | Rejected after 5.3489 days |
| 10⁻⁸ | 1 | 169.6 | 590.9 | 199.0 |
| | 3 | 1,517.1 | 5,407.6 | 1,780.3 |
| | 7 | 8,280.0 | Rejected after 5.9874 days | 11,589.7 |
| 10⁻⁹ | 1 | 17.9 | 63.1 | 24.4 |
| | 3 | 160.2 | 585.9 | 226.2 |
| | 7 | 874.9 | 4,020.3 | 1,363.2 |

The signed generators retain the dependence of several coordinates on one past disturbance term.  They still allow independent choices across the equations driven by the same acceleration.  [Decision 5](#open-decisions) concerns how to represent these choices in the program.

## The regularized field of the first user

With `μ` the gravitational parameter, `R` the disturbing potential of the zonal harmonics, `P = ∇R`, and `λ = (2μ/r − v² + 2R)^(−1/2)`, the state is `x`, `y = dx/dτ = λ r v`, `r`, `σ = dr/dτ`, `λ`, the Laplace vector `ε = ((v² − μ/r) x − (x·v) v)/μ`, the time `t`, and `ρ = 1/r`, with `dt = λ r dτ`:

| Equation |
|---|
| `x' = y` |
| `y' = −x + λ² (2R x − μ ε + r² P)` |
| `r' = σ`,  `σ' = −r + λ² (μ + 2R r + r (x·P))` |
| `μ ε' = 2 (y·P) x − (x·P) y − (x·y) P` |
| `λ' = 0`,  `t' = λ r`,  `ρ' = −σ ρ²` |

For J2, `R = k ρ³ (1/3 − z² ρ²)` with `k = (3/2) J2 μ Re²`, and `r² P`, `r (x·P)`, and the products with `P` are polynomials in `x`, `y`, and `ρ`.  The total energy `−1/(2λ²)` is conserved, which gives `λ' = 0`.  The state is redundant: `r = |x|`, `ρ r = 1`, and the definitions of `σ`, `λ`, and `ε` hold on every true motion, and the field is any polynomial that agrees with the motion there.  An acceleration `w` outside the field enters as a defect of each equation, linear in `w`: `λ³ (y·w)` in `λ'`, `λ² (y·w) y + λ² r² w` in `y'`, `λ² (y·w) σ + λ² r (x·w)` in `σ'`, and `2 (y·w) x − (x·w) y − (x·y) w` in `μ ε'`.  The first user bounds these from a bound of `|w|` and the tube, which gives `W`.

## Target, memory, and cost

The target is a WebAssembly module with its file theorem, and the C translation and the AArch64 forms follow when a user needs them.  The work of a segment is dominated by the Jacobian's enclosure: each term of the field's table costs products of polynomials with interval coefficients, `N²` interval multiplications each, once for the value and once for each state that the term reads.  The prototype took about 26 ms per undisturbed segment of `ea` with `n = 14` and `N = 17` coefficients on one CPU of a DGX Spark.  The first day took 466 segments at `h = 0.2`.  The compiled program's cost is unmeasured.

## Tests

[The focused tests](../../../tests/flow/check.py) cover an endpoint sum with lost low bits, the comparison series against rational arithmetic, the cubic field, a transformed disturbance that grows over the segment, signed transport across two steps, and both signs of the physical time shift on a tilted circular orbit.  [The orbital tests](../../../tests/flow/width.py) compare sampled positions at nominal knot times, all state components at equal transformed time, and the two methods of carrying disturbances.  Rejections preserve earlier checkpoints.  A sample outside its bound fails the run.

```sh
uv run tests/flow/check.py
uv run tests/flow/width.py 1 3 7
uv run tests/flow/width.py contained 0.5 1 3 7
uv run tests/flow/width.py disturbed 1 3 7
```

The proposed program tests require an independent multiple-precision oracle to integrate sampled initial states of `X₀` with sampled disturbances and check T1 and T2.  The planned fields include a linear system with a closed-form flow, the scalar equations of the trajectory checker as fields of dimension 1, two-body motion in `ea`, whose flow follows from Kepler's equation, and the J2 field.  The planned cases include a field with a conserved state, a disturbance on one component, a radius below the bound, a candidate with a jump at a knot, a candidate far from every solution, and each invalid input.  Mutation tests should detect omission of the tube in the Jacobian, the disturbance, the jump at a knot, or the test of `η`.

## What lies outside the theorems

The real theorems assume the field identities and bounds.  Relating the redundant orbit equations to a physical trajectory, bounding omitted acceleration, and establishing the hypotheses with binary64 arithmetic remain separate tasks.  The box theorem does not cover the signed update.  The proposed program theorems permit rejection of the first segment on every valid input, so the program tests also need minimum accepted horizons and maximum widths.  The parameters, the matrix `A₀`, and the remainder `δ₀` of the initial set are the caller's, as is the agreement of the redundant states with their definitions at the initial time.

## Open decisions

1. The location `Library/Numerics/Flow` and the name of the family.
2. The field as a table that the program interprets, with one proof for every field, or one compiled program for each field with [`enclosure_def`](../Interval/README.md).  The draft takes the table.
3. The matrices `M`, `B`, and `C` computed inside the program in binary64, as the draft has them, or given by the caller with the candidate.
4. The field `ea` for the first user, on the evidence of the table.
5. The remainder as one box in the coordinates of the initial time, as the method above has it, or with signed generators for the disturbance, which the measurements favor.  With generators, the disturbance may enter the model as a box on each equation, or as a polynomial matrix applied to an input in a box, which would give one generator for each axis of the input and keep the relation among the equations.
6. Polynomials with interval coefficients as endpoint intervals, as in the trajectory checker, or in midpoint–radius form, as in the prototype.
7. The candidate from the caller alone, or a second entry that computes the candidate by Taylor series in binary64 and then checks it.

## References

1. R. J. Lohner, "Enclosing the solutions of ordinary initial and boundary value problems," in *Computerarithmetic: Scientific Computation and Programming Languages*, E. Kaucher, U. Kulisch, and C. Ullrich, editors, Teubner, 1987.
2. E. L. Stiefel and G. Scheifele, *Linear and Regular Celestial Mechanics*, Springer, 1971.
3. C. A. Burdet, "Theory of Kepler motion: the general perturbed two body problem," *Zeitschrift für angewandte Mathematik und Physik* 19, 1968.
4. N. S. Nedialkov, K. R. Jackson, and G. F. Corliss, "Validated solutions of initial value problems for ordinary differential equations," *Applied Mathematics and Computation* 105, 1999.
