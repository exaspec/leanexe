# Flow enclosure requirements

This draft awaits discussion.  The lemmas of the model are proved over the reals in [the segment](Segment.lean), [the knot](Knot.lean), [the step](Step.lean), and [the horizon](Chain.lean) modules, and no program or independent review exists.  [The measurements](#measurements) come from [an unproved prototype](../../../tests/flow/width.py), and [the open decisions](#open-decisions) await the author.  [The journal](journal.md) records the forms that the measurements and the proofs rejected.

## Purpose and scope

The program checks a piecewise polynomial candidate for one solution of a system `x' = F(x)` in `ℝⁿ`, whose field `F` is a polynomial, and returns bounds that hold for every solution from a set of initial states.  The system may carry a disturbance: the theorems cover every function whose derivative lies within a stated box of `F(x)` at every time.  For each segment of time the program returns a bound on the distance between the candidate and every such solution, component by component, and at each knot it returns an affine form: the state as the candidate's value, plus a matrix applied to the parameters of the initial set, plus a remainder in a box.

The family extends [the trajectory checker](../Trajectory/README.md) from a scalar field and one Grönwall estimate over the whole horizon to a vector field and a set of solutions carried through the linearized flow.  A Grönwall estimate with a Lipschitz constant grows as `exp(K t)`.  For two-body motion the Jacobian of the field has the real eigenvalue `√(2μ/r³)` at every point, which is `√2 n` on a circular orbit of mean motion `n`, so such an estimate grows by at least `exp(2π√2)`, about 7,200, in one orbit, while the distance between two orbits grows linearly.  This family applies Grönwall's reasoning inside one segment, where it costs a factor near 1, and carries the set between segments by a matrix that the program checks.

The first user is orbit propagation under the Earth's point mass and zonal harmonics with a bounded acceleration outside the model, for screening, event windows, and the avoidance authorizer, which now take Kepler orbits and a padding from the caller.  That user needs its own requirements: the conversion of a box of positions and velocities to the state of [the regularized field](#the-regularized-field-of-the-first-user), the bound of the disturbance in that state, and the passage from the fictitious time to the physical time.  This document covers the checker of a polynomial field and records the measurements that fix the field of the first user.

## The model

A field of dimension `n` is a table of terms.  Term `j` has a component `i_j < n`, a binary64 coefficient `c_j`, and exponents `e_j ∈ ℕⁿ`, and `F_i(x)` is the sum over the terms of component `i` of `c_j Π_m x_m^(e_j,m)`, with the real values of the coefficients.  The horizon is `S` segments of length `h`, and a disturbance bound `W_k ∈ ℝⁿ` with nonnegative entries belongs to segment `k`.

`Solves F W x T` states that `x : ℝ → ℝⁿ` has a derivative `x'(t)` within `[0, T]` at every `t` of `[0, T]`, and that `|x'(t) − F(x(t))|_i ≤ W_k,i` for every component `i` and every segment `k` whose closed interval of time holds `t`.  With `W = 0` the predicate states `x' = F(x)`.  The predicate asks nothing of `x' − F(x)` beyond the bound, so it covers every acceleration outside the field that the bound admits, of any dependence on the time and the state.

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
| `E` | For each segment that passed, the bounds `E_k,i` on `|x_i(k h + s) − p_k,i(s)|` over `s ∈ [0, h]` |
| `L`, `b` | For each knot reached, the matrix `L_k` of `n` rows and `m` columns and the vector `b_k` of the affine form |

`Valid` holds when the sizes agree, every value is finite, `h > 0`, the entries of `ρ`, `δ₀`, and `W` are nonnegative, and the radii are positive.  Status 1 occurs exactly when `Valid` fails.  With status 2 the outputs hold the segments before the first failure, and a segment fails when an interval operation is rejected, when a bound reaches its radius, or when the test of the knot's matrices fails.

## Method

For segment `k` the program holds a matrix `L_k` of `n` rows and `m` columns, matrices `C_k` and `B_k` of order `n`, and a vector `δ_k`, with `L_0 = A₀` and `C_0` and `B_0` the identity, such that every solution has `x(k h) = p_k(0) + L_k r + ζ` for the parameters `r` of its initial state and some `ζ` with `|C_k ζ| ≤ δ_k`.  The matrix `C_k` approximates the inverse of the linearized flow from the initial time, so `C_k ζ` is the remainder in the coordinates of that time, and `B_k` approximates the inverse of `C_k`.  A step computes in binary64, without proof, a polynomial matrix `M` with `M(0)` the identity that approximates the fundamental matrix of the linearization along `p_k`, by the recurrence of its Taylor coefficients from those of the Jacobian.  It also computes `L_{k+1}` and `B_{k+1}`, the rounded `M(h) L_k` and `M(h) B_k`, and `C_{k+1}`, an approximate inverse of `B_{k+1}`.  The interval computations that follow check them, so an error in them widens the bounds or fails the segment.

1. The residual `p' − F(p)` as polynomials with interval coefficients, in the manner of the trajectory checker, and its bound `R_p` on `[0, h]`, component by component.
2. The Jacobian of `F` on the tube `p(s) ± rad` as a matrix of polynomials with interval coefficients, and the matrix `Ā` that bounds its entries over the tube and the segment.
3. The matrix `R_M` that bounds the entries of `A M − M'` over the segment, for every matrix `A` of that enclosure.
4. The bound `ζ̄ = |B_k| δ_k + (η_k/(1 − η_k)) max_i (|B_k| δ_k)_i` of `|ζ|`, where `η_k < 1` bounds the row sums of `|I − B_k C_k|`, the box `e₀ = |L_k| ρ + ζ̄` of `x − p` at the segment's start, and `R = R_M e₀ + R_p + W_k`.
5. The bound `m = M̃ ρ + M̂ δ_k + M̌ ζ̄` of `M(s) (x − p)(k h)` on the segment, where `M̃`, `M̂`, and `M̌` bound the entries of `M(s) L_k`, of `M(s) B_k`, and of `M(s) (I − B_k C_k)`.
6. The bound `G = Σ_{j<J} Ā^j R h^(j+1)/(j+1)! + Ā^J u h^J/J!`, for a fixed `J ≥ 1`, where `u = rad + m`, the bound `E = m + G`, and the test `E < rad` in every component.
7. An interval bound `η_{k+1}` of the row sums of `|I − B_{k+1} C_{k+1}|`, the test `η_{k+1} < 1`, the vector `q = G + |p_k(h) − p_{k+1}(0)|`, and `δ_{k+1} = δ_k + |C_{k+1} (M(h) L_k − L_{k+1})| ρ + |C_{k+1} M(h) − C_k| ζ̄ + |C_{k+1}| q`.

The outputs of a knot are `L_k` and `b_k = ζ̄`, rounded outward.  All bounds are entry by entry, with no norm of a matrix except the row sums of steps 4 and 7.  A row of the Jacobian that is zero, as that of a conserved quantity carried as a state, then receives no remainder from the other rows, and [the measurements](#measurements) depend on this.  The second and third terms of `δ_{k+1}` have the size of the rounding errors of `L_{k+1}` and `C_{k+1}`, and the fourth maps the segment's bound and the candidate's jump to the coordinates of the initial time.

The proof of a step is elementary.  With `e = x − p` and while `e` stays within the tube, the mean value theorem gives `F_i(x) − F_i(p) = (A e)_i` for a matrix `A(s)` whose row `i` is the gradient of `F_i` at a point of the tube.  The function `Δ(s) = e(s) − M(s) e(0)` has `Δ(0) = 0` and `Δ' = A Δ + (A M − M') e(0) + (x' − F(x)) − (p' − F(p))`, so `|Δ'| ≤ Ā |Δ| + R`.  Induction on `J` from `|Δ| ≤ u` gives `|Δ(s)| ≤ G`, since each step compares `Δ` with a polynomial whose derivative bounds `|Δ'|`.  The set of times before which `e` lies in the tube is closed, and at such a time the bound `E < rad` and continuity extend it, so `e` stays in the tube.  The test is strict because the hypotheses say nothing of `F` outside the tube: for `F(y) = √(y − 1)` above 1 and 0 elsewhere, `p = 0`, `M = 1`, and `rad = 1`, the solution `1 + (s/2)²` from 1 leaves the tube, while `m = 1`, `G = 0`, and `E = rad`.

At a knot the identity `ζ = B (C ζ) + (I − B C) ζ` bounds the largest entry of `|ζ|` by `max_i (|B| δ)_i` plus `η` times that entry, which gives `ζ̄`.  The difference at the next knot is `M(h) e + Δ(h) + p_k(h) − p_{k+1}(0)`, and `C_{k+1}` maps its remainder against `L_{k+1} r` to `C_k ζ + C_{k+1} (M(h) L_k − L_{k+1}) r + (C_{k+1} M(h) − C_k) ζ + C_{k+1} (Δ(h) + p_k(h) − p_{k+1}(0))`.  The proof uses no inverse of a matrix, no fundamental matrix of the linearized system, and no regularity of `A(s)` in `s`.

## Theorems

| Code | Layer | Statement |
|---|---|---|
| M1 | Model | `Segment.enclosure`, the lemma of one segment: under the bounds of steps 1 to 6 as hypotheses over the reals, with the Jacobian's enclosure as a set of matrices that holds a mean-value matrix for every point of the tube, every function that solves the inclusion on the segment stays within `E` of `p`, with `x(s) − p(s) − M(s)(x(0) − p(0))` within the bound of step 6 at `s`. |
| M2 | Model | `abs_le_of_left_inverse` and `knot_step`, the lemmas of one knot: under `η < 1`, `|C ζ| ≤ δ` gives `|ζ| ≤ ζ̄`, and the remainder at the next knot meets the inequality of step 7 for every `L_{k+1}` and `C_{k+1}`. |
| M3 | Model | `Certificate.step`, the two joined: for every solution from the set of states at the start of a segment, the claims of M1 and M2 from the facts of the segment that mention no solution. |
| M4 | Model | `chain`, the induction over the segments, which is the model's form of T1 and T2: from the certificates of the segments, the inequalities of the knots, and the facts of `B` at the last knot, every function that solves the inclusion on the horizon from a state of `X₀` meets `|x(k h + s) − p_k(s)| ≤ m_k + G_k` on every segment and `|x(k h) − c_k − L_k r| ≤ b_k` at every knot. |
| T1 | Program | For status 0 or 2, every returned segment `k`, every `x` with `Solves F W x ((k + 1) h)` and `x(0) ∈ X₀`, every `s ∈ [0, h]`, and every component `i`: `|x_i(k h + s) − p_k,i(s)| ≤ E_k,i < rad_k,i`. |
| T2 | Program | For the same `x`, with `x(0) = p_0(0) + A₀ r + z₀`, `|r| ≤ ρ`, and `|z₀| ≤ δ₀`, and every returned knot `k`: `|x(k h) − c_k − L_k r| ≤ b_k` in every component, where `c_k` is `p_k(0)` for `k < S` and `p_{S−1}(h)` for `k = S`. |
| T3 | Program | With `W = 0`, a solution of `x' = F(x)` on `[0, (k + 1) h]` exists from every point of `X₀`, for every returned segment `k`. |
| T4 | Program | Status 1 occurs exactly for the inputs that fail `Valid`, and then the outputs are empty. |
| C1 | Compilation | The module's entry, called with the inputs, returns the outputs of the Lean program without a trap from a store with room for the generated allocation bound. |

M1 to M4 are proved.  [The example](Example.lean) proves that the hypotheses of M4 hold together for a horizon of two segments of a field with a nonzero Jacobian and a candidate with a nonzero residual, and that the bound of its first segment and the bound of the remainder at its last knot equal the quantities that they bound.  M1 takes the mean value theorem as a hypothesis on the set of matrices, so the proof that the term table's Jacobian supplies that set belongs to the program's layer, as do the proofs that the interval computations establish the certificates.  The theorems of the program, among them the existence of T3, have no proof.

T2 states that the flow is affine in the initial parameters up to `b_k`.  A user that holds a Gaussian distribution of `r` obtains from it a bound on the probability of a set of states at time `k h`: the probability under the Gaussian image `c_k + L_k r` of the set widened by `b_k`, plus the mass outside the box `|r| ≤ ρ`.  The same form gives the avoidance authorizer the effect of a burn as a linear map of `Δv` with a proved remainder.

## Measurements

[The prototype](../../../tests/flow/width.py) runs the method in binary64 with midpoint–radius arithmetic and padding for rounding, and carries the set at a knot in the form of step 7.  It establishes no theorem: the padding is conservative and unproved, the remainders of the initial sets are sampled, the passage to a fixed physical time is first order, and the tail of the series of step 6 is a bound in the row-sum norm added to every entry.  It ran three polynomial fields for the same motion, a satellite at 7,000 km with `e = 0.001` and `i = 98°` under the point mass and J2, from boxes of position and velocity errors on each axis.

| Field | State | Independent variable |
|---|---|---|
| `cart` | Position, velocity, and `u = 1/r` | The time `t` |
| `sb` | Sperling–Burdet variables with the total energy as a state | `s` with `dt = r ds` |
| `ea` | The same variables scaled by `λ`, with `λ` as a state | `τ` with `dt = λ r dτ` |

For each box the table gives the sampled extent: the largest distance, at the physical time of a knot, of 64 sampled trajectories, one from each corner of the box, from the center's trajectory.  For each field it gives the norm of the remainder `b` in position at that time.  The linear part `L r` over the corners is the method's value of the extent, and the remainder is its excess.  A run is rejected when a bound fails to fall below its tube radius.

| Box on each axis | Field | Day 1 | Day 3 | Day 7 |
|---|---|---|---|---|
| 10 m, 1 mm/s | Sampled extent | 4.96 km | 14.68 km | 34.35 km |
| | `ea` remainder | 0.56 m | 5.8 m | 85 m |
| | `sb` remainder | 31 m | 9.2 km | Rejected at 3.36 days |
| | `cart` remainder | Rejected at 0.058 days | | |
| 10 m, 1 cm/s | Sampled extent | 9.03 km | 26.65 km | 62.39 km |
| | `ea` remainder | 2.2 m | 22.5 m | 536 m |
| | `sb` remainder | 105 m | Rejected at 2.81 days | |
| | `cart` remainder | Rejected at 0.050 days | | |
| 100 m, 10 cm/s | Sampled extent | 90.26 km | 266.53 km | |
| | `ea` remainder | 237 m | 5.67 km | Rejected at 3.60 days |
| | `sb` remainder | 20.7 km | Rejected at 1.27 days | |
| | `cart` remainder | Rejected at 0.032 days | | |

The linear part agrees with the sampled extent to within the remainder in every row: the two differ by 0.3 m at day 7 for the first box and by 4 m at day 1 for the third.  A second test integrates the solution from each corner in the field `ea` for the same count of steps and compares its state with the affine form, component by component.  At 0.5 and 1 day the largest ratio of the difference to the remainder was 0.50, in the conserved state `λ`, whose remainder is twice its sampled initial value by construction, and at most 0.11 in the other components.  At 3 days the largest ratio was 0.50.

The Jacobian of `cart` depends on the position through the gravity gradient, so its enclosure over the tube has a width in proportion to the along-track extent of the set, and every remainder enters the velocity and with it the energy.  In `sb` the total energy is a state with a zero row in the Jacobian and takes no remainder, but orbits of different energy differ in frequency in `s`, the set spreads along the track at equal `s`, 2 km at day 1 for the first box, and the second-order terms of J2 over that spread accumulate.  In `ea` every orbit has frequency 1 in `τ`, which advances as the eccentric anomaly, so the set at equal `τ` stays within 105 m to day 7 for the first box, and the along-track extent lies in the time `t`, a state that the field reads nowhere.

The remainder of `ea` grows faster than the square of the time, since the program adds the absolute values of the remainders drawn back to the initial time and of their images, and the secular terms of J2 enlarge both.  The remainder scales with the square of the box: a box ten times as large in position and velocity gave 108 times the remainder at day 1.  A caller with a large box therefore divides it, as the avoidance authorizer divides its box of velocity changes, and the third box of the table, divided in ten along the energy, would behave as the second.

With a disturbance of at most `10⁻⁷` m/s² on each axis and the second box, the sampled trajectories, with the acceleration of largest effect that the sampler tries, lie 1.69 km farther from the center at day 1 than without it and 15.2 km at day 3.  The remainders of `ea` are 5.60 km and 53.4 km, a factor of 3.3 and 3.5 above the sampled effect, and the run is rejected at 3.65 days.  With bounds of `10⁻⁸` and `10⁻⁹` m/s² the factors at days 1 and 3 lie between 3.3 and 3.5, the first run is rejected at 5.5 days, and the second reaches day 7 with a remainder of 8.0 km against a sampled effect of 0.83 km.  The excess has the same cause as the growth above: a change of the energy at one time and the image of that change at a later time enter the remainder with their absolute values, which loses the cancellation between them.

A second form of the prototype carries the disturbance of each segment as signed generators, one for each equation with a nonzero bound, maps each generator by `M(h)` with its sign, and adds the absolute values of the images.  Its remainders at days 1 and 3 are 1.86 km and 16.6 km for `10⁻⁷` m/s² and 0.19 km and 1.67 km for `10⁻⁸` m/s², a factor of 1.1 above the sampled effect.  The runs are rejected at 4.87 and 6.85 days, since the set at equal `τ` still grows: the generators of the several equations enter as if one disturbance could push each equation its own way, and the box of the other remainders grows as in the runs without a disturbance.  The count of generators grows with the count of segments.  [Decision 5](#open-decisions) concerns these forms.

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

The target is a WebAssembly module with its file theorem, and the C translation and the AArch64 forms follow when a user needs them.  The work of a segment is dominated by the Jacobian's enclosure: each term of the field's table costs products of polynomials with interval coefficients, `N²` interval multiplications each, once for the value and once for each state that the term reads.  The prototype, in Python, takes about 57 ms for a segment of `ea` with `n = 14` and `N = 17`, and a day of the test orbit has 466 segments at `h = 0.2`.  The compiled program's cost is unmeasured.

## Tests

An oracle in Python, written apart from the program, integrates sampled initial states of `X₀` with sampled disturbances in multiple precision and requires every sample to satisfy T1 and T2.  The fields of the tests include a linear system with a closed-form flow, the scalar equations of the trajectory checker as fields of dimension 1, two-body motion in `ea`, whose flow follows from Kepler's equation, and the J2 field.  The cases include a field with a conserved state, a disturbance on one component, a radius below the bound, a candidate with a jump at a knot, a candidate far from every solution, and each invalid input.  The review lists wrong programs, among them a program that omits the tube from the Jacobian, one that omits the disturbance, one that omits the jump at a knot, and one that skips the test of `η`, with the cases that reject each.

## What lies outside the theorems

The theorems concern the polynomial system and the stated box of disturbances.  No theorem relates the field to a physical system, bounds the acceleration that the field omits, or states that the candidate is accurate: a poor candidate yields status 2 or wide bounds.  The theorems bound no width.  A program that returned status 2 on every input would satisfy them, and the tests with the oracle's margins cover that case.  The parameters, the matrix `A₀`, and the remainder `δ₀` of the initial set are the caller's, as is the agreement of the redundant states with their definitions at the initial time.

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
