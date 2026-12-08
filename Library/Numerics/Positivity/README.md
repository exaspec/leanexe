# Positivity of piecewise polynomial fields

This family checks that a field given on patches, each a polynomial in one or two local variables, lies at or above a threshold at every point of every patch, and returns either a certified lower bound, a point at which the field lies below the threshold, or an inconclusive status.  It uses [the interval library](../Interval/README.md), `Polynomial.hornerI` of [the polynomial family](../Polynomial/README.md), and the interval polynomials of [the trajectory checker](../Trajectory/README.md).

## Problem and scope

A check at a fixed set of grid points holds at those points only.  This family certifies a property of a field over the continuous domain, and it takes positivity, the property for which the difference between a grid and the continuum is easiest to exhibit: a density, a concentration, or a water depth of a proposed flow field must stay at or above a threshold `δ` everywhere, and a field can be positive at every node of a grid and negative between them, as one example below is.

This family distinguishes the certified objects as follows.  The model is the field of patch `k`, the real polynomial `Σᵢ Σⱼ cᵢⱼ sⁱ rʲ` in the local variables `s ∈ [0, hx]` and `r ∈ [0, hy]`, whose coefficients are the real values of the binary64 words `c[k nx ny + i ny + j]`.  The computation is the program `check` in outward-rounded binary64 interval arithmetic, and the artifact is the WebAssembly module `positivity` with its C translation, which the verified compiler's theorems relate to the Lean program.  The placement of the patches in a domain, their agreement at shared edges, and the relation between the polynomials and the output of a network are outside the model: the check certifies the polynomials it is given.  A surrogate's output enters only through such a representation, for example a piecewise polynomial fit with a bound on its error, whose bound would become the threshold.

The scope is `1 ≤ nx, ny ≤ 2^16` coefficients in each variable, so degrees below `nx` and `ny`, any number of patches of equal sides `hx, hy > 0`, a uniform subdivision of each patch into `K × K` cells with `1 ≤ K ≤ 2^16`, and one finite threshold `δ` of either sign.  With `ny = 1` the field depends on `s` alone, and the layout is that of the candidates of [the trajectory checker](../Trajectory/README.md), so a candidate of that checker can be tested for positivity directly.

## Specification and algorithm

[The specification](Spec.lean) states the claim without the program.  `patchVal c nx ny k s r` is the field of patch `k` at `(s, r)` over the reals, and `patches c nx ny` is `c.size / (nx ny)`.  `Valid` is the input predicate: `0 < nx, ny ≤ 2^16`, a nonempty `c` whose length is a multiple of `nx ny`, finite coefficients, finite `hx, hy > 0`, `0 < K ≤ 2^16`, and a finite `δ`.  `CheckClaim` states, for a result `(status, L, k, s, r)`, the conditions of the following table.

| Status | Condition | Claim |
|---|---|---|
| 1 | Exactly when `Valid` fails | None |
| 0 | Every cell certified | `L` is finite, `δ ≤ L`, and `L ≤ patchVal c nx ny k' s' r'` for every patch `k'` and every `(s', r')` of `[0, hx] × [0, hy]` |
| 3 | A cell's corner refutes | `k` is a patch, `s` and `r` are finite with `0 ≤ s ≤ hx` and `0 ≤ r ≤ hy`, and `patchVal c nx ny k s r < δ` |
| 2 | Neither | None beyond a valid input |

[The program](Program.lean) tests the input and then visits the `K²` cells of each patch in one loop over the flat index `k K² + a K + b`.  The edges of a side `h` are 0 for the first, `h` for the last, and the rounded value of `h e / K` between.  For cell `(a, b)` of patch `k`, it encloses the field over the box of the cell's edge intervals `S × R` by Horner's rule twice, reading the coefficients in place: `rowI` encloses each row's polynomial in `r` over `R`, which gives a polynomial in `s` with interval coefficients, and `patchI` evaluates that polynomial over `S`.  The two loops perform the arithmetic of `Polynomial.hornerI` on the row's coefficients and of the trajectory checker's `evalI` on the rows' intervals, in the same order, without building either array, so that the check allocates nothing.  A cell whose interval is accepted, with a finite lower end at least `δ`, is certified, and `L`, which starts at the largest finite double, becomes the smaller of `L` and that lower end.  Otherwise the program evaluates the field's interval at the cell's lower corner with point intervals, and when that interval is accepted, its upper end lies below `δ`, and the corner is finite and inside the patch, it returns status 3 with the corner as the witness.  A failed cell that does not refute sets the status to 2, and the loop continues, so a later cell can still refute.

The proof depends on three details of the program.  The cells of rounded edges may overlap or leave an edge interval empty, and the proof uses only the exact first and last edges: by a discrete intermediate value argument, every point of `[0, h]` lies between two consecutive edges.  The test that the lower end is finite makes the update of `L` sound for a cell whose edge interval is empty, where no point of the cell gives the finiteness of the end.  The bounds on `nx`, `ny`, and `K` imply that `nx ny` and `K²` lie below `2^33`, so that the flat indices and the coefficient indices, under the memory premise that bounds arrays below `2^29` elements, never wrap in 64 bits.

## Theorems

| Theorem | Module | Statement |
|---|---|---|
| `check_master` | [Master](Master.lean) | The export `check` of `compiled.module`, called from a ready store whose `top` lies within the memory's cap, on any arguments, returns without a trap and without allocation a result that meets `CheckClaim`. |
| `check_claim` | [Proof](Proof.lean) | The Lean function `check` meets `CheckClaim` for coefficient arrays of fewer than `2^29` elements. |
| `check_bound` | [Master](Master.lean) | The generated allocation bound `compiled.check.bound x` is 0 for every argument `x`, so that `check_master` states the bound 0. |
| `patchI_encloses` | [Proof](Proof.lean) | For a patch whose coefficient indices do not wrap, the interval `patchI` over `S × R` encloses `patchVal` at every `(s, r)` that `S` and `R` enclose. |
| `rowI_eq`, `patchI_eq` | [Proof](Proof.lean) | The in-place loops equal `Polynomial.hornerI` of the row's array and `evalI` of the array of the rows' intervals. |
| `cell_of_mem` | [Proof](Proof.lean) | For `K > 0`, every point of `[0, h]` lies between the values of edges `a` and `a + 1` for some `a < K`, whatever the rounding of the edges between the first and the last. |
| `exists_bracket` | [Proof](Proof.lean) | For `f 0 ≤ τ ≤ f N` with `N > 0`, some `e < N` has `f e ≤ τ ≤ f (e + 1)`. |
| `loopInv_step` | [Proof](Proof.lean) | One cell preserves the loop's invariant: the status is 0, 2, or 3; `L` is finite and at least `δ`; with status 0 the field on every visited cell lies at or above `L`; and with status 3 the state holds a witness. |
| `valid_iff` | [Proof](Proof.lean) | The program's input test holds exactly when `Valid` holds. |
| `le_maxFloat` | [Proof](Proof.lean) | The value of every finite double is at most that of the largest finite double, the start of `L`. |

`check_claim` proves that `LoopInv` holds at every step of the loop by `LeanExe.Dialect.loop_induction`.  At its end, a point of patch `k` lies in cell `a` of the first side and cell `b` of the second by `cell_of_mem`, the flat index `k K² + a K + b` lies below the loop's bound, and `decode` computes `k`, `a`, and `b` from it, so the invariant's cell bound gives `L ≤ patchVal` at the point.  Status 0 thus certifies every point of every patch, including the boundary, and since it implies `Valid`, the box is nonempty and the claim is never vacuous.  `patchI_encloses` uses the trajectory checker's `PolyEncloses` and `evalI_encloses`: the row intervals enclose the coefficients of the real polynomial `Σᵢ qᵢ(r) Xⁱ`, whose value at `s` is the field.  The premises of the master theorem are those of `Verified.Master` with the bound 0: a ready store whose `top` lies within the memory's cap, which holds whenever the store records the module's cap of 65,535 pages, since a ready store's `top` lies within its pages and its pages number at most 65,535, and arguments represented in memory, which bounds the coefficient array below `2^29` elements.  The theorem therefore covers every input whose array fits in memory, whatever the number of cells.

The proof composes imported theorems: `Polynomial.hornerI_encloses`, `toNat_sub_one`, and `toNat_sub_two`; `LeanExe.Dialect.loop_congr`, `loop_induction`, and `build_get`; the trajectory checker's `evalI_encloses`, `allFinite_iff`, `finite_of_absBits`, and `zero_lt_iff_value`; the interval library's `make_sound`, `point_sound`, `fmin_value`, `le_iff_value`, and `lt_iff_value`; the proof kit's `F64PositiveOrder.value_le_iff` and `F64Order.absBits_toNat`; and `Verified.Master.of_trapFree` with the generated `compiled.check.trapFree`.  The theorems of the table and the lemmas of their modules are declared in this family.  Every theorem of the table depends on the axioms `propext`, `Classical.choice`, and `Quot.sound` alone.

## Evidence

[The family's check](../../../tests/positivity/check.py), `make positivity`, calls the compiled module in the Wasmtime host and evaluates each field exactly in rationals from the values of its coefficients.  It fails when a witness of status 3 lies outside the patches or where the field is not below `δ`, and when a bound of status 0 lies below `δ` or above the field's least value: the exact least value for the separable quadratics below, at the vertex of each variable clipped to the side, and the least value at the points of a 17 × 17 grid of each patch for the other fields, a test that can refute a bound but not prove it.  [The cases](../../../tests/TestSupport/Modules/Positivity.lean) of `make cases-positivity`, `make native-verified-positivity`, and `make baremetal-verified-positivity` compare the module in Wasmtime, its C translation compiled by CompCert, and that translation on bare-metal AArch64 under QEMU with native Lean on 36 inputs, among them every kind of malformed input, a subnormal side, signed zeros, a threshold one double above a constant field, the least subnormal threshold, and an overflowing field.

The main examples are the quadratic `q_m(x, y) = (x - 0.3)² + (y - 0.6)² + m` on the unit square, whose least value is `m` up to the rounding of its coefficients, with `δ = 0` unless the table states another threshold.

| Field | `K` | Status | Result |
|---|---|---|---|
| `q_0.1` | 16 | 0 | `L = 0.0422` |
| `q_0.1`, `δ = 0.05` | 64 | 0 | `L = 0.0858` |
| `q_0.01` | 64 | 2 | Too few cells for the margin |
| `q_0.01` | 128 | 0 | `L = 0.00294` |
| `q_0` | 64 | 2 | No margin |
| `q_-0.01` | 8 | 3 | Witness `(0.25, 0.625)`, field `-0.006875` |
| `q_-0.01`, `δ = -1` | 16 | 0 | `L = -0.0678` |
| `q_0.1` on four patches of side `1/2` | 8 | 0 | `L = 0.0594` |
| `q_-0.01` on four patches of side `1/2` | 8 | 3 | Witness in patch 1, field `-0.00609` |
| `q_-0.002` | 8 | 2 | Corners are the nodes of the grid of side `1/8` |
| `q_-0.002` | 16 | 3 | Witness `(0.3125, 0.5625)`, field `-0.0004375` |
| Logistic candidate of the trajectory checker, from `1/8`, 8 segments of `1/4`, `δ = 0.1` | 4 | 0 | `L = 0.125` |
| Taylor candidate of `u' = -u` from 1, 8 segments of `1/2`, 8 coefficients, `δ = 0.01` | 8 | 0 | `L = 0.0179`, least sampled value `0.0183` |
| Lines `1 - t` and `-1 + (t - 2)` of `u' = -u`, segments of 2 | 4 | 3 | Witness `t = 1.5`, value `-0.5` |

The field `q_-0.002` is positive at all 81 nodes of the grid of side `1/8`, with least node value `0.001125`, and negative near `(0.3, 0.6)`.  With cells of side `1/8`, whose corners are those nodes, the check cannot refute and returns status 2, which a grid check would have reported as positive.  With cells of side `1/16` it finds a corner with a negative value.  The decay candidate of two lines is the kind of failure that a positivity test exists for: each line is the Taylor polynomial of degree one of `e^{-t}` over a step of 2, the exact solution stays positive, and the candidate crosses zero at `t = 1`.

The certified bound converges to the least value at first order in the cell's side.  For `q_0.01` with `δ = 0`, `K` of 32 and 64 give status 2, and `K` of 96, 128, 256, and 512 give `L` of `0.000582`, `0.00294`, `0.00648`, and `0.00824`, so that `K (min q - L)` is `0.904`, `0.903`, `0.902`, and `0.901`.  The constant is `0.3 + 0.6`: on the cell of the least value, the product of the interval `S - 0.6` with `S` underestimates the least value by about `0.3` times the cell's side, and `(R - 1.2) R` by about `0.6` times it, so certifying a margin `m` takes about `0.9 / m` cells to a side and `0.8 / m²` cells per patch.  Sixty fields with random coefficients, one to four in each variable, one to three patches, and random sides, cell counts, and thresholds, gave 42 results of status 0, 5 of status 2, and 13 of status 3, each consistent with the exact values.

## Limits and follow-on

The theorem bounds no width and claims no completeness: a program that returned status 2 on every valid input, or a bound `L = δ` with every cell certified, would meet `CheckClaim`, and only the tests show how close `L` comes to the least value and how often the check returns status 0 or 3.  A caller who passes a low `δ` to estimate the least value gets a sound lower bound of unknown distance from it.  Status 2 has four causes that the result does not distinguish: cells too large for the margin, a field whose least value equals `δ`, which the check cannot refute and in general cannot certify, a field below `δ` only between the cells' corners, and intervals that overflow.  The claim does not mention `K`, and a larger `K` need not certify or refute a field that a smaller one certifies or refutes, since the rounded edges of the two subdivisions need not nest.  Status 0 with `δ = 0` certifies a nonnegative field, and a positive field needs a positive `δ`, such as the least subnormal.  The natural interval form does not use the slope of the field across a cell.  A centered form with enclosures of the two partial derivatives, as the polynomial family's `centered` provides in one variable, would make the overestimate second order in the cell's side, and an adaptive subdivision that splits only the cells that fail would replace the uniform `K × K` cells.  With `ny = 1` the check still visits `K²` cells, `K` times more than the one-dimensional field needs.

The model is the real values of the binary64 words.  A side of 0.3 is the box `[0, fl(0.3)]`, which ends about `1.1e-17` short of 0.3, and a coefficient of 0.1 is `fl(0.1)`, so a field that a user defined with decimal data is certified as rounded.  A witness of status 3 lies below `δ` in exact arithmetic.  An evaluation of the polynomial in binary64 at the witness can miss a margin near the rounding error, so the family's check evaluates witnesses in rationals.

The check composes with an error bound on a surrogate without a further theorem: when every value of a function `u` lies within `e` of the field on a patch, status 0 with `δ = e` gives `u ≥ 0` there.  The trajectory checker returns such bounds, one per segment, so the largest returned bound as the threshold would certify that every solution of its ODE from the initial interval stays nonnegative.  With a single threshold for all patches, the threshold must be the largest bound, and a threshold per patch would allow each patch its own bound.

The next step within the family is the centered form.  For the quadratic examples, whose second derivatives are 2, an overestimate of second order would by estimate cut the cells that a margin of `0.01` needs from about `10^4` per patch to about `10^2`.
