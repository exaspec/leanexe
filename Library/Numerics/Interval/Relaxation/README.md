# Certified tanh linear relaxations

This family certifies linear relaxations of tanh: the constructor `tanhRelax` returns parallel lines that bound tanh on a binary64 interval, and the checker `tanhCheck` certifies proposed lines on a partition.  [The affine forms](../AffineForms/README.md) and [the CROWN bound](../Crown/README.md) use them.

## Problem and scope

CROWN bounds a network by affine functions of its input, and at each activation `σ` it replaces the function on the interval `[l, u]` of the preactivation by two lines with `αᴸ z + βᴸ ≤ σ(z) ≤ αᵁ z + βᵁ`.  For tanh, which is convex below 0 and concave above, the usual lines are tangents and chords of the convex or concave piece, and an interval that crosses 0 needs a combination of them or a partition.  Coefficients computed in floating point rounded to nearest can make a line meant to touch tanh cross it by a rounding error, and the certificate then depends on a false inequality.  This family accepts coefficients proposed from outside only after it checks the global inequality.

The certified objects are a constructor that returns a relaxation of tanh on a binary64 interval `[l, u]` together with the proof that it holds at every real point of the interval, and a checker that certifies proposed coefficients on `[x₀, x_k]` with a partition `x₀ ≤ x₁ ≤ … ≤ x_k` supplied as a certificate.  The function is the real `tanh` of Mathlib; the coefficients and the partition are binary64 words read as their exact values.  No network, affine form, or backward pass enters.

The family is in `Library/Numerics/Interval/Relaxation`, namespace `Library.Numerics.Interval.Relaxation`, registered module `librelax`.  It computes with [the interval library](../README.md), its `tanhI`, and `tanhVal` and `tanhSlope` of [the jet family](../Jets/README.md), whose enclosure lemmas it reuses.

## Specification and algorithm

[The specification](Spec.lean) states the global inequality as `Relaxes l u aL bL aU bU`: at every real `z` with `l ≤ z ≤ u`, `aL z + bL ≤ tanh z ≤ aU z + bU`.  The real fact that both programs use is that `g(z) = tanh z − α z` has the derivative `1 − tanh² z − α`, so it is nondecreasing where `α ≤ tanh'` and nonincreasing where `tanh' ≤ α` (`gap_monotoneOn`, `gap_antitoneOn`), and elsewhere it equals `g(a) + (tanh' ξ − α)(z − a)` for some `ξ` of the cell by the mean value theorem (`gap_mean_value`).

[The program](Program.lean) builds the relaxation of `tanhRelax l u` from parallel lines.  `slopeOn l u` is `1 − y²` for the interval `y` of `tanh` on `[l, u]`, clamped to `[0, 1]`; its lower end `α` is at most `tanh'` on the whole interval.  `gapAt α x` encloses `tanh x − α x`; the lower intercept is the lower end of `gapAt α l` and the upper intercept the upper end of `gapAt α u`.  Since `g` is nondecreasing on `[l, u]`, `α z + βᴸ ≤ g(l) + α z ≤ tanh z` and `tanh z ≤ g(u) + α z ≤ α z + βᵁ` at every `z` of the interval (`relaxes_parallel`).  This is the relaxation of S-shaped activations by lines of the least slope on the interval; it holds on any interval, whether or not it crosses 0, and it is looser than tangent and chord lines on an interval inside one curvature piece.

`tanhCheck x aL bL aU bU` certifies a proposal cell by cell.  On `[a, b] = [xᵢ, xᵢ₊₁]` it computes the interval `s = slopeOn a b` of `tanh'`.  For the lower line, when `aL ≤ s.lo` the difference `g` is nondecreasing and the check is `bL ≤` the lower end of `gapAt aL a`; when `s.hi ≤ aL` it is nonincreasing and the check uses the end `b`; otherwise the check uses the mean-value form `gapMV aL a b = gapAt aL a + (s − aL)·([a, b] − a)`.  The upper line mirrors these tests with the upper ends.  Near a point where a line touches tanh, the factor `s − α` of the mean-value form is of the order of the cell width, so the slack that a touching line needs shrinks with the square of the width.  The result is 0 when every cell passes, 2 when a cell does not, and 3 for invalid input: fewer than 2 nodes, a nonfinite node or coefficient, or nodes out of order.  Status 2 is no proof that the proposal is false, since a true proposal whose lines touch tanh, or whose cells are too wide, also gets it.  `tanhRelax` returns 0 with the coefficients, 1 when an interval operation is rejected, and 3 unless `l` and `u` are finite with `l ≤ u`.

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `tanhRelax_master` | [`Master.lean`](Master.lean) | The export `tanhRelax`, called on any floats `l` and `u`, returns without a trap and without allocating a relaxation that `TanhRelaxSpec` describes: status 3 exactly unless `l` and `u` are finite with `l ≤ u`; for status 0, finite coefficients of parallel lines whose slope is at most `1 − tanh² z` at every `z` of `[l, u]`, with `Relaxes l u aL bL aU bU`; status 0 for finite `l ≤ u` of magnitude at most `2^500`. |
| `tanhCheck_master` | [`Master.lean`](Master.lean) | The export `tanhCheck`, called on any array `x` and floats, returns without a trap and without allocating a status that `TanhCheckSpec` describes: 0, 2, or 3, with 3 exactly for input that is not `ValidCheck`, and 0 only when `Relaxes x₀ x_k aL bL aU bU` holds and the input is valid. |
| `tanhRelax_spec`, `tanhCheck_spec` | [`Proof.lean`](Proof.lean) | The same relations for the Lean functions. |
| `tanhCheck_tanhRelax` | [`Proof.lean`](Proof.lean) | An accepted `tanhRelax l u` passes `tanhCheck` on the partition `[l, u]` with status 0. |
| `tanhRelax_parts` | [`Proof.lean`](Proof.lean) | An accepted `tanhRelax l u` has the slope `(slopeOn l u).lo` and the intercepts `(gapAt α l).lo` and `(gapAt α u).hi`. |
| `lowerOk_sound`, `upperOk_sound` | [`Proof.lean`](Proof.lean) | A cell that passes the check of a lower or upper line satisfies the inequality at every point of the cell. |
| `relaxes_parallel` | [`RealProof.lean`](RealProof.lean) | If `α ≤ 1 − tanh² z` on `[l, u]`, `βᴸ ≤ tanh l − α l`, and `tanh u − α u ≤ βᵁ`, then the parallel lines relax tanh on `[l, u]`. |
| `gap_monotoneOn`, `gap_antitoneOn`, `gap_mean_value` | [`RealProof.lean`](RealProof.lean) | The monotonicity of `tanh z − α z` by the sign of `tanh' − α`, and its mean-value form. |
| `mem_cell` | [`RealProof.lean`](RealProof.lean) | A point between the first and the last node of a nondecreasing partition lies in one of its cells. |
| `librelax_file`, `librelax_file_decode` | [`File.lean`](File.lean) | `build/verified/librelax.wasm` holds the encoding of `compiled.module` and decodes to the module of `compiled.bytes`. |

An array in the module's memory has fewer than `2^29` elements, so the master theorems have no size hypothesis.  The compiler's allocation bound of both exports is 0, so neither theorem needs free memory.  Every theorem of the table reports only `propext`, `Classical.choice`, and `Quot.sound` under `#print axioms`.

The proofs take the enclosures from the interval library: `encloses_tanhVal` and `encloses_tanhSlope` of the jet family give `slopeOn_contains`, and `encloses_sub`, `encloses_mul`, `encloses_add`, and `encloses_point` give `gapAt_contains` and `gapMV_contains`.  The float comparisons of the checks become real inequalities through `le_iff_value`.  `lowerOk_sound` and `upperOk_sound` follow the three branches of the check, using Mathlib's `monotoneOn_of_deriv_nonneg` and `antitoneOn_of_deriv_nonpos` for the first two and `exists_hasDerivAt_eq_slope` for the mean-value form.  `tanhCheck_spec` turns the checks of the loops into statements about every cell and places each point of `[x₀, x_k]` in a cell with `mem_cell`.  The acceptance proof of `tanhRelax` applies the polynomial family's `Bounded` to `tanhVal`, `tanhSlope`, and `gapAt`, with `|α| ≤ 1` and `|l|, |u| ≤ 2^500`.  `tanhCheck_tanhRelax` holds because the checker's first branch evaluates on the cell `[l, u]` the same intervals from which the constructor took its coefficients.

## Evidence

The commands below ran on an AArch64 Linux host with Lean v4.36.0 and Wasmtime 44.

```sh
lake build Library.Numerics.Interval.Relaxation.Master Library.Numerics.Interval.Relaxation.File
make emit-librelax file-librelax cases-librelax relax
make native-verified-librelax baremetal-verified-librelax   # with CCOMP, CLIGHTGEN, CCOMP_STDLIB of CompCert for AArch64
make layout doc-links
```

[The cases](../../../../tests/TestSupport/Modules/Relax.lean) compare the module with native Lean on 13 calls of `tanhRelax`, on intervals across 0, a point, the saturated range of either sign, signed zeros, subnormal ends, magnitudes near `2^500` and the largest finite values, reversed ends, and NaN or infinite ends, and on 10 calls of `tanhCheck`: the constructor's output, a raised intercept, a false chord, a certified chord with slack on 16 cells, repeated nodes, and invalid partitions and coefficients.  Neither export allocates.  `make native-verified-librelax` runs the cases on the C translation compiled with CompCert and `make baremetal-verified-librelax` on bare metal under QEMU's AArch64 virt machine.

[The family's check](../../../../tests/relax/check.py), `make relax`, encloses tanh at rational points by the Taylor series of exp with a Lagrange remainder, by `q − q³/3 ≤ tanh q ≤ q` near 0, and by `1 − 2^-56 ≤ tanh q ≤ 1` beyond 20.  It calls `tanhRelax` on 135 intervals, of which 130 were accepted and 5 reported invalid.  For each accepted result it checks finite parallel lines, the slope against the least `tanh'` at the ends, and the intercepts against tanh at the ends, which together give the relaxation, and it passes the result to the compiled `tanhCheck` on `[l, u]`, which certified all 130.  The gap between the two lines exceeded the exact gap of the parallel relaxation of the same slope by at most `1.22e-15`, and the slope lay below the least `tanh'` by at most `1.14e-15`.  Five proposals that are false at a stated point, proved false by the enclosure of tanh, all got status 2:

| Proposal | Partition | False at | Status |
|---|---|---|---|
| `tanhRelax` on `[-1, 2]` with the lower intercept raised by `2^-10` | `[-1, 2]` | `z = -1` | 2 |
| Chord of `[0, 2]` as an upper line | 4 cells | `z = 1` | 2 |
| Tangent `z` at 0 as a lower line on `[-1, 2]` | 24 cells | `z = 1` | 2 |
| Chord of `[-2, 0]` as a lower line | 8 cells | `z = -1` | 2 |
| Upper line `z` on `[-1, 0]` | 16 cells | `z = -0.5` | 2 |

The check requires status 3 on seven invalid inputs: a single node, decreasing nodes, a NaN or infinite node or coefficient, and an empty partition.  The check measures the checker's power with chord and tangent relaxations of three curvature pieces, computed in binary64 without rounding control and widened by a slack `δ` added to the upper intercept and subtracted from the lower: the table gives the least `δ = 2^-j`, for even `j`, that each partition of equal cells certifies.  These are the lines that a producer of CROWN relaxations proposes, and the slack stands for the margin that such a producer would add to its rounded coefficients.

| Piece and lines | 1 cell | 4 cells | 16 cells | 64 cells |
|---|---|---|---|---|
| Concave `[1/4, 2]`: chord below, tangent at the midpoint above | none | `2^-2` | `2^-8` | `2^-12` |
| Convex `[-3, -1/2]`: tangent at the midpoint below, chord above | none | `2^-4` | `2^-8` | `2^-12` |
| Concave `[1/2, 6]`: chord below, tangent at the midpoint above | none | `2^-2` | `2^-8` | `2^-14` |

Each fourfold refinement lowers the least slack by a factor of 16 or 64, where the second-order behavior of the mean-value form predicts 16 and the table resolves `δ` only to factors of 4.  The tangent touches tanh at the midpoint, so no partition certifies it without slack.  The target then corrupts the results in two ways, a status 2 of `tanhCheck` reported as 0 and the slope of `tanhRelax` raised by `1/8`, and fails unless the check detects each; the runs found 396 and 382 violations.

## Limits and follow-on

`TanhRelaxSpec` states no tightness: the lines `z ↦ −1` and `z ↦ 1` meet it, because the library has no theorem that bounds the width of `tanhI`.  `tanhRelax_parts` states which enclosures the coefficients come from, for the Lean function, and the check measures their distance from the exact parallel relaxation.  `TanhCheckSpec` states no completeness: no theorem states that a proposal with a positive margin is certified on a fine enough partition, and `tanhCheck_tanhRelax` covers only the constructor's own lines on one cell.  A line that touches tanh is in general not certified, since outward rounding cannot confirm an equality, so a producer of tangent lines must add a slack such as those of the table.  The partition is a certificate that the caller chooses; the checker neither refines cells nor searches for them.

The constructor returns parallel lines, which hold on any interval but are looser than chord and tangent lines inside one curvature piece; such lines enter through the checker.  [The affine forms](../AffineForms/README.md) propagate forms through tanh with `tanhRelax`, and [the CROWN bound](../Crown/README.md) performs the backward substitution with the sign split of the relaxation's lines; both lie outside this family.

## References

- [Ryan Hsiang, Robert Joseph George, and Anima Anandkumar, Function-Space Certification for Neural Operators, arXiv:2611.09038v1, 6 November 2026, Section 2.4 and Appendix D.3](https://arxiv.org/abs/2611.09038v1)
