# Adaptive validated panel covers

This subfamily places the cells of [Simpson's rule](../Simpson/README.md) adaptively for a polynomial integrand.

## Problem and scope

A validated quadrature can use a uniform partition of the domain, or subdivide cells until it can certify a bound on each.  A uniform mesh places as many cells where the integrand varies little as where it varies much, and the certificate of a refinement loop must prove two things besides the arithmetic: that the cells that the loop accepts cover the domain, and what the result encloses when the loop stops after its last permitted step.  The Conjunction demo of this repository proves both for its own integrand with an invariant of its march, `Demos.Conjunction.Adaptive.Covers`.

This subfamily proves both for the integral of a polynomial `p(x) = Σₖ c[k] xᵏ` over `[a, b]`.  `integrateAdaptive` advances from `a` to `b` within a budget of `fuel` steps, encloses each cell's integral by Simpson's rule with the certificate that it computes, closes the cover with one last cell when the budget ends first, and reports success only when an upward bound of the result's width is at most the tolerance.  Otherwise it returns the sound enclosure marked inconclusive.

## Specification and algorithm

[The program](Program.lean) keeps a state `(done, t, h, sum)`: a flag, the point `t` that the march has reached, a proposed cell length `h`, and an interval `sum`.  `simpsonCell c x y` encloses `∫ₓʸ p` by Simpson's rule on one cell, with the intervals of `p` at `x` and `y` and on an interval of the exact midpoint by the interval Horner rule, the bound of `|p⁗|` from the Simpson subfamily's `d4Bound`, and the upward bound of the remainder from its `cellError`.  Each step proposes `y = t + h`, or `y = b` when `t + h` does not lie below `b`; when `y` is finite with `t < y ≤ b` and the cell's interval is accepted with a width at most `tol (y - t) / (b - a)`, it adds the interval to `sum`, moves `t` to `y`, doubles `h`, and sets `done` when `y = b`; when the width exceeds that share but the cell is no longer than `2 (b - a) / fuel`, it accepts the cell and keeps `h`; otherwise it halves `h`.  With the lower bound on the cell's length, the march advances when the cells cannot meet the tolerance, at the length at which the budget still covers `[a, b]`.  The march starts from `h = (b - a)/8` and runs exactly `fuel` steps of `LeanExe.loop`, so it evaluates at most `fuel + 1` cells.  The budget bounds the work by construction, and no theorem states that count.  The input check limits `fuel` to `2^20`, which bounds the work of one call to `2^20 + 1` cells of at most `2^12` coefficients.  A larger budget is well-formed, and the input check classes it as invalid input.  When the march has not reached `b`, one last cell `[t, b]` closes the cover.

| Status | Meaning |
|---|---|
| 0 | Success: the result encloses `∫ₐᵇ p`, and an upward bound of its width is at most `tol`. |
| 1 | An interval left the finite range. |
| 2 | Inconclusive: the result encloses `∫ₐᵇ p`, and the upward bound of its width exceeds `tol`. |
| 3 | Invalid input: `a ≤ b` not finite and ordered, a tolerance that is not finite or is negative, a coefficient that is not finite, more than `2^12` coefficients, or a budget above `2^20`. |

[The proofs](Proof.lean) state the march's invariant `Covers`: `t` is finite with `a ≤ t ≤ b`, a set flag means `t = b`, and an accepted `sum` contains `∫ₐᵗ p`.  `accept_covers` shows that accepting any cell `[t, y]` with finite `y`, `t < y ≤ b`, and an accepted interval keeps the invariant, whatever the new proposed length, and `keep_covers` that keeping `t` and `sum` keeps it, whatever the new length.  The rule that chooses `y`, accepts or rejects the cell, and changes `h` appears in neither, so coverage and inclusion hold for every choice of the heuristic, and `marchStep_covers` and `march_covers` apply them to the program's rule.

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `integrateAdaptive_master` | [`Master.lean`](Master.lean) | The export `integrateAdaptive`, called from a ready store on any array `c`, words `a`, `b`, `tol`, and budget `fuel`, returns without a trap and without allocating an interval that satisfies `AdaptiveSpec`: status 0, 1, 2, or 3; status 3 exactly when the input is not `ValidAdaptive`; for status 0 or 2, valid input and finite ordered ends that enclose `∫ₐᵇ p` with no premise on the integrand; and for status 0, a width at most `tol`. |
| `integrateAdaptive_sound`, `integrateAdaptive_success`, `integrateAdaptive_status` | [`Proof.lean`](Proof.lean) | For the Lean function: the enclosure for statuses 0 and 2; for status 0, a width at most `tol`; the statuses. |
| `accept_covers`, `keep_covers`, `marchStep_covers`, `march_covers` | [`Proof.lean`](Proof.lean) | The invariant `Covers` under any accepted cell and any change of the proposed length, and for the program's march. |
| `simpsonCell_sound` | [`Proof.lean`](Proof.lean) | An accepted `simpsonCell c x y` of finite `x ≤ y` contains `∫ₓʸ p`, from the Simpson subfamily's `simpson_remainder`, `poly_smooth4`, `d4Bound_ge`, `midI_contains`, `cellValue_contains`, and `cellError_lower`. |
| `libadaptive_file`, `libadaptive_file_decode` | [`File.lean`](File.lean) | `build/verified/libadaptive.wasm` holds the encoding of `compiled.module` and decodes to the module of `compiled.bytes`. |

The closing cell adds `∫ₜᵇ p` to a sum that contains `∫ₐᵗ p`, and `intervalIntegral.integral_add_adjacent_intervals` joins them, so every result with status 0 or 2 encloses `∫ₐᵇ p` (`closing_sound`).  Status 0 requires an upward bound `outSub true hi lo` of the width at most `tol`, which `outSub_up` turns into a bound of the real width.  Status 0 does not require that the march reach `b` within the budget, since the enclosure is sound however the cover was built.  `#print axioms` reports `propext`, `Classical.choice`, and `Quot.sound` for every theorem of the table.

## Evidence

The 14 cases of [the case generator](../../../../tests/TestSupport/Modules/Adaptive.lean) give native Lean's result bit for bit in the Wasmtime host (`make emit-libadaptive file-libadaptive cases-libadaptive`), in the C translation (`make native-verified-libadaptive`), and on bare metal (`make baremetal-verified-libadaptive` with CompCert 3.18 for AArch64).  On an AArch64 Linux host, the static stack bound of the bare-metal check for `integrateAdaptive` is 1,024 bytes.

[The exact check](../../../../tests/adaptive/check.py) compares each result with the exact integral of the polynomial in Python's `fractions`.  Its 20 inputs cover a constant, `x⁴` with a tolerance met and a budget too small, a polynomial of degree 6 on `[-1, 2]` and on `[-3, -1]`, budgets of 0 and 1, an interval of length 0, the tolerances 0, `10^-300`, and the smallest subnormal, coefficients that overflow, and invalid ends, tolerances, coefficients, and budgets.  Of these, 6 returned status 0, 1 status 1, 6 status 2, and 7 status 3, every result with status 0 or 2 contained the integral, and every result with status 0 met its tolerance.

| Tolerance | `x⁴` on `[0, 1]` | Degree 6 on `[-1, 2]` |
|---|---|---|
| `10^-2` | 0, `5.38 × 10^-4` | 0, `3.06 × 10^-3` |
| `10^-6` | 0, `2.54 × 10^-7` | 0, `2.83 × 10^-7` |
| `10^-10` | 0, `6.21 × 10^-11` | 0, `4.06 × 10^-11` |
| `10^-12` | 0, `2.49 × 10^-13` | 2, `3.39 × 10^-12` |
| `10^-14` | 2, `2.39 × 10^-14` | 2, `8.86 × 10^-12` |
| 0 | 2, `8.96 × 10^-14` | 2, `8.95 × 10^-12` |

The table gives the status and the width of the result with a budget of `10^4` steps.  Below a tolerance of about `10^-13` the rounding of the cells' values limits the widths of their intervals, and the result has the width of about `fuel/2` cells of the minimum length.  For `x⁴` with the tolerance `10^-8`, budgets of 0, 2, 8, 32, and 128 steps gave the widths `1.67 × 10^-2`, `3.96 × 10^-3`, `4.07 × 10^-6`, `2.54 × 10^-7`, and `9.93 × 10^-10`, the last with status 0.  On an AArch64 Linux host with Lean v4.36.0 and Wasmtime 44, one call for the polynomial of degree 6 with the tolerance `10^-12` and a budget of `2^20` took 0.022 s in the Wasmtime host in the exact check, the median of three calls with process start and module load included.

## Limits and follow-on

The march covers polynomial integrands only, whose certificate the program computes.  A march over a caller's integrand would need a call to an evaluator, which the verified subset compiles only as a fixed function.  `AdaptiveSpec` states no acceptance: a program that returned status 1, or a sound wide interval with status 2, for every valid input would meet it, as would one that ignored the budget and the tolerance and returned one Simpson cell over `[a, b]`.  Success depends on the tolerance, the budget, and the interval Horner rule's overestimation.  An interval of length 0 with the tolerance 0 receives status 2, since the upward bound of the width 0 is the smallest subnormal.  The heuristic halves and doubles the cell length and accepts by a share of the tolerance proportional to the length.  The theorems are independent of the heuristic, and the evidence measures its efficiency only on the polynomials of the corpus.  A worklist of cells refined in any order, rather than a march from left to right, would need the same invariant over a set of disjoint cells, and the march suffices for one dimension.

## References

- [Ryan Hsiang, Robert Joseph George, and Anima Anandkumar, Function-Space Certification for Neural Operators, arXiv:2611.09038v1, 6 November 2026, Section 2.2 and Appendix B.1](https://arxiv.org/abs/2611.09038v1)
