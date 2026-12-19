# Perturbation bound of the learned operator: journal

The request asked for a uniform bound of the change of the continuous learned operator's output when its input changes, for the architecture of `Learned.prediction` with an arbitrary input continuous on `[0, 1]`, and for an interface that a separate kernel evaluation of a fixed parameter array can use.  The first turn produced the statement and a plan, which an independent agent reviewed against the request without proofs.  The review found the definitions and the inequality correct and the factor 1/4 optimal, and it found the planned tests too weak.  Without them, a version with `D/2` or a `V` that ignored its input would have passed every test, and no test used an input outside the class of smooth periodic functions.  The tests of `Example.lean` answer each of these findings.

## Bessel's inequality and the coefficient

Neither knowledge base had Bessel's inequality for coefficients on an interval.  Mathlib states Parseval's identity for functions square integrable on `(a, b]` as `hasSum_sq_fourierCoeffOn`, which needs no periodicity since `fourierCoeffOn` works from the restriction of the function to `(a, b]`.  The library's `coeff_eq_fourierCoeffOn` identifies the network's coefficient with it, so `sum_le_hasSum` gives the finite inequality on `[0, L]` in a few lines, at the same cost as on `[0, 1]`.  `MemLp.ofReal` names its field parameter `K`, not `𝕜`.  The norm of the cast after `MemLp.ofReal` is `RCLike.norm_ofReal`, which `Complex.norm_real` does not rewrite.  `MemLp.of_bound` with the finite measure on `Ioc 0 L` turns an integrable function bounded on `[0, L]` into a square-integrable one, and `MemLp.integrable_sq` gives the integrability of its square.

The library has no linearity lemmas for `coeff`, and `Fourier.lean` adds them for integrable functions.  Mathlib's `intervalIntegral.integral_finset_sum` is now `intervalIntegral.integral_finsetSum`.  Mathlib has no lemma for the continuity of `Real.tanh`, and `continuous_tanh` takes it from the library's `hasDerivAt_tanh'` in the relaxation proofs.  The same module's `gap_monotoneOn` and `gap_antitoneOn` give the monotonicity and the Lipschitz bound of tanh with `α = 0` and `α = 1`, and `y − y³ ≤ tanh y` for the sharpness test with `α = 1 − y²`.

## The combined map

The first form of the plan applied a combined operator to functions and so needed the linearity of `coeff` at every step.  `opC α β v ζ x` acts on a value and a coefficient sequence instead, so that its linearity in `(α, β)` and in `(v, ζ)` is algebra over finite sums, and the coefficient's linearity enters once, in `coeff_inner_sub`.  `two_mul_pre_sub` composes the three linear maps: after `fourier_sub` and `pre_sub`, `conv_rhs` exchanges the order of summation, `simp only [Finset.mul_sum]` pushes the weights inside on the left, and `ring` closes each term.  `select` passes through finite sums and through `opC`, so the joint row needs no separate argument, and the main theorem's arithmetic is `abs_add_le` and `Finset.abs_sum_le_sum_abs` over the rows.  The first attempt at the final sums rewrote `Finset.sum_range_succ` at the wrong range; `Finset.sum_range_succ _ 8` selects the sum over `range 9`.

The layer equations of `Network.lean` follow the learned checker's `netMap_three` and its offset lemmas, generalized from its forcing to every input.  `rw [mult_eq_multAt …]` closed the multiplier's goal by `rfl` after the index rewrite, so the planned `congr` and `ring` were unnecessary.

## Tests

The sharpness test needed an array whose words are 1 or 0 at chosen positions.  `ofWords` builds the 1177 words with `Array.ofFn` and `Float.ofBits`, and `LeanExe.ProofKit.F64Bits.toBits_ofBits` returns each word, since none is a NaN pattern, so the kernel evaluates only `scaledValue` of three words and the default `Float`'s bits.  The entries of `row` and `col` for `j, i < 9` follow from `interval_cases` and `simp`, and every `term` then has one nonzero summand.  A first proof of `term_sharp` with `simp only` left literal conditions such as `1 = 0` unevaluated, and a case split on the row and column conditions before a full `simp` closed it.  `simp` rewrote the cast of `Real.tanh δ` to `Complex.tanh`, whose real part `Complex.tanh_ofReal_re` returns.  The bound of `factor_sharp` first used `δ² ≤ δ (1 − 4r)/100`, which does not follow from the two bounds of `δ`; the product of `δ ≤ 1/10` and `δ ≤ (1 − 4r)/10` gives `δ² ≤ (1 − 4r)/100`, and `nlinarith` needs the product of `r < 1/4` with `δ > 0` as a hint.  In this toolchain `if_pos` and `if_neg` are deprecated in favor of `ite_eq_left` and `ite_eq_right`.

## Measurements

Floating-point models of the network, written by the author and by the first reviewer outside the repository, checked the bound before the proof.  On the stored operator of the Poisson fixture and on random arrays, with non-periodic inputs, the change of the output stayed below 3 percent of the bound.  On a single path with a small lift weight the ratio approached 1, which `factor_sharp` proves in the limit of small inputs.

## Reviews

Two agents that did not write the proofs reviewed the statements against the requests: the first before any proof, the second with every proof removed.  Each derived the parameter layout from `offset` and the layer definitions before reading the statements, and each checked the factored forms and the bound numerically on the fixture's parameters.  Neither found a wrong statement or one weaker than requested.

| Finding | Disposition |
|---|---|
| The planned tests left the factor unchecked: a statement with `D/2` would have passed them. | `factor_sharp`, with the least admissible `H` (`sharpH_sq`). |
| A `V` that ignores its input would pass `prediction_eq`. | `V_sharp` and `shared_V` depend on the input and on the projection's signs. |
| No test used an input outside the smooth periodic functions. | `edge`, continuous on `[0, 1]`, not continuous at 1, and different at the ends. |
| The joint row's signs were untested beyond the definitions. | `shared_A` and `shared_unsigned`. |
| The main theorem uses only `Σ_m ‖B‖²`, so it cannot detect reversed frequencies. | `b_eq_multAt` ties `b` to `multAt` at frequency `m - 16`. |
| The hypothesis `m < 33` of `mult_eq_multAt` and `b_eq_multAt` was unnecessary. | Removed. |
| The docstring of `Fourier.lean` called `coeff` the network's coefficient. | It names the integration library's `coeff`, which the network uses. |
| No test exercises an imaginary multiplier or a nonzero frequency. | Open: `two_mul_pre_sub`, `perturbation`, and `b_eq_multAt` cover those parts for every array, and no test evaluates `V` there. |
