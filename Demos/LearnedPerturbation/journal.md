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

Floating-point models of the network checked the bound, the author's before the proof and the reviewers' during their reviews; all of them are scripts in the checkout's ignored directory `tmp`, which the repository does not track.  On the stored operator of the Poisson fixture and on random arrays, with non-periodic inputs, the change of the output stayed below 3 percent of the bound.  On a single path with a small lift weight the ratio approached 1, which `factor_sharp` proves in the limit of small inputs.

## The phase test

The review of the final statements found that no test reached an imaginary multiplier or a nonzero frequency, and the theorem depends on the multipliers only through `Σ_m ‖B‖²`, which an exchange of the real and imaginary parts or of the frequencies leaves unchanged.  `Phase.lean` computes the network exactly on one path whose only multiplier is the imaginary part -1 at frequency 1.  The input `artanh (cos(2πt)/2)`, continuous since `|cos/2| ≤ 1/2`, becomes the harmonic `cos(2πt)/2` after the first tanh by Mathlib's `Real.tanh_artanh`, so the Fourier layer sees two coefficients, 1/4 at the frequencies 1 and -1.  `coeff_half_cos` follows the proof of the library's `coeff_sin`.  The module restates the mode integral of the library's example of the Fourier layer, so that it imports only the earlier modules of this directory and Mathlib, and `Finset.sum_eq_add_of_mem` keeps the two modes of the spectral sum.

`V_path` holds for every array that has the path's weights and arbitrary multipliers, and states the operator as the tanh of `((p(89) + p(87)) cos 2πx - (p(617) - p(615)) sin 2πx)/4`, which fixes the roles of the real and imaginary parts and the signs of both frequencies.  `V_harm_B` restates it with the coefficients `B P 0 0 17` and `B P 0 0 15`, so the test reaches the perturbation theorem's definitions as well as the network.  At `x = 1/4` the cosine vanishes and the sine is 1, so the correct array gives `tanh (1/4) > 0`, the frequency -1 or the opposite sign gives `-tanh (1/4)`, and the real part gives 0.  A floating-point model with quadrature of the coefficients gave the same four values before the proof.

Two steps needed changes.  `V_path` first rewrote the projection's words with `hhigh _ (by norm_num) (by norm_num)` inside `simp only`, which left the index a metavariable; a lemma for each term of the sum over the rows, `par P (1168 + j) tanh (pre j) = if j = 0 then tanh (pre 0) else 0`, replaced it.  `norm_num` normalized the casts of the expected phase `2πx`, so the planned rewrite with the library's `phases` found no match and `ring_nf` closed the goal instead.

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
| No test exercises an imaginary multiplier or a nonzero frequency. | `Phase.lean` (above). |

A third agent reviewed the statements of `Phase.lean` with the proofs removed, after deriving the network's value on the path arrays from the layer definitions and checking it with its own quadrature of the coefficients.  It found every statement correct and one explanation wrong.

| Finding | Disposition |
|---|---|
| The docstring explained the equal effect of a reversed frequency and a conjugated multiplier by the evenness of the input; it holds for every real input, since `ζ_(-k) = conj ζ_k` makes the operator depend on `R_1 + conj R_(-1)` only. | The docstring and the README state the reason and that the even input leaves the sign of the exponent in `coeff` to the library's tests of the coefficient. |
| The altered arrays' coefficients `B` were implied by `B_path` but not stated. | `B_pathW` and `B_altered`. |
| The module imported the library's example of the Fourier layer for one lemma. | The mode integral is restated in the module. |
| A transposition of the channels or an error in the joint entries at a nonzero frequency would pass, since the path uses channel 0 and the tests read `B P 0 0 m`. | Outside this test; `b_eq_multAt`, `B_joint_row`, and `B_corner` cover them for every array. |

