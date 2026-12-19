# A change of the output bias of the learned Poisson checker

## Scope

This example concerns two parameter arrays `P` and `Q` of [the learned Poisson checker](../../Library/Numerics/Poisson/Learned/README.md), of 1,177 binary64 words each, that agree bit for bit at every natural index below 1176, the position of the output layer's bias (`SameBelowLast`).  It proves two results about the checker's existing definitions and changes none of them.  The prediction of `Q`, the exact continuum model of the network, is the prediction of `P` plus the difference of the real values of word 1176, for every input family as well as for the checker's forcing.  The checker's steps before its output layer, `coefficients`, `lifted`, `fourierStep`, `fifthStep`, and `sixthStep` of [the specification](../../Library/Numerics/Poisson/Learned/Spec.lean), return equal results for `P` and `Q`, status included, for every `N` and `m`.  The equalities hold on every branch of the programs, including rejected steps, and assume neither a successful call nor any other equality.  The output layer reads words 1168 to 1176, and no equality of `outputStep`, of the checker's enclosures, or of its report follows: the tests below show the output step changing, and its status changing as well.

The modules use the namespace `LearnedBias`, which does not follow their path, so that they can be copied into another package with their import lines adapted.  `Agree`, `Real`, and `Steps` import only `LeanExe.ProofKit.F64Bits`, `Library.Numerics.Poisson.Learned.Spec`, `LeanExe.Dialect.Lemmas`, and each other, and `Inputs` imports nothing.  The modules that evaluate programs in the kernel import `all` of `Init.Data.Nat.Fold`, which a file of Lean's module system needs for the body of `LeanExe.loop`, and `OutputWeight`, the one that evaluates `tanh` away from 0, also imports `all` of `Init.Data.BitVec.BasicAux`.  `All` imports every module, and `Demos.lean` imports `All`.

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `SameBelowLast`, `sameBelowLast_iff`, `sameBelowLast_set` | [`Agree.lean`](Agree.lean) | `P.size = 1177 ∧ Q.size = 1177 ∧ ∀ i : ℕ, i < 1176 → P[i]!.toBits = Q[i]!.toBits`, which for `P` of 1,177 words holds exactly when `Q = P.set! 1176 b` for some `b`. |
| `prediction_last_bias`, `prediction_last_bias_fun` | [`Real.lean`](Real.lean) | Under bit agreement below 1176, with no size hypothesis, `prediction Q x = prediction P x + (par Q 1176 - par P 1176)` for every real `x`, and the same equation of functions. |
| `prediction_set_last` | [`Real.lean`](Real.lean) | For `P` of 1,177 words, `prediction (P.set! 1176 b)` is `prediction P` shifted by `value b.toBits - par P 1176`. |
| `netMap_last_bias`, `netMap_last_bias_of_bits` | [`Real.lean`](Real.lean) | Under equal real values below 1176, or under bit agreement below 1176, output channel 0 of `netMap` with the checker's kinds, widths, and modes, after seven layers, shifts by `par Q 1176 - par P 1176`, for every period `L`, input family `z`, and point `x`. |
| `netMap_prefix` | [`Real.lean`](Real.lean) | Under equal real values below 1168, every channel below `widths[l]` agrees after each of the first six layers, for every `L` and `z`. |
| `coefficients_eq`, `lifted_eq`, `fourierStep_eq`, `fifthStep_eq`, `sixthStep_eq` | [`Steps.lean`](Steps.lean) | Under `SameBelowLast P Q`, `coefficients Q N = coefficients P N`, `lifted Q m = lifted P m`, and `fourierStep`, `fifthStep`, and `sixthStep` of `Q` equal those of `P` at `N` and `m`, for every `N` and `m`. |
| `coefficients_prefix` to `sixthStep_prefix` | [`Steps.lean`](Steps.lean) | The same equalities under equal sizes and element equality below 52, 52, 1128, 1168, and 1168. |
| `outputStep_sameBelowLast` | [`Steps.lean`](Steps.lean) | Under `SameBelowLast P Q`, `outputStep Q N m` is the output layer of `Q` on the sixth step of `P`. |

`#print axioms` of each theorem of the table and of the tests reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Tests

The real side has five tests.  `last_weight_boundary`, `fifth_bias_boundary`, and `channel_bound_needed` hold for every period, input family, and point, `shift_example` evaluates the prediction itself, and `signed_zero` concerns the hypothesis alone.  The tests of the programs are evaluations by the kernel at `N = 1024` and `m = 1`, the three cells of the mesh `0, 0, 1, 1`, on `earlyReject` of [`Inputs.lean`](Inputs.lean), zeros with a NaN at word 0 and at word 72.  The checker returns status 1 for this input.  The steps' own statuses are 3 for the coefficients, 1 for the lifted field and the Fourier step, and 0 for the fifth step (`earlyReject_statuses`), so the fifth layer reads default zeros, and the sixth and output layers read the fifth layer's results.  These tests show which words the last layers read, and they do not exercise the steps on accepted input.

| Test | File | Shows |
|---|---|---|
| `shift_example` | [`Boundary.lean`](Boundary.lean) | Zeros and zeros with 1 as the last word meet `SameBelowLast`, the shift `par Q 1176 - par P 1176` is 1, and by direct evaluation of the output layer their predictions are 0 and 1. |
| `signed_zero` | [`Boundary.lean`](Boundary.lean) | `-0.0` at word 0 has the real value of `+0.0` and fails `SameBelowLast`. |
| `last_weight_boundary` | [`Boundary.lean`](Boundary.lean) | A pair that differs only in word 1175, the output layer's last weight, misses the equation of `netMap_last_bias` by `tanh 1 ≠ 0`, so its range below 1176 cannot shrink. |
| `fifth_bias_boundary` | [`Boundary.lean`](Boundary.lean) | A pair that differs only in word 1167 has channel 7 after six layers, below the width, equal to 0 and to `tanh 1 ≠ 0`, so the range below 1168 of `netMap_prefix` cannot shrink. |
| `channel_bound_needed` | [`Boundary.lean`](Boundary.lean) | A pair of `SameBelowLast` has channel 16 after six layers, above the width and with its bias in the fifth layer at word 1176, equal to 0 and to `tanh 1 ≠ 0`, so `netMap_prefix` needs its bound on the channel. |
| `earlyReject_statuses` | [`FifthBoundary.lean`](FifthBoundary.lean) | The statuses of the steps of `earlyReject` given above. |
| `fifthStep_boundary` | [`FifthBoundary.lean`](FifthBoundary.lean) | A pair that differs only in word 1167 has equal Fourier steps and different fifth steps, so the range below 1168 of `fifthStep_prefix` cannot shrink. |
| `outputStep_boundary` | [`OutputBias.lean`](OutputBias.lean) | A pair of `SameBelowLast` that differs in the last bias has equal sixth steps and different output steps. |
| `outputStep_status` | [`OutputOverflow.lean`](OutputOverflow.lean) | With the largest finite word as the last bias, the output step rejects while that of `earlyReject` accepts: the outward step of the upper end overflows. |
| `outputStep_weight_boundary` | [`OutputWeight.lean`](OutputWeight.lean) | With 1 at word 1167, a pair that differs only in word 1175 has equal sixth steps and different output steps. |

## Limits

`SameBelowLast` compares bits, which separates `-0.0` from `+0.0`.  Lean's model of `Float` has a single NaN, so equal bits and equal floats coincide.  The real results need only equal real values (`par`), which `netMap_prefix` and `netMap_last_bias` assume, while the steps' equalities need equal words.  `prediction_last_bias` is real arithmetic of `CodeLib.IEEE64.value`, so for a nonfinite word 1176 the difference `par Q 1176 - par P 1176` uses that function's value of the word, and the checker rejects such input.

The equalities name the definitions of the specification.  A proof about the `let`-bound values of `Library.Numerics.Poisson.Learned.enclosuresWith` first states them in those terms, as `Library.Numerics.Poisson.Learned.enclosures_ok` does.  The steps do not pass a rejection along: the fifth step of `earlyReject` has status 0 after a rejected Fourier step, and only `enclosuresWith` tests the statuses in order.

The boundary tests of the programs run on rejected input at `m = 1`.  [The checker's guide](../../Library/Numerics/Poisson/Learned/README.md#limits) reports that the kernel's evaluation of the complete lift in one reduction reached a time limit at 32 samples, the smallest count that the lift accepts, so a test on accepted input needs a calculation split at intermediate arrays.  No test shows that the bounds 52 and 1128 of `coefficients_prefix`, `lifted_prefix`, and `fourierStep_prefix` cannot shrink, and none shows it for the bound 1168 of `sixthStep_prefix`, which `fifthStep_boundary` shows for `fifthStep_prefix`.

## Evidence

[The journal](journal.md) records the choices and failures of the proofs and the findings of the independent reviews.  The commands below ran on an AArch64 Linux host with Lean v4.36.0 and two Lean threads, after the last change to the modules.  `MODULES` stands for the list `Demos.LearnedBias.Agree Demos.LearnedBias.Inputs Demos.LearnedBias.Real Demos.LearnedBias.Steps Demos.LearnedBias.Boundary Demos.LearnedBias.FifthBoundary Demos.LearnedBias.OutputBias Demos.LearnedBias.OutputOverflow Demos.LearnedBias.OutputWeight Demos.LearnedBias.All`.

| Command | Result |
|---|---|
| `lake -R build Demos.LearnedBias.All` | Every module of the example, with its imports already built, in 2 min 52 s and at most 10.0 GB resident.  The modules without the kernel's evaluations take at most 2.6 s each, and `FifthBoundary`, `OutputBias`, `OutputOverflow`, and `OutputWeight` take 35, 41, 39, and 42 s. |
| `make checked-imports` | The import path holds the checked build and no fast build. |
| `make axioms-modules AUDIT_MODULES="MODULES"` | The walk of the declarations of the modules and their imports finds only `propext`, `Classical.choice`, and `Quot.sound`, in 11 s. |
| `make replay-modules WORKERS=1 REPLAY_MODULES="MODULES"` | LeanChecker replays the declarations of each module from its imports in a fresh process, in 172 s for all of them and at most 12.8 GB resident. |
| `make layout`, `make doc-links` | The import and layout rules hold, and every link resolves. |

The kernel's modules import each other in a chain, so that a build runs at most one of their evaluations at a time.  Each comparison rewrites one side with `outputStep_sameBelowLast`, or the Fourier or sixth step with its prefix lemma, so that both sides hold the same term for the shared step.  In an earlier run without that rewrite, `OutputBias` took 81 s at 16.6 GB, against 47 s at 10.0 GB with it.
