# Journal of the learned-bias example

## Statements

The request asked for two results about two parameter arrays of the learned Poisson checker that differ only in the output layer's bias: the shift of the prediction by the change of the bias, for the checker's forcing and for every input family, and equalities of the checker's steps before the output layer that hold on every branch, with no assumption of success.  The hypothesis states bit equality below 1176 with a natural index, `∀ i : ℕ, i < 1176 → P[i]!.toBits = Q[i]!.toBits`, since an index without a type annotation can be inferred as another type, and since equality of values or `==` would identify `+0.0` with `-0.0`.  The general lemmas assume less: equal real values for the exact model, and equal words below the bound that each step reads for the programs.

Reading the programs fixed the bounds.  The coefficients and the lift read the array's size, in `paramsOk`, and the words below 52.  The Fourier step adds the words up to 1127, and the fifth layer adds those up to 1167.  Every index is a small sum of words, and a cell's channel `k / n` lies below `cout` for every `k` below the word `cout * n` even when that product wraps, so the equalities hold for every `N` and `m`.  On the real side, `layerMap` reads words beyond its layer for channels at or above its width, and channel 16 after the fifth layer has word 1176 as its bias, so `netMap_prefix` holds only for the channels below the width, which are those that the next layer reads.

An independent review of the draft statements, given the request and the statements without proofs, found no false or vacuous statement and no assumption of a status or of an intermediate equality.  It asked for five additions:
- a form of the prediction's equation between functions, for rewriting inside enclosure predicates that take the prediction unapplied;
- a `set!` form;
- a direct evaluation in the test of the shift, so that the test does not rest on the theorem it tests;
- a test that the channel bound of `netMap_prefix` is needed;
- a finite overflowing bias in place of a NaN in the test of the output step's status, since the output layer's input check rejects a NaN bias at once, and a finite word shows a status change on a word that the checker's own input check accepts.

All five are in the example.

## Proofs

The program side works up from the reads.  `LeanExe.Dialect.build_congr` and `LeanExe.Dialect.loop_congr` reduce a read under a build or a loop to a bound on its index.  The lemmas for `liftJetWith`, `nodeVal`, `liftCoeffsWith`, `liftedField`, and `fourierField` are equations between functions, so that `rw` replaces them under the programs' `let`s and binders.  Two uses of `congr 1` on `collectJets` of a large build ran out of heartbeats at `whnf`, since `congr` tries to close the goals by unfolding them, and `congrArg` and `congrArg₂` applied to the outer function replaced them.

The bounds on indices took three attempts.  `UInt64.toNat_add` and `UInt64.toNat_mul` give remainders by `2^64` at every operation, and `omega` reported a possible counterexample to `(72 + (c * 4 + j) * (2 * 16 + 1) + t).toNat < 1128`.  The first cause was the literal `2 * 16 + 1`, which stayed a product of words until `UInt64.reduceMul` and `UInt64.reduceAdd` folded it.  The second was that `omega`, which does not search exhaustively, did not exclude the quotients of the nested remainders.  A rewrite with conditional lemmas that drop the remainder failed as well, since the condition on an outer sum needs the inner terms rewritten first.  The tactic `word_index_bound` in [`Steps.lean`](Steps.lean) rewrites with the unconditional lemmas and then removes each remainder with `Nat.mod_eq_of_lt`, discharged by `omega`.  Simp visits the inner remainders first, so each condition holds of terms already free of remainders.

The real side states each layer of `netMap` at the literal shapes, `layer_one` to `layer_seven`, with the offsets by `decide +kernel`.  It proves the congruences of `affineMap` and `spectralMap` over explicit index ranges, so that each bound is linear and closes by `omega`.  The private lemmas `zero_value` and `one_value` of [`Boundary.lean`](Boundary.lean) repeat two lemmas of the checker's `Real.lean`, which this example does not import, and stay private so that the names cannot collide when both namespaces are open.

## Kernel tests

The tests of the programs needed input whose evaluation fits the kernel.  A NaN at word 0 fails the lift's input check before any node, and a NaN at word 72 fails the first spectral sum's input check on the first cell, after which `jetAdd` and the loop of `collectJets` stop evaluating the other cells.  The fifth layer then acts on default zeros, and its evaluation and that of the tanh layer stay small.  The first version of `outputStep_boundary` took 81 s at a peak of 16.6 GB.  Rewriting one side with `outputStep_sameBelowLast`, so that both sides of the comparison hold the same term for the sixth step of the same array, reduced it to 47 s and 10.0 GB in the next run.  The kernel modules import one another in a chain, so that a build checks at most one of them at a time.

The implementation review asked whether `import all Init.Data.BitVec.BasicAux` was needed.  Without it, `FifthBoundary`, `OutputBias`, and `OutputOverflow` checked, while `OutputWeight` stopped with a heartbeat timeout at `whnf` rather than with a report that the reduction got stuck.  `OutputWeight` is the only test that evaluates `tanh` away from 0, and it keeps the import.
