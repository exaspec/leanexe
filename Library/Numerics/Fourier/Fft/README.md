# Fast Fourier transforms

The library proves exact transform identities, binary64 error bounds, and execution of the compiled transforms.  The [four standard exports](#theorems) handle individual signals of power-of-two length and batches of equal-length signals.  Their master theorems bound the error of every nonempty result.  [Four optional Wasm modules](../../../../docs/performance/fft-extended.md) add reusable plans, real and rectangular inputs, mixed radices, and arbitrary lengths.

`import Library.Native` includes the [extended programs](Extended/Program.lean) under `Library.Numerics.Fourier.Fft.Extended`.  They use the same array layout and argument order as the [optional Wasm calls](../../../../docs/performance/fft-extended.md#calls).  The [shared algorithms](Extended/Algorithms.lean) and [mixed-radix code](MixedProgram.lean) also run in Lean.

## Problem and scope

The fast Fourier transform evaluates discrete convolutions, such as the average of a kernel against a signal over the `N` points of a grid, and operators given by Fourier multipliers, which apply the inverse transform to the transform multiplied by the multipliers.  The batched programs apply the transform or its inverse to each signal of a batch of signals of one length, such as the channels of a signal with several channels.  The guarantees of this directory concern only the discrete transform: a bound on it implies nothing about a continuum integral without a separate discretization theorem.

The [Fourier family](../README.md) computes the transform directly, with `n²` complex products.  This directory distinguishes three objects.  The exact transform `X_k` of a signal of complex numbers is the specification.  The exact radix-2 algorithm, over the complex numbers and over every commutative ring with a suitable root of unity, computes `X_k` with `n log₂ n / 2` butterflies, and `Exact.radix2_eq_dftRing` and `Exact.fft_eq_dft` prove it equal to the transform, with the bit-reversal permutation, the butterflies of each stage, and each butterfly's table index fixed by the definitions.  The compiled binary64 program follows those definitions, and `fft_master` bounds the distance from its floats to the parts of `X_k` under the module's execution semantics.  The directory also holds the inverse transform, exact and in binary64, the round trips in both, and batched forms of the binary64 transform and its inverse.

[The paired Wasm implementation](../../../../docs/performance/fft-simd.md) transforms two rows in place with one twiddle table and permutation.  [The single-row files](../../../../docs/performance/fft-single.md) use the two lanes for the even and odd samples, then combine the results in one final stage.

The [forward PTX kernels](../../../../docs/performance/fft-ptx.md) compute one butterfly per thread.  For `m ≤ 28` and `2^m` complex samples that pass `massOk`, the host can supply a [bit-reversed row](../../../../tests/TestSupport/FftDevice/Sequence.lean) or [the original row and an index table](../../../../tests/TestSupport/FftDevice/GatherSequence.lean).  Both proofs cover `m` launches with alternating buffers, the result bits of `fft`, and the same error radius.

## Transform identities and parallel evaluation

The exact identities use the same sign and normalization as `fft`, `ifft`, `fftBatch`, and `ifftBatch`.

| Computation | Result |
|---|---|
| [Mixed radices](Factor.lean) | `Exact.mixed_radix` factors a transform of length `a b` into transforms of length `b` on the residue classes modulo `a`, phase multiplication, and transforms of length `a`. |
| [Arbitrary lengths](Chirp.lean) | `Exact.cyclic` identifies the inverse transform of a product with circular convolution.  `Exact.bluestein_eq` uses two forward FFTs and one inverse of length `2^m ≥ 2 n − 1` for the DFT of length `n`. |
| [Real samples](Real.lean) | `Exact.unpack_fft` recovers the spectra of two real signals from one complex FFT.  `Exact.packed_real` pairs even and odd samples for a real transform of length `2 n` using a complex FFT of length `n`. |
| [Rectangular arrays](Factor.lean) | `Exact.fft2_eq` proves the double sum for a row pass followed by a column pass.  `Exact.ifft2_fft2` and `Exact.fft2_ifft2` prove both inverse identities. |

[The stage partition](Partition.lean) assigns a butterfly to each block and offset.  `Partition.bounded`, `Partition.disjoint`, and `Partition.cover` prove that each output coordinate has one writer.  `Partition.coordinates` identifies the four results with the original binary64 operations in their original order.  [The grouped loop](Workers.lean) computes the product once per butterfly.  [The loop proof](Scatter.lean) establishes equality with the original stage for any order of the workers that covers the stage, then proves equality of the two complete cores.  A parallel implementation also needs a proof of its memory accesses and synchronization between stages.

[The batched loop proof](BatchStages.lean) tracks both buffers through every stage.  The second buffer becomes the destination for the next stage.  For arrays of fewer than `2^62` floats, [the forward and inverse batch theorems](BatchWorkers.lean) prove equality with the original programs on accepted and rejected inputs.

A batch can also run on separate instances.  Each instance receives a positive number of complete rows of the same width.  [The splitting theorem](SplitBatch.lean) proves that combining the outputs in input order gives the same array as one call, for either direction.  A single empty result rejects the batch.  [The proof](Chunks.lean) allows unequal groups, row lengths `2^m` with `m ≤ 28`, and fewer than `2^62` input floats in total.  [The multicore test](../../../../docs/performance/fft-workers.md) checks the result and heap bound for each instance of the O3 file.

[The permutation proof](Permutation.lean) derives the reversal of index `i` from the reversal of `⌊i/2⌋`.  The loop fills a table in `n` steps.  Each step reads at most one earlier entry.

A [reusable table](Plan.lean) takes `2 n` words for `n = 2^m`.  The first `n` hold the permutation.  The other `n` hold the binary64 components of `n/2` twiddle factors.  At `n = 1` the last word is unused.  [The proof](PlanProof.lean) establishes `Partition.Cached` for the table that `Partition.cache` builds.  For `m < 62`, `Partition.cachedCore_eq` proves that every input processed with a table satisfying this predicate gives the same array as `coreWith`.  The predicate specifies the entries as well as the length.

## Rectangular transforms

[Error propagation](Propagation.lean) gives a bound in the complex modulus for a rectangular array of `2^a` rows and `2^b` columns.  Put `u = 2⁻⁵³`, and let `M` be the sum of the moduli of the input samples.  With `D = 36 b u M + 2^(a+b) / 2^1072`, the error at each output is at most `D + 36 a u (M + D) + 2^a / 2^1072`.  The theorem `fft2_input_error` assumes that the binary64 row and column calls pass their magnitude tests and the columns contain the corresponding row outputs.  It holds for `a, b ≤ 28`.

[The row-major implementation](Extended/Algorithms.lean) composes two `fftBatch` calls with two transposes of interleaved arrays.  [The theorem `Rectangle.pass`](Rectangle.lean) proves the bound for every nonempty result of `Rectangle.both` on an input of the specified shape.  `Rectangle.complete` proves that finite input with `M ≤ 2^997` gives a result the same size as the input.  [The inverse](InverseAxes.lean) also processes rows first.  `Exact.inverse_axes` proves that interchanging the two sums preserves the exact inverse.  The error proof follows the order of the floating-point operations.

For the inverse, [the input theorem](Backward.lean) allows an error on each row.  The division by each axis length scales the sum of the errors from the preceding pass.  `Rectangle.inverse_complete` bounds the result for finite spectra of mass at most `2^996` and for any finite spectrum that gives a nonempty result.  [The round-trip theorem](RoundAxes.lean) proves that `Rectangle.backward` applied to `Rectangle.both` recovers each sample to within `Rectangle.roundBound` when the input is finite and `2^(a+b) M ≤ 2^993`.  The bound depends on the input and the shape alone.  [The rectangular file proof](../../../../tests/fft/RectangleFiles.lean) applies these results to the two forward implementations and the inverse.

[The GPU kernels](../../../../docs/performance/fft-transpose.md) compute one transpose on the bits of the components.  [The file proofs](../../../../tests/fft/TransposeFiles.lean) cover WGSL and PTX for a power-of-two height at most `2^28` and fewer than `2^29` words.  The Wasm implementations include both transposes in the module.

## Mixed radices

For `n = a b` with `a > 0` and `b = 2^m`, [the mixed-radix transform](MixedProgram.lean) transposes the samples into `a` rows, one for each residue class modulo `a`.  A single batch computes their length-`b` FFTs.  [The factorization](MixedExact.lean) expresses each output bin `k` as a sum of `a` products.  Each product uses bin `k mod b` of row `r` and entry `r k mod n` of the phase table.  The final sums cost `a n` complex products, so this method suits small `a`.

[The correctness proof](Mixed.lean) derives the shape and finiteness of every nonempty result of `Mixed.transform xs a b` for arrays shorter than `2^64` floats.  Write `S = Σ ‖xⱼ‖` and `u = 2⁻⁵³`.  The [product errors](MixedBound.lean) in one bin sum to at most `T = (36 m + 32) u S + n / 2^1071`.  [Accumulation](Accumulation.lean) gives a final complex error at most `T + 3 a u (S + T)`.  Finite inputs of the specified shape with `n ≤ 2^27` and `S ≤ 2^969` pass both the input and batch tests.

## Arbitrary lengths

[The binary64 Bluestein transform](Extended/Algorithms.lean) uses the [least power of two](Bluestein.lean) `N` with `N ≥ 2 n − 1`.  The [phase calculation](Phase.lean) reduces `j²` modulo `2 n` as an integer, then reflects the angle into a half-turn.  The first `n` phases multiply the input and output.  The same array supplies the conjugate convolution kernel.

[The convolution identity](Convolution.lean) places the division by `N` on the kernel spectrum.  For the forward FFT `F` and its normalized inverse `G`, the convolution of `x` and `y` is `conj(F(conj(F(x)) · G(conj(y))))`, where the product is pointwise.  The spectrum of a kernel of unit phases then has modulus at most one.  This bounds the intermediate products before the final FFT.

[The correctness proof](Arbitrary.lean) covers the Lean function `Bluestein.transform`.  For input arrays shorter than `2^64` floats, `Bluestein.sound` proves that a nonempty result contains the `n` finite complex outputs in natural order, with an [error bound](ChirpError.lean) in terms of `m = log₂ N` and the input mass `S = Σ ‖xⱼ‖`.  The program returns an empty array if the input fails its mass test or either forward FFT returns an empty array.  `Bluestein.complete` guarantees acceptance for `1 ≤ n ≤ 2^27`, finite samples, and `S ≤ 2^969`.  These are arithmetic limits.  The buffers of a Wasm execution also have to fit in linear memory.

[The composition lemmas](Vector.lean) propagate sums of errors to bounds on individual bins.  The [initial multiplication](ChirpProduct.lean) contributes at most `31 u S + N / 2^1072` in total, where `u = 2⁻⁵³`.  The final error includes the sum of the errors in the `N` spectral products.  Its dependence on the padded length makes it less precise than the radix-2 bound.

## Inversion for general lengths

[The field identity](ExactInverse.lean) requires a root of order `n` and its reciprocal.  Over the complex numbers, [the inverse](GeneralInverse.lean) of the length-`n` DFT has a positive exponent and divides by `n`.  It equals the forward transform at index `−k mod n`, divided by `n`.  [The normalization loop](Reflection.lean) swaps and scales each pair once.  The zero bin and the middle bin for even `n` map to themselves.

[The forward error bounds](GeneralError.lean) apply to accepted signals of lengths `1 ≤ n ≤ 2^27`.  They use the complex modulus, `S = Σ ‖xⱼ‖`, and `u = 2⁻⁵³`.

| Method | Length | Upper bound on the error in one bin |
| --- | --- | --- |
| Mixed radix | `n = a 2^m` | `(36 m + 3 a + 33) u S + n / 2^1070` |
| Bluestein | `N = 2^m ≥ 2 n − 1`, least such power | `(108 m + 101) u N S + N² / 2^1069` |

[The inverse theorems](ArbitraryInverse.lean) for `Mixed.inverse` and `Bluestein.inverse` give the same acceptance conditions as their respective forward transforms.  For forward error `E`, [division](Normalize.lean) gives the inverse error bound `B(S,E) = (E + 2 u (S + E)) / n + 2⁻¹⁰⁷⁴`.

[The round-trip theorems](GeneralRound.lean) guarantee a finite result for each position of a finite input of the specified shape when `n S ≤ 2^968`.  For a forward bound `E(S)`, the computed spectrum has mass at most `T = n (S + E(S))`.  The error at each sample is at most `B(T,E(T)) + E(S)`.  Both proofs use the estimates before the simplifications in the table.

## Real inputs

A signal of `2 n` real samples occupies the same array as `n` complex samples.  The real and imaginary parts hold its even and odd samples.  For `n = 2^m`, [the recovery step](Extended/Algorithms.lean) reads two bins of the length-`n` FFT at indices `k` and `−k mod n`.  [Their half-sum and rotated half-difference](Unpack.lean) recover the two real spectra.  [One butterfly](RealError.lean) combines them into a bin of the length-`2 n` DFT.  The output includes DC and Nyquist, in `2 (n + 1)` floats.

[The theorem `Packed.recover_sound`](RealBins.lean) proves finiteness and a bound in the complex modulus for every bin of a nonempty result on fewer than `2^29` input floats.  `Packed.recover_complete` proves the output length for finite inputs of the specified shape with sum of magnitudes at most `2^1000 − 2^981`.  [The array proof](Pairs.lean) relates each pair of writes to a single evaluation of the bin.

[The inverse](Extended/Algorithms.lean) takes the same `n + 1` bins.  For each `k < n` it combines `k` with the conjugate of `n − k`, reverses the rotation, and forms a bin of the packed spectrum.  [A length-`n` inverse](Restore.lean) gives `2 n` real samples in their original order.  The [exact proof](Hermitian.lean) and [binary64 proof](RestoreSound.lean) identify these samples with the inverse of the Hermitian extension when the DC and Nyquist bins are real.  For general complex endpoints, `Packed.restore_sound` specifies the inverse of [the packed spectrum](Repack.lean).

[The round-trip theorem](RealRound.lean) covers finite inputs with `m < 28` and `n S ≤ 2^995`, where `S` is the sum of absolute sample values.  It proves acceptance and bounds the error in each pair of samples.  [The reconstruction bound](JoinTotal.lean) counts each bin at most twice.  The two Lean functions share the compiled transforms’ implementation of the complex FFT.  [The real file proof](../../../../tests/fft/RealFiles.lean) covers both calls and their composition.

## Specification and algorithm

For `n = 2^m`, the transform of `x₀, …, x_(n-1)` is `X_k = Σ_(j<n) x_j e^(-2πijk/n)` for `0 ≤ k < n`: the negative sign in the exponent, no normalization, and the outputs in natural order.  These are the conventions of `Library.Numerics.Fourier.dft`, and `Library.Numerics.Fourier.Fft.Exact.dft` states them over `ℂ`.  `Exact.dft_re` and `Exact.dft_im` write the parts of `X_k` as the cosine and sine sums that `Library.Numerics.Fourier.dft_master` uses, `Σ_j (a_j cos θ_jk + b_j sin θ_jk)` and `Σ_j (b_j cos θ_jk - a_j sin θ_jk)` with `x_j = a_j + i b_j` and `θ_jk = 2πjk/n`.

[The exact algorithm](Exact.lean) is the iterative decimation-in-time form.  `bitrev m q` reverses the low `m` bits of `q`, and `stages tw m x 0` is the input permuted by it, position `q` holding `x (bitrev m q)`.  Stage `s`, for `s` from 0 to `m - 1`, works on blocks of `2^(s+1)` consecutive positions.  For a position `q` whose bit `s` is clear, with partner `q + 2^s`, it writes `A q + w A (q + 2^s)` at `q` and `A q - w A (q + 2^s)` at `q + 2^s`, where `A` is the result of the previous stage and `w = tw t` is the table entry of index `t = (q mod 2^s) 2^(m-1-s)`.  Every index that a stage reads lies below `n/2`, and the last stage reads every index below `n/2`.  `radix2 tw m x` is the result of all `m` stages, and over `ℂ`, `Exact.fft m x` uses the table `Exact.twiddle m t = e^(-2πit/2^m)`.  These definitions are functions from indices to values: they state the algorithm's data flow, and the count of butterflies holds for the program, which stores each stage.

[The program](Program.lean) takes an array of floats with real and imaginary parts interleaved, as `dft` does.  It accepts an array of exactly `2n` floats with `n = 2^m ≥ 1` that passes the test `massOk`, and returns `2n` floats, the pair `(2k, 2k + 1)` holding the parts of `X_k`.  Every other array, 0 and odd lengths included, gives the empty array, which no accepted input gives; `dft` instead ignores an odd last float.  The program computes `m` as the count of `b < 64` with `2^b < n` and tests that `2^m = n` and that the length is `2n`.  `massOk` then sums `|x_i|` over the array in one pass, from left to right in binary64, and accepts when the sum is finite and at most `2^1000 - 2^980`.  A NaN or an infinity among the floats makes the sum a NaN or an infinity, as does a sum that overflows.  Each rounded addition of nonnegative terms lies within the factor `1 ± u` of the exact sum, so for fewer than `2^30` floats an accepted array is finite with mass `M = Σ_j (|a_j| + |b_j|) ≤ 2^1000`, the premise of the error theorem (`massOk_sound`), and an array of finite floats with `M ≤ 2^1000 - 2^981` is accepted (`massOk_complete`); between the two, the rounding of the sum determines the result.  Both tests come before any allocation, and the transform proper, `coreWith`, follows them.  It builds a table of `n/2` pairs `twiddleWith n t = (cos θ, sin θ)` at the family's rounded angle `θ ≈ 2πt/n`, so that `Library.Numerics.Fourier.twiddle_spec` bounds each part by `2^-48`, and a bit-reversed copy of the signal.  Each stage then computes every float of a second buffer from the current one with `entry`, which follows `Exact.stage`: for position `q = i/2`, the product of `v` at the partner position with the factor `cos θ - i sin θ` is `(v_r c + v_i s) + i (v_i c - v_r s)`, one rounding per operation, and the result is `u` plus or minus it.  The two buffers alternate, so the stages allocate nothing: `fft_bound` states the generated allocation bound for an accepted array as `40n + 168` bytes for `n ≥ 2` and 200 bytes for `n = 1`, and `fft_bound_reject` as 56 bytes for a rejected array.  An array of pairs has no representation as a parameter, so `entry` and `stageInto` are inline helpers in the body of `coreWith`.

The inverse transform is the family's: `x_j = (1/n) Σ_(k<n) X_k e^(2πijk/n)`, the positive sign and the factor `1/n`.  [The exact inverse](ExactInverse.lean) proves, over every field in which `-1 ≠ 1`, that an element `ω` with `ω^(2^(m-1)) = -1` has order `2^m` and that the transform with `ω⁻¹` undoes the transform with `ω` up to the factor `2^m` (`Exact.dftRing_inversion`).  Over `ℂ`, `Exact.idft` is the inverse transform and `Exact.ifft` divides by `2^m` the radix-2 algorithm with the table `e^(2πit/2^m)`.  The binary64 program `ifft` takes the layout of `fft`, applies the tests of `fft` before any allocation, and computes `conj(fft(conj x))/n`: it builds the conjugate signal, whose mass is that of the signal, applies `coreWith`, and divides each float of the result by the exact `n`, negating the imaginary parts.  Since `Σ_j conj(x_j) e^(-iθ) = conj(Σ_j x_j e^(iθ))`, its theorem is that of `fft` for the conjugate signal with one more rounding per float.  `Exact.ifft` runs the radix-2 algorithm with the conjugate table instead, and the two are related only through `Exact.idft`, which both compute: no theorem states that the program follows `Exact.ifft`'s stages.

The batched program `fftBatch n xs` takes the length `n` of each transform and an array of `b` signals of `n` complex values, signal `c` in floats `2nc` to `2n(c + 1) - 1`.  It accepts `n = 2^m`, a length that is a positive multiple of `2n`, and signals that each pass `massOk`, which one pass over the array tests signal by signal, and returns an array of the same length whose block `c` is `fft` of signal `c`, float for float.  Every other input, the empty array, `n = 0`, `n` not a power of two, and a batch with one signal that fails the test included, gives the empty array before any other allocation, so that no `n` makes the call allocate beyond its input's size.  The mass bound applies to each signal, so that a batch of total mass above `2^1000` is accepted when each of its signals passes.  It computes the table once, and for each signal it writes the bit-reversed copy into the first of two buffers that all signals share, runs the stages of `fft` on the two buffers, and writes the result into its block, so that it allocates the table, the result, and the two buffers whatever `b` is.

The batched inverse `ifftBatch n xs` takes the layout of `fftBatch` and applies its tests, in the same pass before any allocation.  For each signal it writes the bit-reversed copy of the conjugate signal into the first shared buffer (`loadConj`), runs the stages, and writes each float of the result, divided by the exact `n` and negated at the odd positions, into its block (`storeScaled`).  These are the operations of `ifft` in the same order, so that block `c` of the result is `ifft` of signal `c`, float for float, and the allocations are those of `fftBatch`, without the conjugate copy that `ifft` allocates.

## Theorems

| Theorem | Statement |
|---|---|
| `fft_master` | The export `fft`, called on any array of floats from a store with room for `compiled.fft.bound`, returns without a trap.  A nonempty result comes from `2 · 2^m` finite floats with `M = Σ_j (\|a_j\| + \|b_j\|) ≤ 2^1000` and holds `2 · 2^m` floats, and its floats `2k` and `2k + 1` are finite and lie within `m (5/2^49) M + 2^m/2^1072` of the real and imaginary parts of `X_k`.  Every other array gives the empty array, and `2 · 2^m` finite floats with `M ≤ 2^1000 - 2^981` give a nonempty result. |
| `fft_error`, `fft_error_of` | The same for the Lean function `fft`: a nonempty result for fewer than `2^30` floats meets the clauses of `fft_master`, and for `m ≤ 28` and `2 · 2^m` finite floats with `M ≤ 2^1000 - 2^981` the result is the transform proper, `core xs m`, within the bound. |
| `massOk_sound`, `massOk_complete` | For `len < 2^30`, an accepted range of floats is finite with exact mass at most `2^1000`, and a finite range of mass at most `2^1000 - 2^981` is accepted. |
| `fft_bound`, `fft_bound_reject` | `compiled.fft.bound xs = 8 (2^m/2 · 2) + 32 · 2^m + 168` for `2 · 2^m` floats that `massOk` accepts, and 56 for every other array of fewer than `2^64` floats. |
| `fftWith_reject`, `fftWith_reject_mass`, `fftWith_nonempty`, `fftWith_size`, `fftWith_eq` | The empty result for other lengths and for arrays that `massOk` rejects; a nonempty result only for `2 · 2^m` floats that `massOk` accepts; and for those, a result of length `2 · 2^m`, the array that `m` stages build from the bit-reversed copy, each stage from the array before it by `entry`. |
| `stage_error` | After `s` stages, both floats of every position of block `b` are finite and lie within `((1 + κ)^s - 1) mass b + 7 ((2(1 + κ))^s - 1)/2^1075` of `Exact.stages`, in the complex modulus, with `κ = 35/2^53` and `mass b` the sum of `‖x_j‖` over block `b`'s subsequence. |
| `twiddle_half`, `table_approx_tight`, `factor_norm` | For `t < n/2` the sine and cosine errors are at most `15/2^53` each.  The modulus of the complex error is at most `22/2^53`. |
| `butterfly_of_norm`, `final_bound_tight` | A factor with modulus error `δ` multiplies the input error by at most `1 + δ` before arithmetic rounding.  For the radix-2 table, the error after the last stage is at most `m (36/2^53) M + 2^m/2^1072`. |
| `butterfly` | One rounded butterfly `u ± w v` lies within `E_u + (1 + 2^-47) E_v + m_v/2^47 + (2(m_u + E_u) + 13(m_v + E_v))/2^53 + 7/2^1075` of the exact one, for operands within `E_u`, `E_v` of exact values of modulus at most `m_u`, `m_v`. |
| `entry_block`, `copy_get`, `table_approx` | A stage's two floats at position `e 2^s + K` of block `B` in the form of `Exact.stage_block`; the bit-reversed copy; and a table entry as `cpx c (-s)` within `2^-48` per part of `Exact.twiddle m t`. |
| `ifft_master` | The export `ifft`, on any array from a store with room for `compiled.ifft.bound`, returns without a trap.  A nonempty result comes from `2 · 2^m` finite floats with `M ≤ 2^1000` and holds `2 · 2^m` floats, each finite and within `(m (5/2^49) + 2^-52) M/2^m + 2^-1071` of its part of `(1/2^m) Σ_j x_j e^(2πijk/2^m)`.  Every other array gives the empty array, and `2 · 2^m` finite floats with `M ≤ 2^1000 - 2^981` give a nonempty result. |
| `ifft_error`, `ifft_error_of`, `ifftWith_reject`, `ifftWith_reject_mass`, `ifftWith_nonempty`, `ifftWith_size` | The same for the Lean function `ifft`. |
| `ifft_bound`, `ifft_bound_reject` | `compiled.ifft.bound xs = 8 (2^m/2 · 2) + 48 · 2^m + 224` for `2 · 2^m` floats that `massOk` accepts, `56n + 224` bytes for `n ≥ 2`, and 56 for every other array. |
| `ifft_fft_error` | For `2 · 2^m` finite floats, `m ≤ 28`, with `M ≤ 2^970`, every float of `ifft (fft xs)` is finite and within `(m (5/2^47) + 2^-50) M + 2^m/2^1069` of the float of `xs` at its index. |
| `fftBatch_master` | The export `fftBatch`, on any `n` and array from a store with room for `compiled.fftBatch.bound`, returns without a trap.  A nonempty result comes from `n = 2^m` and `2 · 2^m · b` finite floats with `b > 0` and holds as many floats; each signal `c < b` has mass `M_c ≤ 2^1000`, and the floats of block `c` are finite and lie within `m (5/2^49) M_c + 2^m/2^1072` of the parts of that signal's transform.  Every other input gives the empty array, and `n = 2^m` with `2 · 2^m · b` finite floats, `b > 0`, and `M_c ≤ 2^1000 - 2^981` for every signal gives a nonempty result. |
| `fftBatch_eq`, `fftBatch_get`, `fftBatchWith_reject`, `batch_ok`, `batch_cond` | When every signal passes `massOk`, float `j` of block `c` of `fftBatch (2^m) xs` is float `j` of `fft (blockOf xs (2^m) c)`; every other input gives the empty array; and the program's loop of tests passes exactly when every signal passes. |
| `fftBatch_bound`, `fftBatch_bound_reject` | `compiled.fftBatch.bound (2^m, xs) = 8 (2^m/2 · 2) + 8 · xs.size + 32 · 2^m + 224` for `2 · 2^m · b` floats with `b > 0` whose signals pass `massOk`, and 56 otherwise. |
| `ifftBatch_master` | The export `ifftBatch`, on any `n` and array from a store with room for `compiled.ifftBatch.bound`, returns without a trap.  A nonempty result comes from `n = 2^m` and `2 · 2^m · b` finite floats with `b > 0` and holds as many floats; each signal `c < b` has mass `M_c ≤ 2^1000`, and the floats of block `c` are finite and lie within `(m (5/2^49) + 2^-52) M_c/2^m + 2^-1071` of the parts of that signal's inverse transform `(1/2^m) Σ_j x_j e^(2πijk/2^m)`.  Every other input gives the empty array, and `n = 2^m` with `2 · 2^m · b` finite floats, `b > 0`, and `M_c ≤ 2^1000 - 2^981` for every signal gives a nonempty result. |
| `ifftBatch_eq`, `ifftBatch_get`, `ifftBatchWith_reject`, `ifftBatchWith_nonempty`, `ifft_get` | When every signal passes `massOk`, float `j` of block `c` of `ifftBatch (2^m) xs` is float `j` of `ifft (blockOf xs (2^m) c)`; every other input gives the empty array; and float `j` of `ifft xs` is float `j` of the transform proper of the conjugate signal divided by `2^m`, negated at the odd positions. |
| `ifftBatch_bound`, `ifftBatch_bound_reject` | `compiled.ifftBatch.bound (2^m, xs)` equals the bound of `fftBatch` for `2 · 2^m · b` floats with `b > 0` whose signals pass `massOk`, and 56 otherwise. |
| `Exact.dftRing_inversion` | In a field with `-1 ≠ 1`, for `ω ω' = 1` and `ω^(2^(m-1)) = -1` when `m > 0`, `dftRing ω' (2^m) (dftRing ω (2^m) x) l = 2^m x l` for `l < 2^m`. |
| `Exact.ifft_eq_idft`, `Exact.idft_dft`, `Exact.dft_idft`, `Exact.ifft_fft`, `Exact.fft_ifft` | The inverse radix-2 algorithm equals the inverse transform, and each transform undoes the other, exactly, at every position below `2^m`. |
| `Exact.idft_re`, `Exact.idft_im` | The parts of `idft m X k` as `(Σ_j (Re X_j cos θ_jk - Im X_j sin θ_jk))/2^m` and `(Σ_j (Re X_j sin θ_jk + Im X_j cos θ_jk))/2^m`. |
| `Exact.fft_eq_dft` | For every `m`, every `x : ℕ → ℂ`, and every `k < 2^m`, `fft m x k = dft m x k`. |
| `Exact.radix2_eq_dftRing` | In a commutative ring, `radix2 tw m x k = Σ_(j<2^m) x j ω^(jk)` for `k < 2^m`, when `tw t = ω^t` for `t < 2^m / 2` and, for `m > 0`, `ω^(2^(m-1)) = -1`. |
| `Exact.stages_eq` | Under the same hypotheses, after `s ≤ m` stages position `b 2^s + k`, for `b < 2^(m-s)` and `k < 2^s`, holds `Σ_(t<2^s) x (bitrev (m-s) b + t 2^(m-s)) ω^(2^(m-s) t k)`, the transform of length `2^s` of a subsequence. |
| `Exact.stage_block` | Position `e 2^s + K` of block `B` after stage `s`, with `e < 2` and `K < 2^s`, is `A (2B 2^s + K) + (-1)^e tw (K 2^(m-1-s)) A ((2B+1) 2^s + K)`. |
| `Exact.bitrev_bitrev`, `Exact.bitrevPerm` | Bit reversal is an involution below `2^m`, and `bitrevPerm m` is the permutation of `Fin (2^m)` that it defines. |
| `Exact.dft_re`, `Exact.dft_im` | The real and imaginary parts of `dft m x k` as the cosine and sine sums above, with `θ_jk = 2πjk/2^m`. |
| `File.fft_file`, `File.fft_file_decode` | `build/verified/fft.wasm` holds the encoding of `compiled.module` and decodes to the module of `compiled.bytes`. |

All names lie in the namespace `Library.Numerics.Fourier.Fft`, and `#print axioms` of each theorem of the table names only `propext`, `Classical.choice`, and `Quot.sound`.  The error clauses of `fft_master` hold for every nonempty result, because the program returns one only for finite floats with `M ≤ 2^1000`, for which every intermediate value lies far below the overflow threshold `2^1024`.  The size of an array in the module's memory, fewer than `2^29` words, gives `m ≤ 27`, and the room for the allocation bound that every `Verified.Master` statement assumes, which with the input's `16n` bytes and `fft_bound` fits a memory of `2^32` bytes only for `m ≤ 26`, limits the calls that the theorem covers.  For the arrays of finite floats with `2^1000 - 2^981 < M ≤ 2^1000`, a band of relative width `2^-19` below the premise, the theorem does not state whether the result is empty: the rounding of the test determines it.  The bounds compare real values, so they do not distinguish `-0` from `+0`, and for an input of zeros they allow results up to `2^m/2^1072`.

The bound of `fft_master` grows with `m = log₂ n`, where that of `dft_master` is `(γ_(n-1) + 2^-46) M + n/2^1071` with `γ_k = k/(2^53 - k)`.  In units of `u M`, `u = 2^-53`, the first is `80m` and the second about `n + 127`, so that the bound of `fft` is the larger for `n` from 4 to 512 and the smaller from `n = 1024` on: 800 against 1,151 at `n = 2^10`, and 1,600 against about `2^20` at `n = 2^20`.  The stage proof gives a smaller bound.  The factor contributes at most `22u` and the arithmetic at most `13u`.  `final_bound_tight` bounds the relative term by `36m` in units of `u M`.

The proof of `fft_master` composes five results.  [The test](Check.lean) bounds the rounded sum of magnitudes after `K` terms between `(1 - u)^K` and `(1 + u)^K` times the exact sum, from the rounding lemmas `fadd_rel` and `fadd_nonfinite` of the polynomial family, which gives `massOk_sound` and `massOk_complete`.  [The schedule](Schedule.lean) states the program in natural numbers: `levels_pow` and `reverse_toNat` give the loop count and the bit reversal, `fftWith_reject`, `fftWith_reject_mass`, and `fftWith_eq` the outcomes, `stageInto_eq` shows that a stage builds the same array whatever its second buffer held, and `entry_block` restates the word arithmetic of `entry` in the indices of `Exact.stage_block`.  [The butterfly](Butterfly.lean) bounds one butterfly in the complex modulus, from the binary64 calculus `LeanExe.ProofKit.F64Approx`: since `‖w̃ ṽ - w v‖ ≤ ‖w̃‖ ‖ṽ - v‖ + ‖v‖ ‖w̃ - w‖`, the error of `v` grows only by the factor's modulus `1 + 22/2^53`, where a bound on each part separately would grow by `√2` per stage.  [The error analysis](Error.lean) is an induction over the stages on blocks: the exact values of a block have modulus at most its mass (`stages_norm_le`, from `Exact.stages_eq`), the masses of blocks `2B` and `2B + 1` add up to that of block `B` (`mass_succ`), and the recurrence of the bounds `e ← (1 + κ) e + κ` gives `(1 + κ)^m - 1 ≤ 36m/2^53` by Bernoulli's inequality and `gamma_pow`; `core_error` states the result for the transform proper, and `fft_error` combines it with `massOk_sound`.  [The master theorem](Master.lean) applies `Verified.Master.of_trapFree` to the generated `compiled.fft.trapFree` and the domain of every array.

[The inverse's error](Inverse.lean) applies `core_error` to the conjugate signal, whose mass is that of the signal, and adds the rounding of the division by the exact `2^m`.  [The round trip](RoundTrip.lean) composes `fft_error_of`, the mass of its result, at most `2^(m+1) (M + E)`, which lies below `2^1000 - 2^981` when `M ≤ 2^970`, so that `ifft` accepts it, `ifft_error_of` on that result, and the exact inversion `Exact.idft_dft`: the errors `E` of the inverse's operands change the exact inverse by at most `2E`.  [The batch](Batch.lean) proves that the program's loop of tests passes exactly when every signal passes (`batch_ok`), identifies the test of a signal with the test of its block (`massOk_block`), and proves by induction over the outer loop an invariant that states each finished block's floats as those of `fft` of its signal: `loadBlock_eq` identifies the loaded buffer with `copy` of the signal, `stage_loop_pair` runs the stages and keeps the size of the second buffer, and `loop_store` writes the block.  [The batched inverse](InverseBatch.lean) uses the same induction: `loadConj_eq` identifies the loaded buffer with `copy` of the conjugate signal, the stages give the transform proper of the conjugate, `loop_store_map` writes the divided floats, and `ifft_get` identifies them with the floats of `ifft` of the signal, whose error `ifft_core_error` bounds.  [The inverse's master theorem](InverseMaster.lean), [the batch's](BatchMaster.lean), and [the batched inverse's](InverseBatchMaster.lean) follow the form of `fft_master`.

## Error in the complex norm

Put `S = Σ ‖xⱼ‖`, `n = 2^m`, and `u = 2⁻⁵³`.  [The file proofs](../../../../docs/performance/fft.md#proof) connect the following bounds to the canonical, O3, and runtime Wasm files.  Each bound applies to the modulus of the complex error at every output.  The forward and inverse bounds assume the input passes the mass test.  For a round trip, finiteness and `S ≤ 2^970` suffice for both tests.

| Computation | Error bound |
|---|---|
| [Forward](Propagation.lean), `fft_radius` | `36 m u S + n / 2^1072` |
| [Inverse](InverseRadius.lean), `ifft_radius` and [its bound](RoundRadius.lean) | `(36 m + 3) u S / n + 1 / 2^1071` |
| [Round trip](RoundRadius.lean), `roundtrip_complete` | `(72 m + 4) u S + n / 2^1070` |
| [Batched round trip](BatchRound.lean), `Rectangle.batch_roundtrip` | The round-trip bound with `S` computed separately for each signal. |

`ifft_propagate` adds the mean of the input error bounds to the inverse transform's own error.  The proof uses the norm of the complex error through conjugation and adds the two coordinate bounds for the final division.

## Evidence

[The execution test](../../../../docs/performance/fft.md) compares the canonical, O3, and runtime files at lengths from 64 to 65,536.  The batch proof covers every call, including warm-up and input placement.  `make fft-files` also checks [the round trip](../../../../tests/TestSupport/FftRoundtrip.lean) in one instance.  The inverse borrows the array that the forward call returns.  The proof accounts for the heap and the trigonometric tables across the two calls.

The commands below ran on an AArch64 Linux host with Lean v4.36.0 and Wasmtime 44.  `make fft` runs [the family's check](../../../../tests/fft/check.py), which calls `fft` and the family's `dft` in the Wasmtime host and computes, with Python's integers and fractions, an enclosure of each part of the exact transform: `π` between partial sums of Machin's formula, each factor between partial sums of Taylor's series at the ends of its reduced angle's enclosure, rounded outward to multiples of `2^-200`, and interval sums of the exact products of the binary64 inputs.  It fails when the distance from a part of `fft`'s result to the far end of the enclosure exceeds the bound of `fft_master`, when an input that the master theorems require the programs to accept gives the empty array, and when an input with a NaN, an infinity, or a mass above `2^1000` gives a nonempty result.

| Command | Result |
|---|---|
| `lake -K leanThreads=1 build` of the modules of this directory, `Library.Masters`, `Library`, `Library.Native`, and `verified-cases-fft` | Built; the master theorems and the bounds use `propext`, `Classical.choice`, and `Quot.sound`. |
| `make file-fft` | `fft_file` and `fft_file_decode` hold, with the three axioms. |
| `make cases-fft` | 198 cases of [the case generator](../../../../tests/TestSupport/Modules/Fft.lean), 84 of `fft`, 84 of `ifft`, 15 of `fftBatch`, and 15 of `ifftBatch`, agree with native Lean in Wasmtime, each with two live blocks after the call and the allocation counts that the generator states. |
| `make native-verified-fft` with CompCert 3.18 for AArch64 | The module translated to C, clightgen's reading equal to the translation, and the 198 cases agree. |
| `make baremetal-verified-fft` | The 198 cases agree on QEMU's AArch64 virt machine without an operating system, within the stack bound of each function. |
| `make fft` | 14,330 coordinates of 35 signals passed the forward and inverse bounds.  For complex error, the largest ratios to the bounds were 0.02456 forward, 0.08513 inverse, and 0.00216 for the round trip.  Both exports rejected 7 invalid lengths, 24 arrays with a nonfinite part, and 4 above the mass bound.  Both batch exports matched the separate transforms bit for bit on 6 batches, followed the length rule on 6 inputs, and rejected 3 batches with an invalid signal. |

The check's signals are random dyadic parts for each `m` from 0 to 10, and for `m = 3, 6, 9` an impulse, a constant, the alternating signal, values `±2^40` with small perturbations, parts of magnitudes from `2^-60` to `2^60`, subnormal parts, and parts near the magnitude premise, with `M` below `2^999`; and for `m = 2` and `m = 10`, parts of magnitude `2^(999-m) - 2^(980-m)`, whose mass is `2^1000 - 2^981`, the largest that the test must accept.  A two-element signal with four coordinates equal to `5 · 2^966` has `S < 2^970 < M`.  The complex bound covers this signal as well as the 29 round trips with `M ≤ 2^970`.  The rejected arrays put a NaN, `+∞`, or `-∞` at the first, a middle, or the last float of arrays of `2 · 2^m` floats for `m = 0, 2, 5`, and the arrays above the mass bound have masses `2^1000 + 2^945`, `2^1000 + 2^-1074`, `2^1001`, and two floats at the largest finite value, whose rounded sum overflows.  The table gives the largest error over the signals of normal magnitude in units of `u M`, `u = 2^-53`; on the subnormal signals the largest errors were 13 and 30 units of `2^-1074` for `fft` and `dft`.  Both exports compute the same transform with operations in different orders, so their results differ by rounding alone; the table compares each with the exact transform.

| `m` | `fft` error / `u M` | `dft` error / `u M` | `fft` bound / `u M` |
|---|---|---|---|
| 2 | 0.25 | 0.91 | 160 |
| 4 | 0.53 | 1.39 | 320 |
| 6 | 4.25 | 5.59 | 480 |
| 8 | 0.43 | 0.96 | 640 |
| 9 | 5.25 | 5.72 | 720 |
| 10 | 1.80 | 5.70 | 800 |

The inverse's errors stay within a few units of `u M / n`, against `80m + 2` units in its bound, and the round trip's within one unit of `u M`, against `320m + 8` units.

| `m` | `ifft` error / `u M/n` | round-trip error / `u M` |
|---|---|---|
| 2 | 0.25 | 0.23 |
| 4 | 0.37 | 0.10 |
| 6 | 5.17 | 0.93 |
| 8 | 0.50 | 0.02 |
| 9 | 5.25 | 0.97 |
| 10 | 1.70 | 0.01 |

The time per call that the host's bench mode reports, with the module's instantiation of 0.3 to 0.8 ms apart, grows as `n log n` for `fft` and `ifft` and as `n²` for `dft`; `ifft` adds 3.8 to 6.1% for the conjugate and the division.

| `m` | `fft` (µs) | `ifft` (µs) | `dft` (µs) |
|---|---|---|---|
| 4 | 1.9 | 2.0 | 3.5 |
| 6 | 8.5 | 8.9 | 34.1 |
| 8 | 37.5 | 39.8 | 474.7 |
| 10 | 172.3 | 179.8 | 7,337.3 |
| 12 | 779.4 | 809.0 | 118,209.1 |
| 14 | 3,482.4 | 3,638.4 | not run |
| 16 | 15,585.6 | 16,192.4 | not run |
| 18 | 68,197.1 | 71,903.1 | not run |

The batches' time per signal, against one call of `fft` or `ifft`, shows the saving of one table for all signals and of the host's call per signal; the saving falls as `n` grows and the table's share of the work with it.  From `m = 6` to `m = 10`, `ifftBatch` took 1.7, 1.0, and 0.8% more time per signal than `fftBatch`, against 6.0, 6.5, and 5.9% more for `ifft` than for `fft` per call, and at `m = 4` it took 1.1 µs against 1.0 µs, which the table prints to two digits.

| `m` | signals | `fftBatch` per signal (µs) | `fft` per call (µs) | `ifftBatch` per signal (µs) | `ifft` per call (µs) |
|---|---|---|---|---|---|
| 4 | 256 | 1.0 | 1.9 | 1.1 | 2.1 |
| 6 | 64 | 5.8 | 8.3 | 5.9 | 8.8 |
| 8 | 16 | 29.5 | 37.2 | 29.8 | 39.6 |
| 10 | 4 | 148.5 | 170.3 | 149.7 | 180.4 |

## Limits and follow-on

The largest measured component errors in the table were `0.56u` at `n = 8` and `3.07u` at `n = 1024`, against the `15u` proved by `twiddle_half`.  The programs reject every input with a NaN or an infinity and every input of mass above `2^1000`, where an intermediate value could overflow, so that data of larger magnitude needs scaling before the call; the rounding of the test may also reject a mass between `2^1000 - 2^981` and `2^1000`.  The `fft` export computes its `n/2` factors on every call, with the trigonometric routines of the Fourier family, and it accepts powers of two only.

The test of `ifft` applies the bound to the spectrum, whose mass is `2^m` times that of the signal for an impulse, so that `ifft` rejects the spectra of some signals that `fft` accepts.  The signals of a batch share one length, and one signal that fails the test makes the whole batch return the empty array.  `ifftBatch` tests the mass of each spectrum, so that it can reject the output of `fftBatch` on signals that `fftBatch` accepted, as `ifft` can for `fft`.  `Exact.dftRing_inversion` assumes `-1 ≠ 1`, which is unnecessary in characteristic 2, where the premise forces both sides to 0.  A bridge from the discrete transform to the Fourier coefficients of a continuum function, with its error, is a separate theorem, which [the bridge to Fourier coefficients](../Bridge/README.md) provides for periodic functions with a bounded second derivative.

## References

- James W. Cooley and John W. Tukey, An algorithm for the machine calculation of complex Fourier series, Mathematics of Computation 19 (1965), pages 297–301
- [Discrete Fourier transform](../README.md)

The radix-2 algorithm is the decimation-in-time form usually attributed to Cooley and Tukey (1965).
