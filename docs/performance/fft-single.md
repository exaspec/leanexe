# One binary64 FFT in two Wasm lanes

`make fft-single` checks the scalar and SIMD files and runs both in Wasmtime after a checked `make build`.  `make fft-single-bench FFT_CPU=2` also times the standard O3 module and the [isolated FFTW and RustFFT builds](fft-simd.md#native-comparisons) on one Linux CPU.  The latter target needs a C compiler, Cargo, and Rust.

Each file transforms one complex row of length `n = 2^(m+1)` for `0 ≤ m ≤ 26`.  The [paired kernel](fft-simd.md) computes the first `m` stages on the even and odd samples in parallel.  The final stage combines the two lanes with the same binary64 multiplications, additions, and subtractions as the [library FFT](../../Library/Numerics/Fourier/Fft/README.md).  The scalar comparison changes the arithmetic of the paired stages.  Both files use vector moves for bit reversal and scalar arithmetic for the final stage.

## Calling the files

`build/fft/single.wasm` and `build/fft/single-scalar.wasm` export `memory`, `fft`, and `ifft`.  Each function takes the five `i32` arguments of the [paired call](fft-simd.md#calling-the-files) for rows of length `n/2`, with no return values.  Each call overwrites its input.  The contiguous layout uses the following byte addresses.

| Argument | Value |
| --- | --- |
| Base | 64 |
| Half-size twiddles | `base + 16n` |
| Data length | `16n` |
| First swap | `base + 16n + 16 floor(n/4)` |
| End of swaps and first final-stage twiddle | First swap plus eight bytes per swap |

The [Lean inputs](../../tests/fft/SimdInputs.lean) include the complete plan for each test.  At the second argument, the plan starts with the half-size coefficients and swap addresses from `FftVector.Plan.payload`.  At the fifth argument, `FftVector.Single.payload` adds `n/2` pairs of little-endian binary64 words for the real and sine components of the full table.  The total, including the first 64 bytes, fits in `64 + 30n` bytes.  The host grows memory before installing the plan.  Calls preserve the plan and the page count.

At byte `base + 32i`, with `0 ≤ i < n/2`, the input words are `Re x[2i], Re x[2i+1], Im x[2i], Im x[2i+1]`.  The output words are `Re y[i], Re y[i+n/2], Im y[i], Im y[i+n/2]`.  A round trip restores the contiguous complex array and packs that array in even and odd order before the inverse.  The [C test](../../tests/fft/simd.c) compares both packed inputs with Lean.

## Proofs

[The split proof](../../tests/TestSupport/FftVector/Decimation.lean) follows the high bit of a bit-reversed address to the low bit of the input index.  Before the last stage, the coefficient at index `2k` of the full table equals the coefficient at `k` of the half-size table.  Equality of the rounded quotients follows from exact conversion of the unsigned integers and congruence of rational rounding.  The proof then uses the same trigonometric functions on identical arguments.  Induction on the stage number identifies each stored sample with its counterpart in the full transform.

[The last loop](../../tests/TestSupport/FftVector/Last.lean) reads one row and its twiddle before replacing the row.  The inverse conjugates the input first, then conjugates the final butterfly results and divides by the full length during the stores.  [The execution theorem](../../tests/TestSupport/FftVector/SingleRun.lean) composes the permutation, paired stages, and last loop.  It requires the library's size and mass checks and a loaded plan and input.  It gives the same results and error radii as `fft` and `ifft`.

[The file proofs](../../tests/fft/SingleFiles.lean) establish Wasm validity, decoding, and [execution, readout, and repeated calls](../../tests/TestSupport/FftVector/Single.lean) for the exact bytes.  The round-trip theorem applies when the input and forward result pass the checks.  A separate sufficient condition requires finite input components and a sum of complex norms at most `2^970`.  The target replays the proofs, audits their axioms, and checks the statements and file bytes.  The Wasmtime engine, host copies, timers, and native reference programs remain outside the Lean proofs.

## Measurement

The [driver](../../tests/fft/single.py) checks every power of two from 2 through 65,536 in both directions and in round trips.  Timings cover seven lengths from 16 through 65,536.  Each batch starts with an untimed call.  Each of 24 rounds measures both prepared files, a second run of the scalar file, O3, FFTW, and RustFFT.  Each path occupies each position equally often.  Results in `build/fft/single-CPU.json` include input hashes, file hashes, plan and setup times, the timed batches, and peak process memory.

The prepared Wasm time includes packing, the export call, and readout.  The native time includes copying the input into the contiguous result buffer, execution, and inverse normalization.  O3's call time includes work inside the module, including plan construction and allocation.  Its host places the input before starting the timer and reads the result afterwards.  Each result comparison runs outside the timed interval.  The native comparisons use the [component tolerance](fft-simd.md#native-comparisons) from the two-row test.
