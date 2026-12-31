# Two in-place binary64 FFTs in Wasm

`make fft-simd` emits `build/fft/paired.wasm` and `build/fft/scalar.wasm`, checks their file proofs, and compares their results with Lean in Wasmtime.  `make fft-simd-bench FFT_CPU=2` adds timings on one Linux CPU.  Both targets run after a checked `make build` and use the repository's Wasmtime C library.  The [four library exports](../../Library/Numerics/Fourier/Fft/README.md) keep their original array interface.

The two files operate on two complex rows of length `n = 2^m` with `0 ≤ m ≤ 26`.  The rows share the twiddle table and permutation.  Each vector operation combines corresponding components from different rows, preserving the order of the multiplications and additions within each row.  The scalar comparison changes the arithmetic in the butterfly.  Both implementations use vector loads and stores for the permutation and scalar instructions for inverse conjugation and scaling.

## Calling the files

Each file exports `memory`, `fft`, and `ifft`.  Each function takes five `i32` arguments in this order and writes both results in place.  The addresses and lengths count bytes.  The contiguous layout starts at `base = 64`.

| Argument | Value | Region |
| --- | --- | --- |
| `base` | 64 | At index `j`, four little-endian binary64 values at `base + 32j` in order `Re x[j], Re y[j], Im x[j], Im y[j]` |
| `phase` | `base + 32n` | One real and imaginary pair per twiddle, in the order of the Lean table |
| `length` | `32n` | Combined length of both rows |
| `start` | `phase + 16 floor(n/2)` | Pairs of little-endian 32-bit addresses to exchange, in increasing order of the smaller index |
| `stop` | `start + 8 × pairs` | First byte past the plan |

[The plan constructor](../../tests/TestSupport/FftVector/Payload.lean) computes the addresses and the bytes between `phase` and `stop`.  [The input program](../../tests/fft/SimdInputs.lean) writes these bytes to `build/fft/simd-N-plan.bin` and the interleaved rows to `build/fft/simd-N-packed.bin` for each tested length `N`.  The [C host](../../tests/fft/simd.c) grows the exported memory to cover `stop`, loads the plan once, and replaces only the data between calls.  A round trip calls `ifft` directly on the output of `fft`.

The host supplies the addresses, the exact plan, and two inputs of the same length that pass the library's `massOk` test.  The raw entry points assume these conditions.  For a round trip the two forward results must also pass.  Finite input components and a sum of complex magnitudes at most `2^970` per row suffice for both checks.  The library exports perform their own input checks.

## File proofs

The [file theorems](../../tests/fft/SimdFiles.lean) establish validity and decoding of the exact files and apply [the common execution theorem](../../tests/TestSupport/FftVector/Pair.lean).  Each call terminates and writes the bits of the corresponding Lean result.  The [forward](../../tests/TestSupport/FftVector/Plan.lean) and [inverse](../../tests/TestSupport/FftVector/Inverse.lean) results include bounds in the complex norm.  With `S` the sum of input magnitudes for one row, the error at each position after a round trip is at most `(72m + 4) S / 2^53 + n / 2^1070`.

The proof covers arbitrary sequences of valid requests sharing one plan.  Each call preserves the page count and the store outside the two rows.  [The capacity proof](../../tests/TestSupport/FftVector/Setup.lean) bounds `stop` by `64 + 44n`, since the permutation exchanges at most `floor(n/2)` pairs.  At 4,096 points the rows and plan end at byte 180,032 and fit in three 64 KiB pages.

The [checker](../../tests/fft/modules.py) replays the declarations in the Lean kernel and audits the axioms of the proofs and their imports.  [The statement check](../../tests/fft/SimdAudit.lean) compares the byte literals with the files and checks the two execution statements and the O3 recipe and batch theorem.  The proofs use Talos's Wasm semantics.  The C host, Wasmtime, and the timing code receive execution tests.

## Measurement

[The benchmark](../../tests/fft/simd.py) tests both directions and direct round trips at all powers of two from 1 through 65,536.  It checks the packed input, compares every word of both prepared results with Lean, checks the plan after each call or round trip, and checks the memory outside the buffers.  The O3 host records allocation and release counts in a separate call and returns the last timed result for comparison.  [The batch proof](../../tests/TestSupport/FftPartitions.lean) covers its warm-up and timed calls with an upper bound of `4288 + (calls + 1)(104n + 280)` bytes.

The timed comparison runs the six orders of O3, scalar, and paired four times at each selected length.  Each batch has one warm-up.  The time per pair includes the Wasmtime call.  The prepared files have separate timers for packing and unpacking, module creation, instance setup, and copying the plan.  The input program times plan generation in the Lean interpreter.  The report in `build/fft/simd-CPU.json` retains the individual batches, file digests, and process measurements.

## Native comparisons

`make fft-reference-bench FFT_CPU=2` times the paired file beside [FFTW 3.3.11](https://www.fftw.org/download.html) and [RustFFT 6.4.1](https://docs.rs/rustfft/6.4.1/rustfft/).  It requires a C compiler, Cargo, and Rust.  `make fft-references` builds and tests FFTW and builds the two comparison programs.  The FFTW source archive has a pinned SHA-256 and the Rust build uses the [Cargo lock file](../../tests/fft/reference/Cargo.lock).  The downloads, C library, Cargo home, and native programs reside in `build/fft/reference/`.  Both native builds target the CPU of the build machine.  The FFTW rule checks for a [planning timer](https://www.fftw.org/fftw3_doc/Cycle-Counters.html) because FFTW can fall back to an estimated cost even with `FFTW_MEASURE`.  On AArch64 it enables the Arm virtual counter, which the operating system must allow user processes to read.  The JSON report lists the timer and SIMD features of the build.

The [C program](../../tests/fft/reference/fftw.c) uses [an in-place batch of two transforms](https://www.fftw.org/fftw3_doc/Advanced-Complex-DFTs.html) with [measured planning](https://www.fftw.org/fftw3_doc/Planner-Flags.html).  The [Rust program](../../tests/fft/reference/main.rs) uses the [planner](https://docs.rs/rustfft/6.4.1/rustfft/struct.FftPlanner.html) and supplies [a reusable scratch buffer](https://docs.rs/rustfft/6.4.1/rustfft/trait.Fft.html).  Both time one call on two consecutive rows, including division by the row length for the inverse.  The timer excludes planning and reloading the data.  The report separates those costs and gives process peak resident memory.  The external scratch count includes only bytes supplied by the caller.  FFTW manages its own workspace.

[The comparison](../../tests/fft/reference.py) uses all six orders four times each.  Each native program checks that every timed result matches the warm-up bit for bit.  FFTW can choose different plans in different processes.  For each distinct result the driver checks every component against Lean using integer multiples of `2^-1074`.  For a row of length `n = 2^m`, let `A` sum the absolute values of the real and imaginary components of the input.  The difference limit is `36m A / 2^53 + n / 2^1072` forward and `(36m + 3) A / (n × 2^53) + 1 / 2^1071` inverse.  These are test tolerances for the native programs.  The formal error bounds apply to the Wasm file.  `build/fft/reference-CPU.json` records the maximum fraction of the tolerance used in each batch.
