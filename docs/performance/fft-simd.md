# Two in-place binary64 FFTs in Wasm

`make fft-simd` emits `build/fft/paired.wasm` and `build/fft/scalar.wasm`, checks their file proofs, and compares their results with Lean in Wasmtime.  `make fft-simd-bench FFT_CPU=2` adds timings on one Linux CPU.  Both targets run after a checked `make build` and use the repository's Wasmtime C library.  The [four library exports](../../Library/Numerics/Fourier/Fft/README.md) keep their original array interface.

[A separate pair of files](fft-single.md) uses the same stages on the even and odd samples of one transform.  The two files here operate on two complex rows of length `n = 2^m` with `0 ≤ m ≤ 26`.  The rows share the twiddle table and permutation.  Each vector operation combines corresponding components from different rows, preserving the order of the multiplications and additions within each row.  The scalar comparison changes the arithmetic in the butterfly.  Both implementations use vector loads and stores for the permutation and scalar instructions for inverse conjugation and scaling.

## Calling the files

Each file exports `memory`, `fft`, and `ifft`.  Each function takes five `i32` arguments in this order and writes both results in place.  The addresses and lengths count bytes.  The contiguous layout starts at `base = 64`.

| Argument | Value | Region |
| --- | --- | --- |
| `base` | 64 | At index `j`, four little-endian binary64 values at `base + 32j` in order `Re x[j], Re y[j], Im x[j], Im y[j]` |
| `phase` | `base + 32n` | One real and imaginary pair per twiddle, in the order of the Lean table |
| `length` | `32n` | Combined length of both rows |
| `start` | `phase + 16 floor(n/2)` | Pairs of little-endian 32-bit addresses to exchange, in increasing order of the smaller index |
| `stop` | `start + 8 × pairs` | First byte past the plan |

For `n = 2^m`, the [exact number of swaps](../../tests/TestSupport/FftVector/Setup.lean) is `pairs = (n − 2^ceil(m/2)) / 2`.  Reversing the low `m` bits fixes the indices whose `m` bits read the same in both directions.  The first `ceil(m/2)` bits determine such an index.  Each remaining index belongs to one exchanged pair.

[The plan specification](../../tests/TestSupport/FftVector/Payload.lean) defines the bytes between `phase` and `stop`.  The [generator](../../tests/TestSupport/FftVector/Prepare.lean) reverses the low and high halves of each index by lookup and writes the bytes into a preallocated array.  `FftVector.Prepare.payload_eq` proves that the result equals `FftVector.Plan.payload` for every plan.  [The input program](../../tests/fft/SimdInputs.lean) writes these bytes to `build/fft/simd-N-plan.bin` and the interleaved rows to `build/fft/simd-N-packed.bin` for each tested length `N`.  The [C host](../../tests/fft/simd.c) grows the exported memory to cover `stop`, loads the plan once, and replaces only the data between calls.  A round trip calls `ifft` directly on the output of `fft`.

The host supplies the addresses, the exact plan, and two inputs of the same length that pass the library's `massOk` test.  The raw entry points assume these conditions.  For a round trip the two forward results must also pass.  Finite input components and a sum of complex magnitudes at most `2^970` per row suffice for both checks.  The library exports perform their own input checks.

## File proofs

The [binary rules](../../LeanExe/Encoding/BinaryReview.md) and [type rules](../../LeanExe/Encoding/ValidityReview.md) cover `v128`, `v128.load`, `v128.load64_splat`, `v128.store`, and `f64x2.add`, `f64x2.sub`, and `f64x2.mul`.  [The two-lane proof](../../tests/TestSupport/FftVector/Lanes.lean) relates these operations to pairs of binary64 values.  The module definitions use the Wasm instructions directly.

The [file theorems](../../tests/fft/SimdFiles.lean) establish validity and decoding of the exact files and apply [the common execution theorem](../../tests/TestSupport/FftVector/Pair.lean).  Each call terminates and writes the bits of the corresponding Lean result.  The [forward](../../tests/TestSupport/FftVector/Plan.lean) and [inverse](../../tests/TestSupport/FftVector/Inverse.lean) results include bounds in the complex norm.  With `S` the sum of input magnitudes for one row, the error at each position after a round trip is at most `(72m + 4) S / 2^53 + n / 2^1070`.

The proof covers arbitrary sequences of valid requests sharing one plan.  Each call preserves the page count and the store outside the two rows.  [The capacity proof](../../tests/TestSupport/FftVector/Setup.lean) bounds `stop` by `64 + 44n`, since the permutation exchanges at most `floor(n/2)` pairs.  At 4,096 points the rows and plan end at byte 180,032 and fit in three 64 KiB pages.

The [checker](../../tests/fft/modules.py) replays the declarations in the Lean kernel and audits the axioms of the proofs and their imports.  [The statement check](../../tests/fft/SimdAudit.lean) compares the byte literals with the files and checks the two execution statements and the O3 recipe and batch theorem.  The proofs use Talos's Wasm semantics.  The C host, Wasmtime, and the timing code receive execution tests.

In a test at [6b7ef3653](https://github.com/exaspec/leanexe/tree/6b7ef365379dedcbd0f3bf2628ded5b41ae4bd67), changing `0xf2` to `0xf1` at offset 144 of `paired.wasm` replaced the first `f64x2.mul` with `f64x2.sub`.  The altered 683-byte file passed `wasm-tools validate`.  The statement check identified the changed byte, and Lean rejected the encoding equality `paired.encoded` when checking the altered file.

## Measurement

[The benchmark](../../tests/fft/simd.py) tests both directions and direct round trips at all powers of two from 1 through 65,536.  It checks the packed input, compares every word of both prepared results with Lean, checks the plan after each call or round trip, and checks the memory outside the buffers.  The O3 host records allocation and release counts in a separate call and returns the last timed result for comparison.  [The batch proof](../../tests/TestSupport/FftPartitions.lean) covers its warm-up and timed calls with an upper bound of `4288 + (calls + 1)(104n + 280)` bytes.

The timed comparison runs the six orders of O3, scalar, and paired four times at each selected length.  Each batch has one warm-up.  The time per pair includes the Wasmtime call.  The prepared files have separate timers for packing and unpacking, module creation, instance setup, and copying the plan.  The input program times plan generation in the Lean interpreter.  The report in `build/fft/simd-CPU.json` retains the individual batches, file digests, and process measurements.

## Wasmtime results

The measurements used Wasmtime 44 with Cranelift and NaN canonicalization.  Each row gives median microseconds for **two rows of 4,096 complex points**.  O3 uses `fftBatch` or `ifftBatch`.  Scalar and SIMD use the same plan, layout, checks outside the call, and in-place permutation.  Their [scalar](../../tests/TestSupport/FftVector/Scalar.lean) and [vector](../../tests/TestSupport/FftVector/Butterfly.lean) butterflies differ in loads, arithmetic, and stores.  The last column includes packing the two rows and unpacking the result.

| CPU | Direction | O3 | Scalar | SIMD | Scalar / SIMD | SIMD with packing |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Ryzen 3 PRO 7330U | Forward | 1,547.9 | 242.8 | 100.6 | 2.41 | 105.3 |
| Ryzen 3 PRO 7330U | Inverse | 1,582.6 | 270.8 | 127.7 | 2.12 | 132.5 |
| Cortex-X925 | Forward | 1,367.6 | 325.8 | 139.2 | 2.34 | 164.5 |
| Cortex-X925 | Inverse | 1,378.4 | 350.1 | 163.4 | 2.14 | 188.5 |
| Cortex-A725 | Forward | 3,280.0 | 1,037.3 | 460.5 | 2.25 | 502.6 |
| Cortex-A725 | Inverse | 3,270.6 | 1,110.2 | 533.2 | 2.08 | 575.5 |

Across 14 length and direction combinations per CPU, the median scalar-to-SIMD ratios were 2.13, 2.14, and 2.10, respectively.  The larger difference from O3 also includes reusing the plan, operating in place, and moving input checks to the caller.  The O3 call timer excludes argument placement.  The [session measurements](fft-extended.md) include placement and process startup for the array interface.

At 4,096 points the prepared files used 192 KiB of linear memory with no guest allocation during a transform.  A separate O3 call including input placement allocated five blocks and released three.  For the forward direction the median peak process RSS was 14,868 KiB for paired Wasm and 16,906 KiB for O3 on Ryzen, and 11,864 KiB and 16,316 KiB on both Arm cores.  The paired host compiles the module in each process.  The O3 host loads a compiled module.

The paired host took 17.1, 6.6, and 10.9 µs to copy the plan for this forward call.  The [earlier generator](fft-single.md#plan-preparation) took about 123 ms in the Lean interpreter on the Arm machine.  The Ryzen runs used the same input generator's files from Arm.  The `plan_ns` field for Wasm records the generator time on that machine.  Across all 51 cases each prepared file passed 178,917 calls or round trips on each CPU.

## Native comparisons

`make fft-reference-bench FFT_CPU=2` times the paired file beside [FFTW 3.3.11](https://www.fftw.org/download.html) and [RustFFT 6.4.1](https://docs.rs/rustfft/6.4.1/rustfft/).  It requires a C compiler, Cargo, and Rust.  `make fft-references` builds and tests FFTW and builds the two comparison programs.  The FFTW source archive has a pinned SHA-256 and the Rust build uses the [Cargo lock file](../../tests/fft/reference/Cargo.lock).  The downloads, C library, Cargo home, and native programs reside in `build/fft/reference/`.  Both native builds target the CPU of the build machine.  The FFTW rule checks for a [planning timer](https://www.fftw.org/fftw3_doc/Cycle-Counters.html) because FFTW can fall back to an estimated cost even with `FFTW_MEASURE`.  On AArch64 it enables the Arm virtual counter, which the operating system must allow user processes to read.  The JSON report lists the timer and SIMD features of the build.

The [C program](../../tests/fft/reference/fftw.c) uses [an in-place batch of two transforms](https://www.fftw.org/fftw3_doc/Advanced-Complex-DFTs.html) with [measured planning](https://www.fftw.org/fftw3_doc/Planner-Flags.html).  The [Rust program](../../tests/fft/reference/main.rs) uses the [planner](https://docs.rs/rustfft/6.4.1/rustfft/struct.FftPlanner.html) and supplies [a reusable scratch buffer](https://docs.rs/rustfft/6.4.1/rustfft/trait.Fft.html).  Both time one call on two consecutive rows, including division by the row length for the inverse.  The timer excludes planning and reloading the data.  The report separates those costs and gives process peak resident memory.  The external scratch count includes only bytes supplied by the caller.  FFTW manages its own workspace.

[The comparison](../../tests/fft/reference.py) uses all six orders four times each.  Each native program checks that every timed result matches the warm-up bit for bit.  FFTW can choose different plans in different processes.  For each distinct result the driver checks every component against Lean using integer multiples of `2^-1074`.  For a row of length `n = 2^m`, let `A` sum the absolute values of the real and imaginary components of the input.  The difference limit is `36m A / 2^53 + n / 2^1072` forward and `(36m + 3) A / (n × 2^53) + 1 / 2^1071` inverse.  These are test tolerances for the native programs.  The formal error bounds apply to the Wasm file.  `build/fft/reference-CPU.json` records the maximum fraction of the tolerance used in each batch.

The native comparison timed the paired Wasm file again.  The table gives median microseconds per pair of 4,096-point transforms.  The ratios use the three measurements from the same comparison.

| CPU | Direction | Paired Wasm | FFTW | RustFFT | Wasm / FFTW | Wasm / RustFFT |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Ryzen 3 PRO 7330U | Forward | 100.3 | 17.0 | 19.0 | 5.89 | 5.29 |
| Ryzen 3 PRO 7330U | Inverse | 127.5 | 21.4 | 23.1 | 5.96 | 5.52 |
| Cortex-X925 | Forward | 139.1 | 20.9 | 28.1 | 6.65 | 4.96 |
| Cortex-X925 | Inverse | 163.4 | 25.8 | 31.9 | 6.33 | 5.13 |
| Cortex-A725 | Forward | 460.1 | 66.3 | 78.9 | 6.94 | 5.84 |
| Cortex-A725 | Inverse | 533.3 | 72.6 | 86.2 | 7.35 | 6.18 |

For the forward pair, FFTW spent 418, 55, and 130 ms planning on the three CPUs, respectively.  RustFFT spent 143, 52, and 116 µs and used 64 KiB of caller-supplied scratch memory.  Median peak RSS for the FFTW and RustFFT processes was 5,842 and 3,954 KiB on Ryzen and 3,768 and 2,884 KiB on each Arm core.  Every component difference used less than 0.925% of its test tolerance.

[The medians](fft-simd.csv) cover both comparisons at seven lengths.  [The compressed JSON](fft-simd.json.gz) contains the individual observations, test results, build information, and file digests.
