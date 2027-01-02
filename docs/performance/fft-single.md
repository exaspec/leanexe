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
| End of swaps and first final-stage twiddle | First swap plus `8 × pairs` |

The [swap count](fft-simd.md#calling-the-files) for each half-length row is `pairs = (n/2 − 2^ceil(m/2)) / 2`.  Both lanes use the same address pairs.  At 1,048,576 points the plan contains 261,632 pairs and the two coefficient tables.  The plan occupies 14,675,968 bytes.  The 64-byte prefix, data, and plan fit in 480 Wasm pages of 65,536 bytes.

The [Lean inputs](../../tests/fft/SimdInputs.lean) include the complete plan for each test.  At the second argument, the plan starts with the half-size coefficients and swap addresses from `FftVector.Plan.payload`.  At the fifth argument, `FftVector.Single.payload` adds `n/2` pairs of little-endian binary64 words for the real and sine components of the full table.  The [generator](../../tests/TestSupport/FftVector/Prepare.lean) uses the paired lookup tables for the permutation.  `FftVector.Prepare.payload_eq` and `FftVector.Prepare.finalTable_eq` prove byte equality for the two parts.  The total, including the first 64 bytes, fits in `64 + 30n` bytes.  The host grows memory before installing the plan.  Calls preserve the plan and the page count.

At byte `base + 32i`, with `0 ≤ i < n/2`, the input words are `Re x[2i], Re x[2i+1], Im x[2i], Im x[2i+1]`.  The output words are `Re y[i], Re y[i+n/2], Im y[i], Im y[i+n/2]`.  A round trip restores the contiguous complex array and packs that array in even and odd order before the inverse.  The [C test](../../tests/fft/simd.c) compares both packed inputs with Lean.

## Proofs

[The split proof](../../tests/TestSupport/FftVector/Decimation.lean) follows the high bit of a bit-reversed address to the low bit of the input index.  Before the last stage, the coefficient at index `2k` of the full table equals the coefficient at `k` of the half-size table.  Equality of the rounded quotients follows from exact conversion of the unsigned integers and congruence of rational rounding.  The proof then uses the same trigonometric functions on identical arguments.  Induction on the stage number identifies each stored sample with its counterpart in the full transform.

[The last loop](../../tests/TestSupport/FftVector/Last.lean) reads one row and its twiddle before replacing the row.  The inverse conjugates the input first, then conjugates the final butterfly results and divides by the full length during the stores.  [The execution theorem](../../tests/TestSupport/FftVector/SingleRun.lean) composes the permutation, paired stages, and last loop.  It requires the library's size and mass checks and a loaded plan and input.  It gives the same results and error radii as `fft` and `ifft`.

[The file proofs](../../tests/fft/SingleFiles.lean) establish Wasm validity, decoding, and [execution, readout, and repeated calls](../../tests/TestSupport/FftVector/Single.lean) for the exact bytes.  The round-trip theorem applies when the input and forward result pass the checks.  A separate sufficient condition requires finite input components and a sum of complex norms at most `2^970`.  The target replays the proofs, audits their axioms, and checks the statements and file bytes.  The Wasmtime engine, host copies, timers, and native reference programs remain outside the Lean proofs.

## Measurement

The [driver](../../tests/fft/single.py) checks every power of two from 2 through 65,536 in both directions and in round trips.  Timings cover seven lengths from 16 through 65,536.  Each batch starts with an untimed call.  Each of 24 rounds measures both prepared files, a second run of the scalar file, O3, FFTW, and RustFFT.  Each path occupies each position equally often.  Results in `build/fft/single-CPU.json` include input hashes, file hashes, plan and setup times, the timed batches, and peak process memory.

The prepared Wasm time includes packing, the export call, and readout.  The native time includes copying the input into the contiguous result buffer, execution, and inverse normalization.  O3's call time includes work inside the module, including plan construction and allocation.  Its host places the input before starting the timer and reads the result afterwards.  Each result comparison runs outside the timed interval.  The native comparisons use the [component tolerance](fft-simd.md#native-comparisons) from the two-row test.

## Measurements on three CPUs

The table gives median microseconds for one 4,096-point transform with [the measured revision](https://github.com/exaspec/leanexe/tree/6eb653a189f5de9964bc6beda426765bbcfd86c5).  The Wasm runs used Wasmtime 44 with Cranelift and NaN canonicalization.  The two Arm cores share an NVIDIA GB10.  The Ryzen is a 3 PRO 7330U.

| CPU | Direction | O3 | Prepared scalar | Prepared SIMD | FFTW | RustFFT |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Ryzen | Forward | 824.03 | 121.15 | 55.70 | 9.35 | 10.44 |
| Ryzen | Inverse | 860.78 | 131.85 | 66.30 | 11.53 | 12.26 |
| A725 | Forward | 1,787.19 | 545.50 | 280.45 | 35.31 | 41.73 |
| A725 | Inverse | 1,837.68 | 598.26 | 333.49 | 38.40 | 45.54 |
| X925 | Forward | 750.25 | 174.25 | 89.01 | 11.02 | 15.42 |
| X925 | Inverse | 787.98 | 189.19 | 103.80 | 13.45 | 18.00 |

Across the 14 combinations of length and direction, the median scalar-to-SIMD time ratio was 1.98 on Ryzen and 1.80 on each Arm core.  In each half of the run, every median paired reduction exceeded 14%.  The largest absolute median difference between two runs of the scalar file was 0.49%.  O3 also differs in plan construction, input checks, and allocation.  At 4,096 points the SIMD time including copies was 5.7 to 8.7 times the FFTW time.

At this length, both prepared files used 128 KiB of linear memory and allocated nothing during the call.  A separate O3 call including placement allocated four blocks and released two going forward, and allocated five and released three going back.  On Ryzen, peak process memory for the forward batch rose from 12,554 KiB with O3 to 14,718 KiB with SIMD.  On the A725 and X925 it fell from 11,996 KiB to 11,730 and 11,732 KiB.  The O3 host loads a compiled module.  The SIMD host compiles the module in each process.

For the forward test, median SIMD compilation took 2.39 ms on Ryzen and 11.6 to 11.7 ms on Arm.  Installing the prepared table took 19.7, 13.1, and 7.6 µs on Ryzen, the A725, and the X925.  The [earlier plan generator](#plan-preparation) spent 87.5 ms creating the shared 4,096-point plan on the build machine.  Checking the two file proofs there took 3.43 s after building their imports.  Replay took 2.42 s, the axiom walk 7.73 s, and statement checks 2.58 s.

The [measurements](fft-single.json.gz) include all 48 test cases and the order of every timed round.  The [summary program](../../tests/performance/paired.py) computes the [medians and paired changes](fft-single.csv) from those records.

```sh
uv run tests/performance/paired.py docs/performance/fft-single.json.gz --csv build/fft-single.csv
```

## One row or two

The [paired file](fft-simd.md#wasmtime-results) processes two equal-length rows per call with one plan.  At 4,096 points, its median time per forward transform including packing and readout was 52.65 µs on Ryzen, 251.30 µs on the A725, and 82.26 µs on the X925.  These times were 5.5%, 10.4%, and 7.6% below the single-row times.  At 65,536 points the paired file took 9.9% more time per row on Ryzen and 7.9% and 7.4% less on the Arm cores.

The comparison divides the [time for a pair](fft-simd.csv) by two.  Each single-row input and expected result matched the first row of the corresponding pair in all 42 timed cases.  Both tests used the same Wasmtime library on each CPU and ran in separate sessions.

## Plan preparation

The [input program](../../tests/fft/SimdInputs.lean) runs in the Lean interpreter.  For 1,048,576 points on a Ryzen 3 PRO 7330U, building the plan took 31.17 s with the specification and 16.92 s with the lookup tables and preallocated arrays.  Each figure comes from one run.  A compiled Lean caller can use the same definitions.

| Points | Compiled specification (ms) | Compiled generator (ms) |
|---:|---:|---:|
| 65,536 | 170.07 | 23.41 |
| 262,144 | 755.33 | 95.23 |
| 1,048,576 | 3,299.03 | 389.78 |

The table gives medians of six pairs on CPU 6, alternating which version ran first.  The timer covers `Plan.contiguous` and the two payloads.  Concatenation, file I/O, comparison with the expected bytes, and transform execution fall outside it.  In six fresh processes per version, each building all three plans, median peak RSS fell from 210.5 to 163.2 MiB.

The [source and measurements](fft-plan.tar.gz) include the plan hashes and a Lake target for the test executable.  After a checked build, the following commands reproduce the compiled comparison.  The program prints the point count, plan bytes, nanoseconds, and a flag that is true for the generator.  Arguments `old` and `new` select one version for a single run.

```sh
make fft-large-inputs
tar --keep-old-files -xzf docs/performance/fft-plan.tar.gz
sha256sum --check --strict build/perf2/plan/inputs.sha256
cat lakefile.lean build/perf2/plan/target.txt >build/perf2/PublicLake.lean
lake -R -f build/perf2/PublicLake.lean -K leanThreads=1 build public-plan
taskset -c 6 .lake/build/bin/public-plan paired
```

## Large forward transforms

`make fft-large-bench FFT_CPU=19` uses batches of 16, 8, and 4 calls at 65,536, 262,144, and 1,048,576 points.  It builds the same isolated libraries and writes `build/fft/large-19.json`.  The [GPU comparison](fft-ptx.md#gb10-results) uses the same inputs and expected results.  All three CPU runs at [9b119547b](https://github.com/exaspec/leanexe/tree/9b119547b698bc7b538e7fbcd5b955aa090db6b8) used identical Wasm files and plans.  O3 and the runtime profile produced identical bytes for this module.

Median milliseconds per transform include packing and readout for both prepared files and input copying for FFTW and RustFFT.  The O3 timer covers the call, including plan construction.  The [measurement procedure](#measurement) separates setup and execution.

| CPU | Points | O3 | Prepared scalar | Prepared SIMD | FFTW | RustFFT |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ryzen | 65,536 | 17.153 | 2.693 | 1.263 | 0.284 | 0.269 |
| Ryzen | 262,144 | 79.739 | 14.413 | 8.337 | 1.449 | 1.738 |
| Ryzen | 1,048,576 | 427.791 | 66.827 | 44.555 | 11.491 | 11.086 |
| A725 | 65,536 | 35.938 | 11.513 | 5.741 | 0.889 | 0.919 |
| A725 | 262,144 | 159.695 | 51.906 | 25.751 | 4.262 | 4.233 |
| A725 | 1,048,576 | 704.082 | 231.437 | 114.919 | 21.994 | 19.878 |
| X925 | 65,536 | 15.250 | 3.714 | 1.852 | 0.282 | 0.324 |
| X925 | 262,144 | 67.297 | 16.601 | 8.241 | 1.416 | 1.531 |
| X925 | 1,048,576 | 302.324 | 74.372 | 37.083 | 8.026 | 7.377 |

The median paired saving from SIMD relative to prepared scalar arithmetic ranged from 33% to 53% across the two halves of the 24 rounds.  The largest absolute median paired difference between the two scalar runs was 0.103%.  Across the nine comparisons, the SIMD file took 3.88 to 6.58 times as long as FFTW and 4.02 to 6.25 times as long as RustFFT.  FFTW produced up to 13 distinct results for one input across processes.  Every component from both libraries differed from Lean by less than 0.56% of the [comparison tolerance](fft-simd.md#native-comparisons).

At 1,048,576 points the median time spent packing and reading the SIMD data was 3.18 ms on Ryzen, 5.56 ms on the A725, and 3.62 ms on the X925.  With the plan installed, the prepared files used 30 MiB of linear memory and made no guest allocations.  A separate O3 call including input placement allocated four blocks and released two.  Median peak process RSS was 119 to 122 MiB for SIMD, 207 to 208 MiB for O3, 52 to 54 MiB for FFTW, and 114 to 115 MiB for RustFFT.  The RustFFT caller supplied 16 MiB of scratch storage.

For this length the [interpreter](#plan-preparation) took 15.8 to 17.0 s to generate the plan.  Installing it took 3.48 to 4.77 ms.  Median planning time ranged from 375 to 1,041 ms for FFTW and 14 to 26 ms for RustFFT, including the RustFFT scratch allocation.  The [measurements](fft-large.json.gz) and [summary](fft-large.csv) give the per-CPU times.

```sh
uv run tests/performance/paired.py docs/performance/fft-large.json.gz --csv build/fft-large.csv
```
