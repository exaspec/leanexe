# Binary64 FFT on CUDA

The [PTX kernel](../../tests/TestSupport/FftDevice/Radix.lean) computes one stage of the [forward radix-two FFT](../../Library/Numerics/Fourier/Fft/README.md#specification-and-algorithm).  Each thread reads two complex samples and one coefficient and writes two complex results.  The host can permute the data before the first launch or pass the original row to a [first stage with indexed reads](../../tests/TestSupport/FftDevice/Gather.lean).  Both paths use one launch per stage and exchange the input and output buffers after each launch.

| Command after a checked `make build` | Result |
| --- | --- |
| `make fft-ptx-files` | Emit `radix.ptx` and `gather.ptx` under `build/fft`, replay their proofs, and audit the axioms, statements, and bytes.  This step runs without CUDA. |
| `make fft-ptx` | Compare both inputs and every stage with Lean for all 21 powers of two through 1,048,576. |
| `make fft-ptx-bench FFT_CPU=19` | Run those tests and measure nine lengths.  The host thread runs on the selected CPU or, by default, the first allowed CPU. |

Execution requires Linux, a little-endian host, a C compiler, an NVIDIA GPU supporting the `sm_80` target, and the CUDA toolkit in `CUDA_HOME` (default `/usr/local/cuda`).  The [test](../../tests/fft/radix.py) runs each file in two forms.  The CUDA driver compiles PTX text on load.  `ptxas -O3 --fmad=false` assembles the same file into a cubin before the test.

## Inputs and launch geometry

For `n = 2^m` complex samples, the proof requires `0 ≤ m ≤ 28`, exactly `2n` binary64 components, and acceptance by the library's `massOk` test.  The [input generator](../../tests/fft/RadixInputs.lean) checks these premises and writes the coefficients, stage parameters, index table, and reference arrays.  Each complex number occupies 16 bytes, real part first.  The four pointer arguments of `main` address disjoint regions without length headers.

| Argument | Contents for `radix.ptx` at stage `j`, starting at zero |
| --- | --- |
| Input | The [bit-reversed copy](../../Library/Numerics/Fourier/Fft/Schedule.lean) of the input at stage zero, then the preceding stage's result |
| Coefficients | The library's `table m`, with `n/2` cosine and sine pairs |
| Parameters | Two unsigned 64-bit words, the mask `2^j − 1` and stride `2^(m−1−j)` |
| Output | Space for `n` complex values, with arbitrary initial contents |

For `n ≥ 2`, each block has `min(256, n/2)` threads and the grid has exactly `n/2` threads.  Thread `g` uses `k = g mod 2^j`, reads and writes the same two indices `2g − k` and `2g − k + 2^j` in separate arrays, and uses coefficient `k × stride`.  At length one the result is the input and there are no launches.

With `gather.ptx` at stage zero, the input stays in its original order and the third argument points to a table of `n/2` words.  The low and high 32 bits of word `g` give the reversals of the low `m` bits of `2g` and `2g + 1`, respectively.  Thread `g` reads these two samples, uses coefficient zero, and writes results at `2g` and `2g + 1`.  Later stages use `radix.ptx`.

The [host](../../tests/fft/radix.c) sets `a[0] = 0` and computes each 32-bit index `a[i] = (a[i/2] >> 1) + (i mod 2) × (n/2)` using integer division.  For any table of length `n` satisfying this recurrence, [the input theorem](../../tests/TestSupport/FftDevice/GatherSequence.lean) bounds each index by `n − 1`.  It identifies the row obtained by copying samples in that order with the input to `radix.ptx`, and the packed pairs with the table for `gather.ptx`.

## Proof

[The arithmetic proof](../../tests/TestSupport/FftDevice/Arithmetic.lean) uses four multiplications and six additions or subtractions, each rounded to nearest with ties to even.  The [binary64 model](../../LeanExe/PTX/Binary64.lean) relates those operations to Lean's floats through Talos.  The [stage bounds](../../tests/TestSupport/FftDevice/Bound.lean) prove that both components of every output are finite.  The store proof uses finiteness to exclude an unspecified NaN payload.

[The launch proof](../../tests/TestSupport/FftDevice/Launch.lean) accounts for all four stores of each thread, proves coverage and disjointness, and applies [a general theorem for multiple stores](../../LeanExe/PTX/Writes.lean).  A consistent execution exists.  In every consistent execution the threads terminate without a data race and the observed words give the specified row.

[The indexed read proof](../../tests/TestSupport/FftDevice/GatherRead.lean) derives the source addresses from the packed indices.  [The first launch](../../tests/TestSupport/FftDevice/GatherLaunch.lean) gives the same output as the ordinary first stage on a permuted row.  The sequence theorems cover both [permuted](../../tests/TestSupport/FftDevice/Sequence.lean) and [original](../../tests/TestSupport/FftDevice/GatherSequence.lean) input.  The final words equal the bits of the library's `fft`.  At each frequency the [error in complex modulus](../../Library/Numerics/Fourier/Fft/Propagation.lean) is at most `36m × 2⁻⁵³ × M + n × 2⁻¹⁰⁷²`, where `M` is the sum of the input complex magnitudes.

[The file theorems](../../tests/fft/RadixFiles.lean) check the UTF-8 bytes and use the parser's round-trip proof to establish these statements for the decoded PTX.  [The audit](../../tests/fft/RadixAudit.lean) compares the embedded bytes with both files and checks that each theorem applies the reviewed proof.  Replacing the first `mul.rn.f64` with `add.rn.f64` in a copy made Lean reject `radix.encoded`.  Changing the shift count from 32 to 31 made Lean reject `gather.encoded`.  [The CUDA assumptions](../trusted-base.md#ptx-ptx-kernels) cover the C host, compiler, driver, and device.

On the GB10 the file proofs for the 3,619-byte general stage and 3,510-byte first stage took 6.38 seconds after building their imports.  Replay took 5.65 seconds, the axiom walk 7.84, and the byte and statement checks 2.71.  The audit reached 101,719 constants from 41,610 project declarations and found only `propext`, `Classical.choice`, and `Quot.sound`.  The test also replayed 29 supporting modules.

## Measurement

The host uses one stream.  It compares the bytes of the computed indices with the Lean table before uploading them.  It compares both paths in both compilation modes with each intermediate Lean array.  After warm-up, 24 rounds balance the positions of 12 measurements.  Each path runs the driver image, the cubin, and a repeat of the same cubin, each with and without host transfers.  Each result comparison runs outside the timed interval.

The full time includes packing the input in page-locked memory, the input transfer, all launches, the output transfer, and synchronization for each transform.  Packing uses either an indexed copy for host bit reversal or a contiguous copy for GPU bit reversal.  The resident time includes a device copy of a saved row in the corresponding order before each transform, all launches, and one synchronization per batch.  The host reads and compares the last result after timing that batch.  CUDA events measure the resident stream interval separately.

The host allocates two device rows, one saved device row, and a plan of `16 × (⌊n/2⌋ + m)` bytes.  Two page-locked host rows take another `32n` bytes.  The index array takes `4n` host bytes.  Indexed reads on the device cost another `4n` device bytes for `n ≥ 2`.  The two paths share the buffers during the test.  The timed loops allocate no buffers.

## GB10 results

At [9b119547b](https://github.com/exaspec/leanexe/tree/9b119547b698bc7b538e7fbcd5b955aa090db6b8), the GB10 matched Lean bit for bit on 21 input lengths and 210 stages for each input order and compilation mode.  The [signals](../../tests/TestSupport/FftSignal.lean) include signed zero, subnormal components, and components of magnitude `10^280`.  The general stage used 28 registers per thread and the indexed first stage used 26.  Both used zero bytes of local memory.

For 1,048,576 points, moving bit reversal to the first GPU stage reduced CPU packing from 4.70 ms to 0.47 ms.  The full call fell from 7.88 ms to 3.78 ms.  The median paired saving was 51.82%, with an interquartile range of 51.60% to 52.42%.  When the row was already on the device in bit-reversed order, the ordinary first stage was faster.  Starting with the original order cost 4.64% more time in the resident test.

The table gives median microseconds per forward transform.  The four CUDA columns use cubins and distinguish where bit reversal occurs.  The resident test with CPU reversal starts with a permuted row on the device.  The last three columns use one Cortex-X925 core on the same machine, including packing and readout for Wasm and reloading for FFTW and RustFFT.  The CPU times come from the [large transform test](fft-single.md#large-forward-transforms) for 65,536 points and above, and the [single transform test](fft-single.md#measurement) for smaller inputs.  Input and expected result hashes matched between host and device tests.

| Points | Full, CPU reversal | Full, GPU reversal | Resident, CPU reversal | Resident, GPU reversal | Wasm SIMD | FFTW | RustFFT |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 16.03 | 16.01 | 14.10 | 14.10 | 0.44 | 0.06 | 0.06 |
| 64 | 22.59 | 22.62 | 20.22 | 20.23 | 1.13 | 0.14 | 0.17 |
| 256 | 29.38 | 28.81 | 30.01 | 30.05 | 4.35 | 0.49 | 0.67 |
| 1,024 | 48.11 | 47.32 | 43.04 | 43.04 | 19.42 | 2.25 | 3.02 |
| 4,096 | 65.77 | 63.45 | 51.29 | 51.29 | 88.89 | 11.01 | 15.28 |
| 16,384 | 89.85 | 75.65 | 59.56 | 59.56 | 408.41 | 57.55 | 69.27 |
| 65,536 | 229.32 | 157.92 | 103.54 | 104.83 | 1,852.42 | 281.64 | 323.57 |
| 262,144 | 1,066.28 | 512.33 | 292.33 | 301.59 | 8,241.00 | 1,415.56 | 1,531.20 |
| 1,048,576 | 7,882.98 | 3,784.70 | 2,733.63 | 2,859.41 | 37,083.19 | 8,025.97 | 7,377.31 |

The first measured length at which the full CUDA call took less time than Wasm SIMD was 4,096.  FFTW and RustFFT were faster through 16,384.  At 65,536 the full call with GPU reversal took 44% less time than FFTW and 51% less than RustFFT.  Across all nine lengths, input orders, and transfer modes, the largest absolute median paired difference was 0.58% between driver and cubin images and 0.63% between two runs of the same cubin.

At the largest length the host requested 56 MiB plus 320 bytes of device storage for the rows and plan, 4 MiB on the device for the optional index table, and 32 MiB of page-locked host memory.  Peak process RSS was 177.7 MiB, including test data.

Setup lies outside the table.  Assembly took 8.38 ms for the general stage and 7.14 ms for the indexed first stage.  Median CUDA initialization took 235 ms.  For the largest length, the Lean interpreter took 3.21 s to generate coefficients and stage parameters and 7.25 s to generate the reference indices.  The C host built its index array in 1.69 ms, allocated buffers and installed the plan in 12.61 ms, and allocated and uploaded the optional index table in 0.28 ms.

[The raw observations](fft-ptx.json.gz) include CUDA events, the order of each round, process times, memory use, file hashes, and all 21 lengths.  [The summary program](../../tests/performance/fft_ptx.py) checks the order balance, recomputes the medians, and matches the signals with the CPU measurements for [short transforms](fft-ptx-cpu.json.gz) and [large transforms](fft-large.json.gz).  The [CSV table](fft-ptx.csv) uses nanoseconds.

```sh
uv run tests/performance/fft_ptx.py docs/performance/fft-ptx.json.gz \
  --single docs/performance/fft-ptx-cpu.json.gz --large docs/performance/fft-large.json.gz \
  --csv build/fft-ptx.csv
```
