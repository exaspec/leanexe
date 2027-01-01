# FFT performance

`make fft-bench FFT_CPU=2` on a checked Linux build compares the [binary64 forward and inverse transforms](../../Library/Numerics/Fourier/Fft/README.md) in Wasmtime.  Omitting `FFT_CPU` selects the first available CPU.  The test runs on one logical CPU and needs that CPU and its sibling idle.  `make fft-files` runs the proof and input steps alone.

The [optional O3 modules](fft-extended.md) add grouped stages, reusable plans, and real, rectangular, and general-length transforms.  [One transform in two lanes](fft-single.md) splits the even and odd samples.  The [large-input test](fft-single.md#large-forward-transforms) compares one forward transform with O3, FFTW, and RustFFT through 1,048,576 points.  The [paired FFT test](fft-simd.md) compares the standard O3 batch export with scalar and SIMD butterflies on two rows sharing a plan.  [Independent instances](fft-workers.md) split batches across CPU cores.  The GPU tests measure [one rectangular transpose](fft-transpose.md) on WebGPU and CUDA and a [complete forward transform](fft-ptx.md) on CUDA.

## Baseline

At [7cda36f38](https://github.com/exaspec/leanexe/tree/7cda36f389a8c255f214bc1adcdcaf3fb4ab068b), O3 reduced median paired call time by 11.6% to 14.0% on the Ryzen 3 PRO 7330U, 1.5% to 2.2% on the Cortex-X925, and 6.6% to 10.2% on the Cortex-A725.  O3 and the runtime profile produced identical Wasm.  The largest absolute difference in median paired times between these two runs of the same file was 0.351%.

The table gives microseconds per call at 4,096 complex values.  Each change is the median of the twelve percentage changes relative to canonical, computed within each round.  The peak RSS column gives the median process peak for the O3 batches of 32 calls plus warm-up.

| CPU | Export | Canonical | O3 | Runtime | O3 change | O3 peak RSS (KiB) |
|---|---|---:|---:|---:|---:|---:|
| Ryzen | `fft` | 954.90 | 821.20 | 821.46 | -14.02% | 12,548 |
| Ryzen | `ifft` | 991.92 | 858.43 | 857.24 | -13.46% | 12,682 |
| X925 | `fft` | 761.76 | 745.82 | 745.95 | -2.15% | 14,098 |
| X925 | `ifft` | 798.51 | 783.54 | 783.28 | -1.86% | 13,978 |
| A725 | `fft` | 1981.98 | 1781.86 | 1781.96 | -10.09% | 13,948 |
| A725 | `ifft` | 2037.50 | 1833.77 | 1833.30 | -9.96% | 14,108 |

The [full table](fft.csv) includes all 36 cases, the minimum and maximum paired changes, and resident memory for all three files.  One 64-point canonical forward batch on Ryzen took 14.52 ms, compared with its median of 9.75 ms.  The range includes that round.  The [raw measurements](fft.json.gz) include every batch and the checksums of the inputs and results.  A separate call with input placement recorded four allocations and two releases forward and five allocations and three releases inverse, for all sizes and files.

The baseline files came from the same run on Arm.  The three file proofs took 312 s together, replay took 279 s, and the axiom walk took 8 s.  Both hosts used Wasmtime 44.0.0.  The Arm measurements used CPUs 19 and 0 on one machine with the performance governor.  The Ryzen measurements used CPU 2 on another machine with the powersave governor.

## Workload

[The generator](../../tests/fft/Inputs.lean) writes the interleaved binary64 words of one complex signal per length, with seed 945076.  Both directions read the same signal.  The forward transform uses a negative exponent.  The inverse uses a positive exponent and divides by the length.

| Complex values | Timed calls per batch | Maximum heap top in bytes, including warm-up |
|---:|---:|---:|
| 64 | 1,024 | 5,014,488 |
| 256 | 256 | 4,813,272 |
| 1,024 | 128 | 9,551,320 |
| 4,096 | 32 | 9,745,624 |
| 16,384 | 8 | 10,623,640 |
| 65,536 | 4 | 23,598,648 |

[The driver](../../tests/fft/time_fft.py) precompiles the canonical, O3, and runtime files.  It runs each ordering of the three files, then repeats the six orderings in reverse.  Each batch runs in a fresh process.  The host places the input before each call and times the call alone.  The interval includes the magnitude test, the phase table, bit reversal, all butterfly stages, and result allocation.  An inverse call also conjugates the input, conjugates the result, and scales it.  The driver compares the final result of every batch with Lean word for word.  A separate single-call test compares the results and the allocator counters of all three files.

`build/fft/times-CPU.json` records file and input digests, the proof times, the host and CPU, initialization time, the sum of the call times per batch, whole-process time, peak resident memory, minor faults, and involuntary context switches.  The reported call time is the median batch total divided by the timed call count.  Process memory includes Wasmtime.  The heap bound concerns the Wasm allocator.

## Proof

[The file proofs](../../tests/fft/Files.lean) check decoding, the selected optimization recipe, validity, and the results of all calls on each file.  [The checker](../../tests/fft/files.py) replays the declarations with Lean's kernel and audits their axioms and those of their imports.  [The statement check](../../tests/fft/Audit.lean) compares the byte constants with the files, identifies the source module and recipe, and checks each theorem against its specification.  The driver checks the digests before and after measurement.

[The batch proof](../../tests/TestSupport/FftTiming.lean) composes the file theorem with the allocation and call proofs.  It preserves the trigonometric tables across calls.  For any input of `2 n` floats, `n = 2^m`, `m ≤ 28`, the heap starts at 4,288 bytes and grows by at most `72 n + 280` bytes per call including input placement.  The proof requires the sum to fit within 65,535 Wasm pages.  Each call returns the specified Lean result, including rejection.  The proof covers the warm-up and every timed call.  The host, timer, and Wasmtime execution engine remain outside the theorem.

[The precision proof](../../tests/TestSupport/FftPrecision.lean) gives a `Verified.Master` statement for each of the four exports of every decoded module.  It identifies the result for every input and bounds the complex error relative to the mathematical DFT or inverse DFT for each nonempty result.  For a batch the bound uses each signal's own magnitude.

[The round-trip proof](../../tests/TestSupport/FftRoundtrip.lean) passes the result pointer from `fft` to `ifft`, or from `fftBatch` to `ifftBatch`, in one instance.  For each finite signal of length `n = 2^m`, `m ≤ 28`, with `S = Σ ‖xⱼ‖ ≤ 2^970`, both calls succeed given room for their allocations.  Each complex output differs from its input by at most `(72 m + 4) 2⁻⁵³ S + n / 2^1070`.  The proof covers a borrowed input in any ready instance and a fresh instance starting with the trigonometric tables.  The byte bounds include array headers.

| Calls | Additional heap with input in memory | Total from a fresh instance |
|---|---:|---:|
| Single signal | `96 n + 392` | `112 n + 4,736` |
| Batch of `b > 0` signals | `32 n b + 80 n + 448` | `48 n b + 80 n + 4,792` |

The fresh-instance total must fit within 65,535 pages.  The bounds concern the Wasm heap.  They exclude host memory and round up the table size at `n = 1`.

## File checking time

The [repository check](verification.md#fft-and-simd-checks) covers the shared compiler and library proofs.  The checked builds at [6b7ef3653](https://github.com/exaspec/leanexe/tree/6b7ef365379dedcbd0f3bf2628ded5b41ae4bd67) produced the same nine Wasm files and two GPU source files on Arm and x86-64.  The file digests also match those in the timing records.  On each host, Lean checked 295 named transfers and 21 additional statements for the four optional O3 modules.  These modules passed 2,107 direct round trips and 311,469 numerical comparisons per host.  The reported maximum error-to-bound ratios agreed for every transform.

The table gives elapsed seconds on a GB10 and a Ryzen 3 PRO 7330U.  Proof time includes elaboration and kernel checking of the file theorems.  Replay checks those declarations in a fresh process using the same kernel.  Several Arm checks ran concurrently.  The Ryzen checks ran in sequence.  The [verification record](fft-proofs.json) gives the proof source and output digests and separate times for the transitive axiom walk and statement checks.  For each group, both hosts audited the same number of declarations and dependencies.

| Files | Arm proof | Arm replay | x86-64 proof | x86-64 replay |
| --- | ---: | ---: | ---: | ---: |
| Canonical, O3, and runtime | 343.3 | 294.5 | 420.8 | 403.6 |
| Plans | 129.8 | 112.3 | 156.5 | 147.5 |
| Real | 125.1 | 106.2 | 142.5 | 137.5 |
| Rectangle | 149.8 | 131.8 | 181.0 | 174.8 |
| General | 210.4 | 172.5 | 241.6 | 233.4 |
| SIMD, scalar, and O3 batch | 142.1 | 123.2 | 168.5 | 160.5 |
| WGSL and PTX transpose | 10.0 | 8.7 | 13.6 | 11.7 |

## Private optimization trials

### Standard module

Across 319 O3 modules, three FFT rules in the [private optimization VKB](optimization-vkb.md) matched nine times in three functions of one module.  The search produced 15 variants of the FFT file.  Each passed kernel replay, the axiom audit, the four export specifications, 64 proof transfers, and a repeated-call proof.  All 2,970 Wasmtime cases and 2,970 allocation checks matched O3.  After the SIMD extension, the same checks reproduced the file digests and execution records.  The search code, proposed files, and individual records stay in the private repository.

The timing experiment used five variants of the original FFT file for single transforms.  Each of two comparisons included O3 and three variants, with one variant in both comparisons.  Each comparison ran all 24 orders at six lengths from 64 to 65,536, in both directions.  Each row summarizes 72 comparisons of median call times, including the repeated variant.  Positive percentages mean less time than O3.  The median change in peak process resident memory was zero on every CPU.

| CPU | Faster than O3 | Median time saved | Range of time saved |
| --- | ---: | ---: | ---: |
| Ryzen | 72/72 | 6.10% | 3.46% to 7.82% |
| Cortex-X925 | 72/72 | 5.48% | 1.25% to 9.98% |
| Cortex-A725 | 56/72 | 1.88% | −0.53% to 3.79% |

These trials used the library interface.  The [paired measurements](fft-simd.md) use a different layout, two rows per call, and a resident plan.  The two experiments measure separate changes relative to O3.

### Optional modules

A separate search of the six optional files found ten matches in eight functions across the four [extended modules](fft-extended.md).  Of the five distinct body encodings, one also occurred among the original FFT matches.  The static call graph connects each of the thirteen transform entry points to a matching function.  The [paired scalar and SIMD modules](fft-simd.md) had no matches.

The optimizer applied all matching edits to one candidate per file.  Lean checked each replacement against the preceding module, composed the proofs, and checked the final bytes.  The statement audits covered 295 named transfers and 21 additional theorems, including the heap bounds and [direct round trips](fft-extended.md#file-proofs).  The verifier rejected a repeated intermediate step and an unchanged candidate.

On each architecture, the kernel replayed 36 modules and the audits matched 733 axiom reports.  Checking one file, including replay and both statement audits, took 319 to 528 seconds on the GB10 with the four checks running concurrently and 379 to 637 seconds on the Ryzen with the checks running in sequence.  The file digests and audit counts agreed across architectures.  On each host the candidates agreed bit for bit with O3 on 5,676 calls, including rejected inputs, and passed 2,107 direct round trips and 311,469 numerical comparisons.

Each [transform workload](fft-extended.md#execution-time-and-memory) ran in 24 pairs of batches per comparison, alternating which file ran first.  The timer covered the calls after warm-up, excluding input placement.  Three comparisons paired the candidate with O3.  Three controls paired independent compilations of O3.  A gap of 8.96% in the first Ryzen control prompted the two additional controls.  The slower copy incurred an extra involuntary context switch in all twelve batches in which it ran second.

Time saved is 100 times one minus the ratio of the candidate median to the O3 median.  Each input contributes the median of its three savings.  An input counts as faster or slower when all three changes have the same sign and each absolute change exceeds the largest absolute control difference for that input.  The remaining comparisons are inconclusive.

| CPU | Faster | Slower | Inconclusive | Median time saved | Range |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ryzen 3 PRO 7330U | 37 | 21 | 84 | 0.073% | −1.68% to 8.53% |
| Cortex-X925 | 13 | 1 | 128 | 0.005% | −0.74% to 7.70% |
| Cortex-A725 | 15 | 1 | 126 | 0.007% | −0.92% to 6.67% |

Twelve of the 142 transforms were faster on all three CPUs.  Ten saved at least 5% on each.  For all twelve, an existing O3 export with a proof of the same result took less time than the candidate in every run.  The comparisons between exports used separate batches.  On Ryzen, all six plan construction workloads ran faster, with a median saving of 1.22%.  The plan builder calls none of the changed functions.  The measurements compare whole files and cannot isolate the cost of the edited instructions.

A separate test timed seven forward and inverse pairs in fresh instances.  The inverse read the forward result by address.  The timer included communication with the host over pipes and excluded plan preparation, input placement, and readback.  All 6,048 sessions, including controls, reproduced both Lean arrays bit for bit and preserved any retained plan.  Median time saved across the seven paths was 0.12% on Ryzen, −0.10% on the X925, and 0.001% on the A725.  One path was faster on all three CPUs.  An equivalent O3 path again took less time.

Eight further workloads retained a plan across calls.  Median savings in whole-process time were 0.81% on Ryzen, −0.02% on the X925, and 0.04% on the A725.  Final linear memory sizes matched O3 in these sessions and the direct tests.  Allocation and release counts matched O3 throughout.  The median change in peak resident memory across the 142 transforms was zero KiB on each CPU.  The standard optimization profiles remain unchanged.
