# Performance plan

Verification of the emitted artifact takes priority over performance.  Each optimization needs a proof that composes with the source theorem and the proof of the final file.  For Wasm, [the instruction proofs](../LeanExe/Optimization/Advanced.lean) give [module equivalence](../LeanExe/Optimization/Bodies.lean).  The [file theorem](../Verified/Memory/Optimized.lean) proves that the exact bytes decode to that module and carries the source result through decoding with its original premises and postcondition.  The [linear congruential generator](performance/masters.md) illustrates how the decoded file inherits a mathematical specification and heap bound.

The primary performance measure is execution time of the generated program.  Peak live memory, allocation traffic, and other runtime costs come next.  File size is secondary.  Measurements distinguish time spent executing the program from validation, compilation, and proof checking.

The initial baseline is [`mem` at f579502b6](https://github.com/exaspec/leanexe/tree/f579502b66a163002da2bc3bfe64428d2f52a5ea).  The [Wasm corpus](../LeanExe/Optimization/corpus.md) records size, allocations, proof coverage, and test results across 319 modules.  The [execution baseline](performance/baseline.md) compares ten inputs on three CPU types.  [Kernel replay](performance/verification.md) covers every profile and both Wasm encodings.  The [repository check](performance/verification.md#checks-at-9b119547b) records the modules, axiom audits, executable files, and hardware coverage.

[`make translation-file`](performance/translation.md#checking-one-export) checks a proposed change to one export against O3.  [`make translation-chain`](performance/translation.md#checking-an-ordered-list-of-edits) reconstructs intermediate modules and proves an ordered composition against the final file.  The [private optimization VKB guide](performance/optimization-vkb.md) follows one edit from the choice of a rule to execution of the checked file.  `make translation-bench` compares [four files](performance/translation.md#examples) with O3 and runtime, including a second run of O3 to measure variation.  In [two array folds](performance/translation.md#execution-results) the same rule reduced call time on both Ryzen machines.  On the X925 it reduced call time by 34% in one loop and increased it by 35% in the other, relative to runtime.  [`make translation-trials`](performance/trials.md) measures the same arithmetic edit in a signed recurrence, a nested array loop, and the Drone planner.

[`make perf-numerical`](performance/numerical.md) checks two alternative Wasm implementations against the original source functions and heap bounds.  It also proves [interpreter fuel bounds](performance/numerical.md#interpreter-fuel) and checks repeated calls with a reusable output.  `make perf-numerical-bench` compares all three placement modes with C and Rust.

[`make perf-registers`](performance/registers.md) compares two register implementations of a counted affine loop with ordinary AArch64 and x86-64 code generation.  `make perf-registers-bench` times dependent calls against C and Rust.

The [FFT baseline](performance/fft.md) measures forward and inverse transforms at six lengths and reports the private VKB trials.  The [optional FFT modules](performance/fft-extended.md) cover reusable plans, real inputs, matrices, and general lengths.  The [two-row](performance/fft-simd.md) and [single-row](performance/fft-single.md) tests compare scalar and SIMD arithmetic with FFTW and RustFFT.  [Large forward transforms](performance/fft-single.md#large-forward-transforms) use the same signals as the GPU through 1,048,576 points.  [The multicore test](performance/fft-workers.md) partitions batches among independent O3 instances.  The GPU tests cover [rectangular transposes in WGSL and PTX](performance/fft-transpose.md) and [binary64 forward transforms in PTX](performance/fft-ptx.md).

For a [1,048,576-point transform on the GB10](performance/fft-ptx.md#gb10-results), bit reversal in the first GPU stage reduced time with transfers from 7.88 to 3.78 ms.  It used 4 MiB of additional device memory.  With data already on the device, starting from a permuted row took 2.73 ms, compared with 2.86 ms from the original row.  On one Cortex-X925 core, the same input took 37.08 ms in Wasm SIMD, 8.03 ms in FFTW, and 7.38 ms in RustFFT.

## One iteration

1. Before implementation, the experiment fixes the workload, target, unit of work, timing interval, and limits on memory and other resources.  A second set of inputs and programs tests whether the change applies beyond the development cases.
2. Two measurements of the original artifact estimate variation.  Separate diagnostic runs count executions of the suspected operations and distinguish costs in the algorithm, generated code, storage, and host.
3. Each candidate changes one cause and preserves the canonical compiler and O0 output.  Acceptance requires a kernel check and an axiom audit of the theorem for the exact artifact.  Tests cover boundaries, traps, and inputs that must take the original path.
4. Paired runs alternate the order on one core, then repeat on a second machine or core type.  The report includes the raw pairs, median change, spread, largest slowdowns, other resource costs, and results for the held-out programs and applicable corpus.  It names failures and unsupported inputs.
5. A speedup requires a repeatable reduction in execution time beyond the variation measured on identical files.  The report gives any increase in memory use or allocation counts.  A proposal to change a default must also account for proof and maintenance costs.

## Comparisons

| Question | Measurements |
|---|---|
| What does an application pay? | Process start through exit, first result, sustained throughput, and latency per request.  Separate loading, compilation, initialization, argument placement, execution, I/O, and result extraction where the host permits. |
| Where does time go? | Time per call and per unit of work, cycles, instructions, branches, cache misses, and bytes transferred.  Report the counters available on the device and their scope. |
| How much memory is required? | Peak live bytes, total allocated bytes, allocation and free counts, linear memory growth, stack depth and bytes, and host peak resident memory.  Give proved bounds separately from observed maxima. |
| What ships? | Uncompressed and compressed file bytes, loadable sections, code, data, padding, and runtime support.  State the public exports and linked libraries. |
| What does a device require? | Flash and RAM, worst observed service time, proved instruction bounds, and energy per completed operation where a meter is available.  Include transfers and synchronization in device comparisons. |
| What does verification cost? | Build and proof time, peak memory, theorem and axiom coverage, and the changes to shared proofs, generators, and target models. |

The [C and Rust comparisons](performance/references.md) use well-formed inputs, the same algorithms, eight-byte slots, wrapping integer arithmetic, and the same floating-point accumulation order.  The native driver allocates the full output with `calloc` inside the timed interval.  The Wasm sort grows its output in stages.  The measurements include these allocation costs and exclude failure cases.

Further comparisons could use each language’s preferred implementation of the specification, compile the references to Wasm for the same engine, or run LeanExe’s translated C under both CompCert and an optimizing C compiler.  Each comparison needs a statement of its input restrictions, error behavior, and ownership rules.

Each comparison records the revision, binary and input hashes, expected results, tool versions and flags, CPU model and affinity, clock policy, cache policy, warm-up, and sample order.  The [AArch64 measurements](performance/placements.md) compare two verified Clight translations across 16 code addresses.  Reports separate kernel calls from complete applications.  Ratios across workloads need the individual results and explicit weights.

## Wasmtime baseline

The baseline uses a Ryzen 3 PRO 7330U, a Cortex-X925, and a Cortex-A725.  The [report program](../tests/performance/report.py) summarizes a run or a directory of JSON records.  Its `--archive PATH` option saves a compressed copy of all the records.

The `--pool` option computes the quartiles over the original pairs from repeated runs.  It groups records by architecture, logical CPU, optimization level, and variants.  Within each group, it requires distinct start times, a clean tree, and identical recorded environments, inputs, and outputs.  The `start` column lists the contributing runs.  The records omit host names, so pooling assumes one machine per group.

On a checked Linux build, `make perf-inputs OPT=2` writes the canonical and O2 files, checks their file theorems and axioms, and runs the existing O2 cases.  The [benchmark cases](../tests/performance/Cases.lean) evaluate the Lean definitions on the [native benchmark inputs](../tests/native/bench_inputs.py) and shorter prefixes.  Each measurement compares the last result of every batch with Lean, including every bit of each binary32 result.

```sh
make build
make -j2 perf-inputs OPT=0
make perf-wasm OPT=0 BENCH_CORE=2
make -j2 perf-inputs OPT=2
make perf-compare OPT=2 BENCH_CORE=2
```

`perf-wasm` compares the canonical file with the selected level.  At O0 the files are identical.  The optional `perf-compare` adds [C](../tests/performance/reference.c) and [Rust](../tests/performance/reference.rs) functions compiled at level 3 with the same [C timing loop](../tests/performance/driver.c).  The driver checks the references against Lean on the benchmark inputs.  The C and Rust functions have no correctness proof.  The C compiler disables floating-point contraction.  Only the comparisons with Rust require `rustc`.

The [driver](../tests/performance/measure.py) pins each process to `BENCH_CORE` or the first available CPU.  Each of the twelve rounds starts fresh processes.  The programs warm up once, then time a fixed number of calls, including output allocation and excluding input placement and result printing.  The Wasmtime timer includes the C API call.  Both hosts load fresh input arrays before each call and retain all arrays until the batch ends.  The order alternates within each pair.  Every two rounds the two pairs exchange places.  `BENCH_PAIRS` accepts positive multiples of four.

The JSON files in `build/performance/` record the order, hashes, environment, timings, and counts.  `batch_ns` sums the timed intervals.  `process_ns` runs from fork through exit, including loading, warm-up, I/O, and teardown.  `init_ns` times Wasmtime initialization and compilation.  Linux reports [peak resident memory](https://man7.org/linux/man-pages/man2/getrusage.2.html) for the process in KiB.  A separate Wasmtime call counts allocations and frees, including argument placement.  The sample uses the existing OS file cache.

After the same `perf-inputs` run, `make perf-counts OPT=2` checks the [heap growth bounds](../tests/performance/Bounds.lean) and measures [storage and Wasm instructions per call](performance/counts.md).  With `GROUP_LOCALS=1`, both commands include the grouped files.  The [counter program](../tests/performance/counts.mjs) instruments a copy in memory.  Each timing run uses the original files.

## Comparing execution across profiles

After `make opt-check` for each of O0, O1, O2, O3, and Os, `make perf-levels BENCH_CORE=2` times all five on twenty inputs.  `OPT` selects the baseline, O2 by default.  The [additional cases](../tests/performance/Applications.lean) cover two terrains from the [Drone reference corpus](../tests/drone/corpus.txt), two [histogram inputs](../Demos/RandomHistogram/Samples.lean), and [sum, product, and exclusive or](../Library/Numerics/Reductions/Word/Program.lean) on 4,096 and 131,072 words.  Only Drone and Histogram had different files at O2 and O3 in the [original corpus](../LeanExe/Optimization/corpus.md).

Each set of ten rounds puts each profile in each position twice and follows each profile with every other profile twice.  `BENCH_PAIRS` selects a positive multiple of ten for this comparison.  The driver checks the result of each batch against Lean, compares allocation and free counts, and records the order and timings in `build/performance/`.  The separate [counter run](../tests/performance/counts.mjs) writes the operations and heap use for each input to `build/performance/levels.csv`.

After `make opt-check OPT=runtime`, the same comparison with `OPT=runtime` includes the [runtime profile](../LeanExe/Optimization/README.md#runtime-profile).  Six profiles take twelve rounds per set.  The [report](../tests/performance/report.py) accepts `--base O2` or `--base O3` to express each paired difference relative to that baseline.  Positive percentages mean longer execution.

```sh
make runtime-report
make perf-levels OPT=runtime BENCH_CORE=2
make perf-extra BENCH_CORE=2
make perf-compare OPT=runtime BENCH_CORE=2
```

The optional `perf-extra` target compares O2, O3, and runtime after `opt-check` at those profiles.  Of the 23 exports whose bodies changed from O3 to runtime, five appear in `perf-levels`.  The [extra cases](../tests/performance/Extra.lean) exercise the other 18 across 13 modules.  Sixteen use 131,072 words.  Insertion sort uses 4,096 words, and the calculator multiplies a 128-digit integer by −123456789.  Lean computes each expected result, including all three values from `enums.run`.

Each block of six rounds uses all six orders of the three profiles.  `BENCH_PAIRS` defaults to twelve and accepts multiples of six.  The counter run writes `build/performance/extra.csv`.  The timer records a separate JSON file with `extra` in its name.

The [timing results](performance/runtime.md) cover 28 inputs to changed exports and ten to unchanged exports.  Runtime cut execution time on 20 of the 28 inputs and [whole-process time](performance/runtime.md#process-time-and-memory) on 21.  Both comparisons require a change beyond the variation on identical files relative to both O2 and O3 in two trials on each of three CPUs.

[The batch proofs](performance/batches.md) bound the heap pointer and establish the result at each return for all 38 inputs, including warm-up.  [`make perf-session`](performance/reuse.md) compares the time and peak memory of complete Wasmtime processes that load one array per call, per cycle of three calls, or per session.  Lean proves the results and the exact heap pointer for any number of cycles on one array.

## Grouped local declarations

The [grouped writer](../LeanExe/Encoding/README.md#grouped-locals) preserves local indices by grouping only consecutive declarations of the same type.  The [size proof](../LeanExe/Encoding/GroupedSize.lean) compares the writer with every grouping of the same sequence of numeric types, including the standard writer’s groups of one.  At O2, [grouping](performance/grouped.md#execution-and-setup-time) gave a median change in execution time of −0.05% to 0.00% over ten inputs on three CPUs.  The median reduction in validation time was 9.5% to 11.2%.

```sh
make -j2 opt-check OPT=2
make -j2 opt-check OPT=2 GROUP_LOCALS=1
make grouped-report OPT=2
make perf-validate OPT=2 GROUP_LOCALS=1 BENCH_CORE=2
make perf-compile OPT=2 GROUP_LOCALS=1 BENCH_CORE=2
make perf-cases
make perf-wasm OPT=2 GROUP_LOCALS=1 BENCH_CORE=2
```

The [comparison](../tests/verified/optimized_report.py) checks both sets of files against the registry, proof inventories, expected cases, and counter records.  It requires matching recipes, proof names, and results for each pair.  It records the original and grouped lengths, including separate gzip sizes, in `build/grouped/O2/comparison.csv`.  The [body comparison](../tests/verified/OptimizedBodies.lean) replays O2 in memory and checks both encodings against the files.  Its `bodies.csv` separates the allocator from other functions.

The [validation benchmark](../tests/performance/validate.c) maps the file into memory, creates a Wasmtime engine, and validates the module once before timing sixteen calls to `wasmtime_module_validate`.  The summary gives nanoseconds per validation.  The [compilation benchmark](../tests/performance/compile.py) times the process from fork through exit, including loading, compilation, serialization, and writing the image to the file cache.  After timing, `objcopy` extracts the `.text` section for a byte count and SHA-256 digest.  The driver checks the digest and image size on every repetition.

Both benchmarks use fresh processes and alternate the order within each pair, reversing the starting order for each successive module.  They write CSV summaries and compressed JSON records under `build/performance/`.  `uv run tests/performance/report.py --validate build/performance` summarizes validation, `--compile` selects compilation, and omitting both selects execution.  All three forms accept `--archive PATH` to save the raw records and accept a saved archive in place of the directory.

For the ten execution cases alone, `make -j2 perf-inputs OPT=2 GROUP_LOCALS=1` prepares both sets of files.  `perf-wasm` with the same options compares the standard and grouped O2 files.  Without `GROUP_LOCALS=1` all three benchmarks compare the canonical file with the selected profile.

## Adding an optimization

| Change | Proof and integration |
|---|---|
| Instruction sequence or control flow | A [pass](../LeanExe/Optimization/Pass.lean) returns a module and a proof of the chosen relation.  [Function and module equivalence](../LeanExe/Optimization/Bodies.lean) permits reuse of the call theorems.  `Pass.compose` needs a proof combining two relations.  `Pass.followedBy` keeps the intermediate module in the result. |
| Private selection of Wasm rewrites | An [optimization entry](performance/optimization-vkb.md#developing-an-entry) records applicable rules and target measurements.  A new selection can reuse a public proof.  A new kind of edit needs a [public justification](performance/optimization-vkb.md#extending-the-search-or-the-proof) for the changed bytes. |
| A selectable recipe | [`Recipe.output` and `Recipe.correct`](../LeanExe/Optimization/Profile.lean) give the computation and proof.  The [file generator](../Verified/Memory/Optimized.lean) replays that computation on the registered source.  The [driver](../tools/optimized.mjs) checks recipe names, file digests, and proof inventories.  Adding a candidate to size selection changes Os and requires a separate decision. |
| Local declaration encoding | A [`LocalFormat`](../LeanExe/Encoding/Modules.lean) specifies the byte relation and a writer.  A [proof about the parser](../LeanExe/Encoding/DecodeCorrect/Modules.lean) supplies the remaining field of [`OutputFormat`](../LeanExe/Optimization/File.lean).  A local size comparison extends to a module by [`LocalFormat.encode_size`](../LeanExe/Encoding/SizeBound.lean) and to every pass by [`Pass.file_size`](../LeanExe/Optimization/File.lean). |
| Representation, allocation, or native lowering | A change to an observable representation needs an interface theorem that accounts for the caller's assumptions.  Native lowering requires a simulation of target execution and a proof of the exact emitted image. |

Each iteration retains a baseline, a separate way to select the candidate, and an independent check of the files and their source theorems.  The [verification knowledge base](../VKB/README.md) records the reusable proof steps.  The [verification journal](../Verified/Memory/journal.md) records failed attempts and resource costs.

## Experiments

The [baseline](performance/baseline.md) gives execution times for the first comparison.  The [instruction counts](performance/counts.md) identify two sources of repeated work.  At width 768, the original layer normalization executes 1,179,648 iterations for the mean and variance.  The inner loop of the matrix product reads successive weights 6,144 bytes apart.

| Area | First comparison | Evidence needed to proceed |
|---|---|---|
| Execution | Scalar loops, sorting, `linear32`, and `layerNorm32` in Wasmtime and optimized C and Rust.  Reserve the order book, Euler solvers, and learned Poisson solver for application tests. | Matched outputs, repeated measurements across sizes, and a breakdown of host costs. |
| Repeated work | Compute [layer normalization](../Demos/Gpt32/Program.lean) statistics once per row.  Skip masked attention work when the skipped reads are safe. | Preserve the order of each sum and all observable effects.  Check empty and short inputs, overlapping storage, and the complete inference step. |
| Native frames | Compare the [AArch64 generator](../LeanExe/A64/Gen.lean) and [x86-64 frame setup](../x86/DirectX86/Frame.lean) with the used-local analysis in [M7](../LeanExe/M7/Gen.lean) and [RV32](../LeanExe/RV32/Gen.lean).  Reserve spill slots according to the calls. | Count entry stores and executed loads.  Prove stack bounds, overflow behavior, calls, returns, and the new layout.  Measure complete functions and images. |
| Allocation and layout | Generalize [direct output construction](../Verified/Memory/README.md) and buffer reuse.  Compare packed binary32 arrays with the current eight-byte slots. | Prove the ownership, alias, alignment, and memory bounds for the selected interface.  Include conversion and copying costs. |
| Calls and registers | Keep frequently used locals and floating-point values in registers.  Compare small-function inlining and shorter constants with the unchanged generator. | Verify the proposed register assignments, spills, and branch targets.  Check final files and measure placement effects. |
| Parallel arithmetic | Compute adjacent columns of [`linear32`](../Library/Numerics/LinearAlgebra/Binary32/Program.lean) together, then compare SIMD implementations. | Preserve accumulation order per output, including the scalar tail.  Check rounding and special values on each target. |
| Embedded systems | Specialize word operations to 32 bits where ranges permit and retain operands in registers across instructions. | Recompute window bounds and image proofs.  Measure cycles on the board, interrupt or device service margins, flash, and stack. |
| GPU | Keep buffers on the device, reduce launches, and compare tiled kernels with the original WGSL and PTX programs. | Prove index bounds, race freedom, synchronization, and the specified arithmetic.  Measure a complete session and each transfer. |

The [numerical experiment](performance/numerical.md) reduced normalization at width 768 from 2,956,032 to 6,149 binary32 operations.  Its file proofs allow the two implementations to require different interpreter fuel while retaining the original trap and heap specifications.  Reusing a destination eliminated one allocation per further call and cost up to 7.9% more time for the matrix product.

The common path remains verified optimization of a Wasm module in memory or on disk.  [Instruction equivalence](../LeanExe/Optimization/README.md#proof-boundary-and-extension) preserves the whole observable store and fuel behavior.  Changes to allocation or representation require a separate theorem for the exposed interface.  A guard can select the original implementation when a specialization’s premises fail.  Each native back end needs its own simulation and file proofs.  [NoCompiler](nocompiler.md) can check proposed replacements independently.

An additional target such as RV64 would start with a measured application, a reference implementation on the hardware, and a review of instruction semantics, calling convention, and image proofs.  Shared analyses can justify which values are live and which arrays are disjoint.  The target determines the cost of each legal choice.
