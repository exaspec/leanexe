# Performance plan

Each experiment compares the time and resources a program needs for a given result on a particular target.  The initial baseline is [`mem` at f579502b6](https://github.com/exaspec/leanexe/tree/f579502b66a163002da2bc3bfe64428d2f52a5ea).  The [Wasm corpus](../LeanExe/Optimization/corpus.md) records size, allocations, proof coverage, and test results across 319 modules.  Execution times need a separate experiment.

## One iteration

1. Before implementation, the experiment fixes the workload, target, primary measurement, and limits on other resources.  A second set of inputs and programs tests whether the change applies beyond the development cases.
2. Two measurements of the original artifact estimate variation.  Separate diagnostic runs count executions of the suspected operations and distinguish costs in the algorithm, generated code, storage, and host.
3. Each candidate changes one cause and preserves the canonical compiler and O0 output.  Acceptance requires a kernel check and an axiom audit of the theorem for the exact artifact.  Tests cover boundaries, traps, and inputs that must take the original path.
4. Paired runs alternate the order on one core, then repeat on a second machine or core type.  The report includes the raw pairs, median change, spread, largest slowdowns, other resource costs, and results for the held-out programs and applicable corpus.  It names failures and unsupported inputs.
5. A change qualifies for a target when its benefit repeats beyond measurement variation and meets the chosen limits.  A smaller file may justify a size option even when execution time stays flat.  A proposal to change a default must also account for proof and maintenance costs.

## Comparisons

| Question | Measurements |
|---|---|
| What does an application pay? | Process start through exit, first result, sustained throughput, and latency per request.  Separate loading, compilation, initialization, argument placement, execution, I/O, and result extraction where the host permits. |
| Where does time go? | Time per call and per unit of work, cycles, instructions, branches, cache misses, and bytes transferred.  Report the counters available on the device and their scope. |
| How much memory is required? | Peak live bytes, total allocated bytes, allocation and free counts, linear memory growth, stack depth and bytes, and host peak resident memory.  Give proved bounds separately from observed maxima. |
| What ships? | Uncompressed and compressed file bytes, loadable sections, code, data, padding, and runtime support.  State the public exports and linked libraries. |
| What does a device require? | Flash and RAM, worst observed service time, proved instruction bounds, and energy per completed operation where a meter is available.  Include transfers and synchronization in device comparisons. |
| What does verification cost? | Build and proof time, peak memory, theorem and axiom coverage, and the changes to shared proofs, generators, and target models. |

The first C and Rust comparisons match the algorithm, layout, integer overflow rules, floating-point order, error behavior, and ownership of inputs and outputs.  A separate comparison uses each language’s preferred implementation of the same specification.  Running the C and Rust references as Wasm in the same engine helps isolate the cost of the translation.  Comparing the same translated C under CompCert and an optimizing C compiler helps isolate the cost of code generation.

Each run records the revision, binary and input hashes, expected results, tool versions and flags, CPU model and affinity, clock policy, cache state, warm-up, and sample order.  The [placement experiment](native-translator.md#benchmark-method) tests sensitivity to native code addresses.  Reports separate kernel calls from complete applications.  Ratios across workloads need the individual results and explicit weights.

## Wasmtime baseline

The [first measurements](performance/baseline.md) compare the same ten cases on a Ryzen 3 PRO 7330U, a Cortex-X925, and a Cortex-A725.  The [report program](../tests/performance/report.py) summarizes a run or a directory of JSON records.  Its `--archive PATH` option saves a compressed copy of all the records.

On a checked Linux build, `make perf-inputs OPT=2` writes the canonical and O2 files, checks their file theorems and axioms, and runs the existing O2 cases.  The [benchmark cases](../tests/performance/Cases.lean) evaluate the Lean definitions on the [native benchmark inputs](../tests/native/bench_inputs.py) and shorter prefixes.  Each measurement compares the last result of every batch with Lean, including every bit of each binary32 result.

```sh
make build
make -j2 perf-inputs OPT=0
make perf-wasm OPT=0 BENCH_CORE=2
make -j2 perf-inputs OPT=2
make perf-compare OPT=2 BENCH_CORE=2
```

`perf-wasm` compares the canonical file with the selected level.  At O0 the files are identical.  The optional `perf-compare` adds [C](../tests/performance/reference.c) and [Rust](../tests/performance/reference.rs) functions compiled at level 3 with the same [C timing loop](../tests/performance/driver.c).  The references implement the specified input sizes and share LeanExe’s arithmetic order and eight-byte array slots.  Their role is empirical comparison.  The C compiler disables floating-point contraction.  Only the comparisons with Rust require `rustc`.

The [driver](../tests/performance/measure.py) pins each process to `BENCH_CORE` or the first available CPU.  Each of the twelve rounds starts fresh processes.  The programs warm up once, then time a fixed number of calls, including output allocation and excluding input placement and result printing.  The Wasmtime timer includes the C API call.  Both hosts read a fresh copy of each input before each call and retain inputs and results for the batch.  The order alternates within each pair.  Every two rounds the two pairs exchange places.  `BENCH_PAIRS` accepts positive multiples of four.

The JSON files in `build/performance/` record the order, hashes, environment, timings, and counts.  `batch_ns` sums the timed intervals.  `process_ns` runs from fork through exit, including loading, warm-up, I/O, and teardown.  `init_ns` times Wasmtime initialization and compilation.  Linux reports [peak resident memory](https://man7.org/linux/man-pages/man2/getrusage.2.html) for the process in KiB.  A separate Wasmtime call counts allocations and frees, including argument placement.  The sample uses the existing OS file cache.

## Experiments

The order below is provisional.  The first two experiments establish measurements and test a change to the file representation.  The next runtime experiments target specific costs already visible in generated code.

| Area | First comparison | Evidence needed to proceed |
|---|---|---|
| Execution | Scalar loops, sorting, `linear32`, and `layerNorm32` in Wasmtime and optimized C and Rust.  Reserve the order book, Euler solvers, and learned Poisson solver for application tests. | Matched outputs, repeated measurements across sizes, and a breakdown of host costs. |
| Wasm size | Group adjacent locals of the same type in the [Wasm code section](https://webassembly.github.io/spec/core/binary/modules.html#binary-codesec).  The [encoder](../LeanExe/Encoding/Modules.lean) emits one group per local.  The [decoder](../LeanExe/Encoding/Decode.lean) accepts counts. | Prove equality of decoded modules and check the exact files.  Compare every registered module, including section lengths, validation, load time, and execution. |
| Repeated work | Compute [layer normalization](../Demos/Gpt32/Program.lean) statistics once per row.  Skip masked attention work when the skipped reads are safe. | Preserve the order of each sum and all observable effects.  Check empty and short inputs, overlapping storage, and the complete inference step. |
| Native frames | Compare the [AArch64 generator](../LeanExe/A64/Gen.lean) and [x86-64 frame setup](../x86/DirectX86/Frame.lean) with the used-local analysis in [M7](../LeanExe/M7/Gen.lean) and [RV32](../LeanExe/RV32/Gen.lean).  Reserve spill slots according to the calls. | Count entry stores and executed loads.  Prove stack bounds, overflow behavior, calls, returns, and the new layout.  Measure complete functions and images. |
| Allocation and layout | Generalize [direct output construction](../Verified/Memory/README.md) and buffer reuse.  Compare packed binary32 arrays with the current eight-byte slots. | Prove the ownership, alias, alignment, and memory bounds for the selected interface.  Include conversion and copying costs. |
| Calls and registers | Keep frequently used locals and floating-point values in registers.  Compare small-function inlining and shorter constants with the unchanged generator. | Verify the proposed register assignments, spills, and branch targets.  Check final files and measure placement effects. |
| Parallel arithmetic | Compute adjacent columns of [`linear32`](../Library/Numerics/LinearAlgebra/Binary32/Program.lean) together, then compare SIMD implementations. | Preserve accumulation order per output, including the scalar tail.  Check rounding and special values on each target. |
| Embedded systems | Specialize word operations to 32 bits where ranges permit and retain operands in registers across instructions. | Recompute window bounds and image proofs.  Measure cycles on the board, interrupt or device service margins, flash, and stack. |
| GPU | Keep buffers on the device, reduce launches, and compare tiled kernels with the original WGSL and PTX programs. | Prove index bounds, race freedom, synchronization, and the specified arithmetic.  Measure a complete session and each transfer. |

The common path remains verified optimization of a Wasm module in memory or on disk.  [Instruction equivalence](../LeanExe/Optimization/README.md#proof-boundary-and-extension) preserves the whole observable store and fuel behavior.  Changes to allocation or representation require a separate theorem for the exposed interface.  A guard can select the original implementation when a specialization’s premises fail.  Each native back end needs its own simulation and file proofs.  [NoCompiler](nocompiler.md) can check proposed replacements independently.

An additional target such as RV64 would start with a measured application, a reference implementation on the hardware, and a review of instruction semantics, calling convention, and image proofs.  Shared analyses can justify which values are live and which arrays are disjoint.  The target determines the cost of each legal choice.
