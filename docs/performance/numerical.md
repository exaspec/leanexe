# Sharing reductions and reusing output arrays

At width 768, [the two Wasm replacements](../../tests/TestSupport/Numerical/Replacement.lean) made layer normalization 295 to 484 times faster and reduced matrix-vector multiplication time by 31% to 47% relative to O3.  Both compute the original Lean functions with the same allocation bounds.  A separate file accepts a destination array, which eliminates one allocation per further call.  That change reduced normalization time on all three processors and increased matrix time on two.

## Files and checks

After `make build`, `make perf-numerical` checks three files.  The standard optimization profiles and the [GPT-2 demo](../../Demos/Gpt32/README.md) keep their original programs.

| File under `build/` | Exports | Proof |
|---|---|---|
| `optimized/O3/gpt32.wasm` | Original O3 | [Baseline and replacement](../../tests/performance/numerical/Files.lean) |
| `performance/numerical/gpt32.wasm` | Same interface, with changes confined to functions 4 and 5 | [File comparison and traps](../../tests/performance/numerical/Files.lean) |
| `performance/numerical/reuse.wasm` | `normInto32` and `linearInto32`, with a final destination pointer | [Reusable buffers](../../tests/performance/numerical/ReuseFiles.lean) |

The [driver](../../tests/performance/numerical/check.py) validates each file, runs Lean, replays the compiled proofs in a second kernel invocation, walks their axiom dependencies, and checks the theorem statements and bytes.  The [audits](../../tests/performance/numerical/Audit.lean) checked 26 generated specifications per GPT file and [four for the buffer file](../../tests/performance/numerical/ReuseAudit.lean).  The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.  With the fuel proofs and prebuilt imports on the GB10, the two GPT files took 116.6 seconds for proof checking, 62.7 for replay, and 10.0 for the audits.  The buffer file took 16.2, 11.8, and 12.3 seconds, respectively.

[Wasmtime tests](../../tests/performance/numerical/cases.py) compared 248 calls across all 13 GPT exports per file, including empty arrays, odd matrix widths, rectangular weights, and oversized results.  The resident tests ran four calls on each of 24 inputs with each destination policy.  In the [generation test](../../tests/gpt32/VerifiedNative.lean), the replacement matched the score bits at each of 15 steps across three models.  The timing measurements cover individual functions.

## Proofs

The [Wasm edit](../../tests/TestSupport/Numerical/Replacement.lean) replaces the two function records before O3.  Lean identifies the edited module with a second verified compilation and proves that replacing the corresponding functions in the decoded O3 module gives the decoded result.  [Source equalities](../../tests/TestSupport/Numerical/Correct.lean) and equality of the generated allocation bounds transfer both entry specifications.  The two proofs apply to arbitrary inputs under the original representation, separation, and capacity premises.

[Normalization](../../tests/TestSupport/Numerical/Program.lean) computes the mean and variance once each and squares a shared difference.  The matrix loop accumulates two adjacent columns in parallel, in the original row order for each sum.  With an odd number of columns, the last iteration reads the final column twice and discards the second result.  [The fill theorem](../../tests/TestSupport/Numerical/Fill.lean) assigns each output position to the iteration that writes it and proves that the other iterations leave it unchanged.  It applies to arbitrary prior contents of a correctly sized destination.

For a result of width `d`, room for `8*d + 56` bytes above the heap top excludes a trap under the entry premises.  With less space, the original specification permits an abort at `unreachable`.  The two files need not agree on all effects of a permitted abort.  The new normalization allocates before the reduction.  A separate [prefix proof](../../tests/TestSupport/Numerical/Guard.lean) shows that all four entries trap at `unreachable` with unchanged store for every width of at least 2²⁹ and fuel of at least two, even without valid input pointers.

[Fresh batches](../../tests/TestSupport/Numerical/Batches.lean) place the inputs before each call.  [Retained batches](../../tests/TestSupport/Numerical/Inputs.lean) place them once.  For [reuse](../../tests/TestSupport/Numerical/Sessions.lean), the host also places a destination of the output length disjoint from all three inputs.  Each invocation consumes the latest owned destination and returns an owned result.  The host passes the returned pointer to the next call.  The proof preserves all three inputs and bounds the heap top by its initial post-placement value for any number of calls.  With initial top 4,096 and array lengths `x`, `y`, `b`, and `d`, the bound is `4096 + 8*(x+y+b+d) + 224` bytes.  It must fit the module’s memory cap.

## Interpreter fuel

The [file proofs](../../tests/performance/numerical/Files.lean) give [sufficient fuel](../../tests/TestSupport/Numerical/Limits.lean) before execution.  Let `d` be the normalized width, `k` the input width of the matrix product, `n` its output width, and `a` the initial number of free blocks plus six.  Division in the table rounds down.

| File | Normalization | Matrix-vector product |
| --- | --- | --- |
| O3 | `max(a, 2d + 8)` | `max(a, n + k + 8)` |
| Replacement | `max(a, d + 5)` | `max(a, n + 5, (n + 1)/2 + k + 8)` |
| [Reusable buffer](../../tests/performance/numerical/ReuseFiles.lean) | `d + 5` | `(n + 1)/2 + k + 8` |

Talos spends fuel on nesting, calls, and loop iterations.  Consecutive loops can use the same budget.  The [loop proof](../../tests/TestSupport/Numerical/Counted.lean) tracks the counter and bound through each body.  The [allocator proof](../../tests/TestSupport/Numerical/Allocator.lean) counts one visit per free block and includes the last guard test, even after a successful fit.  It requires the heap invariant.  The buffer entries make no calls.

At every fuel value at least as large as its bound, each file meets the original postcondition under the original entry premises.  Taking the larger bound suffices for the comparison.  The [entry theorem](../../tests/TestSupport/Numerical/Entry.lean) also gives the joint threshold from the [least sufficient fuel](../../tests/TestSupport/Numerical/Fuel.lean) for each file.  Finding those minima can require interpretation.  The [standard optimizer](../../LeanExe/Optimization/README.md) retains its equivalence at every fuel value.

## Execution time

The table gives median microseconds per call at width 768 with fresh inputs, including output allocation.  The [C](../../tests/performance/numerical/reference.c) and [Rust](../../tests/performance/numerical/reference.rs) references also share the reductions and pair columns.  They use the same eight-byte slots, binary32 operations, and accumulation order.  Their role is timing and comparison on the tested inputs.  The artifact proofs cover Wasm.

| Function | CPU | O3 | Replacement | C | Rust |
|---|---|---:|---:|---:|---:|
| Normalization | Ryzen 3 PRO 7330U | 2,359.86 | 7.99 | 3.34 | 3.43 |
| Normalization | Cortex-A725 | 8,960.59 | 21.31 | 3.12 | 3.40 |
| Normalization | Cortex-X925 | 5,172.56 | 10.68 | 1.88 | 1.92 |
| Matrix | Ryzen 3 PRO 7330U | 1,368.17 | 941.37 | 751.24 | 636.75 |
| Matrix | Cortex-A725 | 4,241.19 | 2,601.98 | 1,035.28 | 1,041.10 |
| Matrix | Cortex-X925 | 2,637.08 | 1,406.90 | 259.73 | 257.87 |

At width 128 the normalization speedups were 44 to 71 times, and matrix times fell by 34% to 46%.  Input placement is separate.  On the X925, copying the three matrix inputs at width 768 took 1.02 ms per call, compared with 1.41 ms for the replacement function.

The next comparison keeps inputs resident for both versions.  Each percentage is the median paired change in call time from passing a reusable destination instead of allocating an output.  It includes the differences in generated code between the two files.  Negative values mean less time.

| Width | Operation | Ryzen | A725 | X925 |
|---|---|---:|---:|---:|
| 128 | Normalization | −30.54% | −9.76% | −9.27% |
| 768 | Normalization | −34.42% | −9.85% | −10.56% |
| 128 | Matrix | −1.44% | −0.02%* | −1.77% |
| 768 | Matrix | +7.91% | +1.32% | −0.36% |

The starred change fell within control variation.  At width 768, placing all three matrix inputs and allocating a result for each of 17 calls used 68 allocations and 80,543,744 bytes of linear memory.  Retaining the inputs reduced those figures to 20 and 4,849,664.  Reusing the output reduced them to four and 4,784,128.  Each test kept the allocations until the instance closed.

## Work and measurement

The [instruction counts](numerical-counts.csv) come from an instrumented copy.  The driver compares its output, counters, and memory with the checked bytes.  At width 768, normalization went from 2,956,032 to 6,149 binary32 operations and from 3,543,552 to 8,448 word loads.  The matrix loop retained 1,180,416 binary32 operations and reduced word loads from 2,360,832 to 1,771,776.  Both replacements initialize the result before filling it, increasing word stores from 769 to 1,537.  Both reusable entries use 768 stores and add zero bytes to the heap after placement.

`make perf-numerical-bench BENCH_CORE=2` includes the checks and builds the C and Rust references with the system C compiler and `rustc`.  The [driver](../../tests/performance/numerical/bench.py) pins execution to one Linux CPU.  Each of two blocks contains 28 balanced rounds of 14 variants.  The second reverses the order of the rounds.  Each [Wasmtime](../../tests/performance/numerical/calls.c) or [native](../../tests/performance/numerical/native.c) process warms up once, times 128 calls at width 128 or 32 normalization and 16 matrix calls at width 768, and compares every result bit with Lean outside the timed interval.  Loading the inputs, compiling the module, and initializing the instance also fall outside that interval.

The [measurements](numerical.json.gz) use [revision 5ab16287d](https://github.com/exaspec/leanexe/tree/5ab16287d225a691b2ecd6ce541972a9466da07e) and Wasmtime 44.0.0.  The [summary](numerical.csv) includes quartiles, control times, placement, process time and peak resident memory, compilation, initialization, and the two block estimates.  A change qualifies when both estimates have the same sign and both magnitudes exceed the largest absolute median change between duplicate runs of the replacement in any block on that CPU.  The [report program](../../tests/performance/numerical/report.py) checks that source revisions, inputs, and proof hashes match across CPUs before combining the measurements.

After the [fuel proofs](https://github.com/exaspec/leanexe/commit/cad4855e488ba5b23fda1be4a48390d9bb9c4a65), `make perf-numerical` on x86-64 and AArch64 reproduced all three timed Wasm files byte for byte.  The two runs also agreed on the instruction counts, case results, allocations, and results of calls with retained buffers.
