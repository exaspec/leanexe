# Runtime profile in Wasmtime

The optional [runtime profile](../../LeanExe/Optimization/README.md#runtime-profile) removes repeated length checks from loops and specializes calls to small integer functions.  Compared with O3, it changed 23 exports in 17 of the 319 [registered modules](#corpus).  The other 302 files matched O3 byte for byte.

On 20 of the 28 inputs to changed exports, runtime took less time than both O2 and O3 in both trials on all three CPUs, beyond the [variation measured on identical files](#timing).  No changed export showed a repeatable increase by the same test.  The [memory measurements](counts.md#runtime-profile) agreed across profiles on every input, including peak live bytes, allocation counts, and heap growth.

## Time per call

LCG measures 1,048,576 steps of the linear congruential generator.  Sort and XOR operate on 4,096 and 131,072 words, respectively.  The times are medians in microseconds.  The last column gives the first and third quartiles of the paired changes from O3.  The Ryzen 3 PRO 7330U runs x86-64.  The Cortex-X925 and Cortex-A725 run AArch64 on one NVIDIA GB10.

| Input | CPU | O2 µs | O3 µs | Runtime µs | Runtime vs O3, middle half |
|---|---:|---:|---:|---:|---:|
| LCG 1,048,576 | 7330U | 3,319.0 | 3,320.8 | 970.4 | −70.82% to −70.67% |
| LCG 1,048,576 | X925 | 1,563.2 | 1,562.3 | 917.4 | −41.40% to −41.13% |
| LCG 1,048,576 | A725 | 2,952.2 | 2,951.9 | 1,247.5 | −57.77% to −57.72% |
| Sort 4,096 | 7330U | 9,571.7 | 9,609.9 | 6,391.6 | −34.90% to −32.72% |
| Sort 4,096 | X925 | 6,693.3 | 6,693.9 | 4,011.5 | −40.10% to −39.99% |
| Sort 4,096 | A725 | 11,292.3 | 11,291.4 | 7,833.2 | −30.65% to −30.61% |
| XOR 131,072 | 7330U | 93.85 | 93.33 | 65.29 | −30.71% to −29.11% |
| XOR 131,072 | X925 | 76.90 | 77.00 | 43.05 | −44.62% to −43.07% |
| XOR 131,072 | A725 | 112.0 | 112.0 | 93.27 | −17.24% to −15.85% |

The [instruction counts](counts.md#runtime-profile) explain the work removed in each case.  For the LCG, the optimizer replaced two calls per step with arithmetic in the loop.  For the sort, it removed a length load and a check for each of 8,386,560 pairs of indices.  For exclusive or (XOR), it removed one length check per word.

The [comparison with C and Rust](references.md) includes eight exports at two input sizes.  For the 4,096-word sort, runtime took 1.46 to 2.74 times as long as C and 3.06 to 4.21 times as long as Rust.

The [generator comparison](jump.md#timing) measures a different choice available to the caller.  For 1,048,576 steps, the LCG's `jump` export took less than a microsecond on each CPU.  It computes the same result as `advance` by repeated squaring.

## Process time and memory

The [process measurements](runtime-process.csv) cover the same batches from fork through exit.  They include Wasmtime startup, input reads and allocation, a warm-up call, the timed calls, result printing, and teardown.  The [host](../../hosts/wasmtime-host.c) places fresh arguments before each call.  The last column gives the median fraction of process time spent in the timed calls with runtime.

| Input | CPU | Timed calls | O3 ms | Runtime ms | Change from O3 | Time in calls |
|---|---|---:|---:|---:|---:|---:|
| LCG 1,048,576 | 7330U | 24 | 87.69 | 28.89 | −67.02% | 80.6% |
| LCG 1,048,576 | X925 | 24 | 41.77 | 25.61 | −38.63% | 85.9% |
| LCG 1,048,576 | A725 | 24 | 78.68 | 36.04 | −54.19% | 83.1% |
| Sort 4,096 | 7330U | 8 | 90.68 | 61.93 | −31.63% | 82.4% |
| Sort 4,096 | X925 | 8 | 63.24 | 39.09 | −38.19% | 82.1% |
| Sort 4,096 | A725 | 8 | 106.83 | 75.67 | −29.18% | 82.8% |
| XOR 131,072 | 7330U | 32 | 24.45 | 23.41 | −3.98% | 9.0% |
| XOR 131,072 | X925 | 32 | 17.59 | 16.45 | −6.35% | 8.4% |
| XOR 131,072 | A725 | 32 | 23.72 | 23.11 | −2.65% | 12.9% |

For 21 of the 28 inputs, runtime used less process time than O2 and O3 in both trials on all three CPUs.  The differences exceeded the [variation on identical files](#timing).  For XOR on the X925, the timed calls occupied 14.0% of the O3 process.  Reducing their time by 44.25% cut process time by 6.35%.  [Reusing one input across calls](reuse.md) reduces the cost of placement.

The comparison uses separate controls for process time, initialization time, and peak resident memory.  On Ryzen, startup for `bignum3.significant` took 0.82% longer than O3 in the pooled comparison.  On each Arm core the increases in peak resident memory over O3 exceeded the controls in both trials for five inputs.  The largest such increase was 0.081% for `dancingLinks.nodeCount`.  The [Wasm heap counters](counts.md#runtime-profile) measure allocations inside the module.

## Changes from O2 and O3

A negative number means a shorter time with runtime.  The [complete table](runtime-times.csv) gives the two trials, pooled medians, quartiles, and control values for all 38 inputs.  The first nine rows use the larger input for each export.  Linear and Norm denote matrix multiplication and layer normalization.  The last five use 131,072 elements each except for the calculator, which multiplies a 128-digit number by −123456789.

| Input | 7330U vs O2 | X925 vs O2 | A725 vs O2 | 7330U vs O3 | X925 vs O3 | A725 vs O3 |
|---|---:|---:|---:|---:|---:|---:|
| LCG 1,048,576 | −70.76% | −41.32% | −57.75% | −70.76% | −41.29% | −57.74% |
| Xorshift 1,048,576 | −0.25% | −22.79% | −12.45% | −0.32% | −22.77% | −12.46% |
| Sort 4,096 | −33.30% | −40.05% | −30.64% | −33.66% | −40.07% | −30.63% |
| Product 131,072 | −0.71% | −1.96% | −17.50% | −0.72% | −1.88% | −17.44% |
| XOR 131,072 | −30.46% | −43.95% | −16.58% | −30.20% | −44.25% | −16.66% |
| Drone 64 | −6.53% | −7.29% | −6.54% | +0.02% | −0.03% | 0.00% |
| Histogram 4,096 | −10.38% | −6.43% | −12.79% | −0.24% | −0.16% | −0.08% |
| Linear 768 | −0.02% | +0.02% | −0.04% | −0.28% | 0.00% | +0.02% |
| Norm 768 | 0.00% | −0.01% | +0.01% | 0.00% | 0.00% | 0.00% |
| `fold.calls` | −69.84% | −75.04% | −62.77% | −69.77% | −75.19% | −62.65% |
| `arrays.dot` | −20.63% | −45.00% | −17.54% | −20.52% | −45.03% | −17.59% |
| `arrays.count` | −62.69% | −57.76% | −50.99% | −62.71% | −57.79% | −51.08% |
| `enums.run` | −3.34% | −0.50% | +0.13% | −3.15% | −0.52% | +0.13% |
| `bignumCalc.calcLine` | −2.34% | −1.33% | −0.41% | −2.20% | −1.51% | −0.56% |

Only Drone and Histogram differ between O2 and O3.  Runtime inherits O3's changes to those files.  The file containing matrix multiplication and layer normalization matches across all three profiles.

Inlining the call that adds `5 * x + 1` for every word in [the fold](../../Verified/Examples/Fold.lean) cut its execution time by 63% to 75%.  Xorshift on Ryzen showed little change after inlining.  Each update still requires three dependent shifts and exclusive ors.  The largest observed increases over O3 for changed exports were 0.15% for `folds.productArray` on Ryzen and 0.13% for `enums.run` on the A725.

The comparison of local declarations and instruction bytes, including call indices, gives 16 distinct pairs of O3 and runtime function bodies.  The four copies of `significant` share one pair.  Four other bodies appear in two modules each, for counting matches, insertion sort, product, and exclusive or.  Of the 16 pairs, 11 took less time with runtime on every tested input and CPU.

## Timing

The [twenty fixed inputs](../performance.md#comparing-execution-across-profiles) cover ten exports at two sizes each.  Five of those exports changed from O3.  The [additional inputs](../../tests/performance/Extra.lean) cover the other eighteen changed exports.  The two sets give 28 measurements of changed code and ten of unchanged bodies on each CPU.

The measurements used [cc6d31499](https://github.com/exaspec/leanexe/tree/cc6d3149911af7c40ed4233ec10289af562350aa) and Wasmtime 44.0.0.  Each set ran twice per core, with twelve rounds per trial.  In the [first set](runtime.json.gz), each of six profiles occupied each position twice and followed every other profile twice.  The [additional set](extra.json.gz) used each of the six orders of O2, O3, and runtime twice.  The Ryzen ran on logical CPU 2 with the powersave governor.  The X925 and A725 ran on CPUs 8 and 3 with the performance governor.

Each process warmed up once and timed a fixed number of calls.  The timer includes the Wasmtime API call and output allocation.  It excludes compilation, argument placement, and output formatting.  The [driver](../../tests/performance/measure.py) compared the last result of each batch with Lean.  The [batch proofs](batches.md) cover every return in the runtime runs, including warm-up.

A time per call is the median batch duration divided by the call count.  Each paired change equals `100 × (runtime / baseline − 1)` for the two batch times in that round.  The reported change is the median over 24 pairs.

The controls compare profiles that emitted identical files for the same input.  Each CPU has 68 such comparisons in the first set and 18 in the additional set.  For each set and CPU, the threshold is the largest absolute median change among its controls.  A change counts if both trial medians exceed the threshold in the same direction.

| CPU | Threshold, first set | Threshold, additional set | Lower than O2 | Lower than O3 |
|---|---:|---:|---:|---:|
| Ryzen 3 PRO 7330U | 0.62% | 0.68% | 22 of 28 | 22 of 28 |
| Cortex-X925 | 0.90% | 0.65% | 27 of 28 | 26 of 28 |
| Cortex-A725 | 0.89% | 0.71% | 26 of 28 | 26 of 28 |

In the [results table](runtime-times.csv), the `repeat` columns use the pooled controls.  The `separate` columns use each trial's controls.  Using separate controls reduces the O2 count by one on both Arm cores and the O3 count by one on the A725.  Both methods identify the same 20 inputs with improvements over both profiles on every CPU.

In [two further trials](runtime-repeat.json.gz) on the same Ryzen core at [9b119547b](https://github.com/exaspec/leanexe/tree/9b119547b698bc7b538e7fbcd5b955aa090db6b8), the digests of the Wasm files and the Wasmtime host matched the earlier records.  With thresholds of 0.82% and 0.67%, runtime again reduced time on the same 22 of 28 inputs against both O2 and O3.  One more input, `fold.words`, met the criterion against O3 alone, with savings of 1.34% and 0.89%.  O2 and O3 emitted identical files for this input.  The difference between those two comparisons measures timing variation.

## Corpus

The [per-module report](runtime.csv) identifies the changed exports among 7,865 functions and gives proof and test counts and the digest of each file.  The loop rule changed 20 exports and the call rule changed three.  For each [encoding](grouped.md), the Wasm files, proof sources, proof inventories, and case results matched byte for byte across x86-64 and AArch64.  The [replay results](verification.md) include all six profiles.

For each encoding, Lean checked 319 file theorems, 319 proofs of module equivalence, 319 transfer rules for `Wasm.Runs`, and 18,531 named transfers.  The 19,488 axiom reports contained only `propext`, `Classical.choice`, and `Quot.sound`.  The three general theorems cover `treecopy` and `byhand`, which have no named transfers.  A [separate check](masters.md#coverage) transferred 625 more specifications to both encodings of the runtime files, including all 346 library master theorems for registered modules.

The [case suites](../../LeanExe/Optimization/corpus.md#wasmtime-execution) called 1,870 of 4,355 application exports.  In each run, Wasmtime matched all 346,368 expected outcomes, including 317 traps.  The 346,051 normal returns recorded 3,948,231 allocations and 1,242,666 frees, including argument placement.  Live block counts matched all 298,438 expectations.  Twelve additional [GPT sessions](../../tests/gpt/sessions.sh) recorded 235 allocations and 235 frees.  The results and counts agreed with O2 and O3.

## Proofs of the output

The [loop rule](../../LeanExe/Optimization/ArrayRange.lean) requires a saved length, a stable pointer, a bound on the index, and a proof that the loop preserves the length in memory.  For insertion sort the O3 analysis stopped at `i32.eqz`.  The [additional instruction proofs](../../LeanExe/Optimization/IntegerLoops.lean) extend the analyses of local variables and the store.

The [call rule](../../LeanExe/Optimization/IntegerCalls.lean) checks the target, signature, and complete body of each helper.  The LCG calls a wrapper that passes two constants to a second function.  The replacement uses two nested result blocks to preserve the interpreter's fuel checks at both calls.  Xorshift writes each result back to the same local slot.  Its proof accounts for the intermediate writes.

[Composition](../../LeanExe/Optimization/Context.lean) lifts each rewrite into its enclosing instruction sequence.  [Module equivalence](../../LeanExe/Optimization/Bodies.lean) preserves the call result, traps, and observable effects.  The [file proof](../../Verified/Memory/Optimized.lean) applies the recipe to the registered source module, checks each encoded function, and proves that the emitted bytes decode to the optimized module.  The [sorting example](array-call.md) combines this equation with the transferred source theorem and its heap bound.

After the file check, [`make opt-replay`](../verified-manual.md#optimized-wasm) elaborates the proof again and runs LeanChecker against the checked imports in a separate process with the same Lean kernel.  The [audit](../../tests/verified/AllAxioms.lean) walks dependencies from every project declaration in that environment.  The [comparison](../../tests/verified/OptimizedEntries.lean) checks the byte literal against the Wasm file and the types and dependencies of the three general theorems and each named transfer.  For a named transfer the only change to the source statement is the module argument in its conclusion.

The proofs use [Talos's Wasm semantics](../trusted-base.md).  The Wasmtime implementation and timing programs remain outside the proof.

## Reproduction

The [optimization commands](../../LeanExe/Optimization/README.md#runtime-profile) check the files and compare O2, O3, and runtime.  `make opt-check OPT=runtime GROUP_LOCALS=1` and `make grouped-report OPT=runtime` add the second encoding.  The standard AArch64 check ran at [5c5ce9b9f](https://github.com/exaspec/leanexe/tree/5c5ce9b9f0153fc9b9224d296ff8226172008c9f).  The grouped check on AArch64 and both x86-64 checks ran at [cc6d31499](https://github.com/exaspec/leanexe/tree/cc6d3149911af7c40ed4233ec10289af562350aa).  The runs used `LC_ALL=en_US.UTF-8` to keep the GPT session files in the same order.

The [profile commands](../performance.md#comparing-execution-across-profiles) generate the timing records.  The [report](../../tests/performance/report.py) reads the compressed archives directly.

```sh
uv run tests/performance/report.py --pool --base O3 docs/performance/runtime.json.gz
uv run tests/performance/report.py --pool --base O2 docs/performance/extra.json.gz
```

The `Oruntime` rows compare the runtime profile with the selected baseline.  The first archive also includes O0, O1, and Os.
