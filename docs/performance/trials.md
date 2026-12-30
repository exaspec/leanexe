# A signed recurrence, a nested loop, and the Drone planner

Each of seven files replaces multiplication by three in one Wasm function.  For a local `x`, the replacement computes `(x << 1) + x` modulo 2⁶⁴.  The [arithmetic proof](../../tests/TestSupport/TranslationFile.lean) applies to each occurrence, including those inside loops and branches.  The [single-export proof](translation.md#checking-one-export) identifies the changed body and preserves the other functions, locals, signatures, and module metadata.

## Execution time

The [timing summary](trials.csv) gives changes in Wasmtime call time against O3 and runtime.  Each percentage is the median of 48 paired changes.  The table uses O3.  Negative values indicate less time.  Input size counts steps for the recurrence, words for the scan, and stations for the planner.

| Edited function | Input | Ryzen A | Ryzen B | X925 | A725 |
|---|---:|---:|---:|---:|---:|
| `signed.triple` | 131,072 | −49.77% | −49.87% | −33.74% | −33.21% |
| `signed.triple` | 1,048,576 | −49.92% | −48.98% | −33.89% | −33.30% |
| `wgsl.wordScan` | 4,096 | +0.05%\* | −0.04%\* | +0.20%\* | +0.23%\* |
| `wgsl.wordScan` | 131,072 | −0.08%\* | −0.11%\* | −0.33%\* | +0.07%\* |
| `drone.advance` | 15 | +0.03%\* | +0.03%\* | −0.02%\* | +0.02%\* |
| `drone.advance` | 64 | −0.03%\* | −0.08%\* | +0.01%\* | −0.05%\* |
| `drone.best` | 15 | −0.27%\* | −0.28% | −0.37% | +0.48% |
| `drone.best` | 64 | −0.16%\* | −0.13%\* | −0.11%\* | −0.18%\* |
| `drone.extend` | 15 | −0.39% | −0.37% | −0.12%\* | −0.19%\* |
| `drone.extend` | 64 | −1.35% | −1.35% | −0.53% | −0.74% |
| `drone.initial` | 15 | −0.02%\* | −0.02%\* | 0.00%\* | −0.02%\* |
| `drone.initial` | 64 | −0.03%\* | +0.01%\* | +0.02%\* | −0.02%\* |
| `drone.output` | 15 | −0.08%\* | +0.03%\* | −0.03%\* | 0.00%\* |
| `drone.output` | 64 | −0.04%\* | +0.01%\* | −0.06%\* | −0.02%\* |

An asterisk marks a difference that failed the [repeatability check](translation.md#timing).  Each CPU ran all 24 orders of O3, runtime, the proposed file, and a second O3 run, then reversed the order of the rounds.  The two trial medians must have the same sign.  Both magnitudes must exceed the largest absolute median difference between the two O3 runs across all inputs and both trials.  The thresholds in column order were 0.36%, 0.16%, 0.31%, and 0.38%.

O3 and runtime produced identical bytes for all three modules.  Using all three pairwise comparisons between identical files raised the thresholds to 0.69%, 0.36%, 0.33%, and 0.48%.  Against both baselines, the two signed inputs and the 64-station planner with the change to `extend` passed this stricter check on all four runs.  The smaller differences for the 15-station planner fell within the variation of the three controls or failed to repeat against both baselines.

For 1,048,576 steps the signed recurrence took 976 µs per call on Ryzen A under O3 and 489 µs after the change.  Across the four runs the reduction in whole-process time for this input ranged from 24.49% to 33.26%.  Changing `extend` saved 26 to 80 µs per call on the 64-station input and 0.44% to 1.17% of process time.  The scan showed no repeatable reduction in call time.

## Files and inputs

The [signed recurrence](../../Verified/Examples/Signed.lean) starts at −7.  Each step multiplies the previous value by three and subtracts the iteration index.  The [scan](../../Verified/Examples/Wgsl.lean) computes one output word per input word.  For output index `i`, the inner loop runs `i % 4` times.  This test uses the Wasm implementation.

The [planner](../../Demos/Drone/Program.lean) builds a table of best routes and follows the selected route back from the last station.  Each test times `compute` on the same [two terrains](../../tests/drone/corpus.txt).  Its call graph includes `initial`, `extend`, `best`, and `output`.  The change to `advance` serves as a control because `compute` never calls it.

| Edited export and file | Wasm sites | Executions per short call | Executions per long call |
|---|---:|---:|---:|
| [signed.triple](../../tests/translation/trials/signed.triple.wasm) | 1 | 131,072 | 1,048,576 |
| [wgsl.wordScan](../../tests/translation/trials/wgsl.wordScan.wasm) | 1 | 6,144 | 196,608 |
| [drone.advance](../../tests/translation/trials/drone.advance.wasm) | 1 | 0 | 0 |
| [drone.best](../../tests/translation/trials/drone.best.wasm) | 1 | 26,370 | 125,595 |
| [drone.extend](../../tests/translation/trials/drone.extend.wasm) | 4 | 19,530 | 365,715 |
| [drone.initial](../../tests/translation/trials/drone.initial.wasm) | 1 | 45 | 45 |
| [drone.output](../../tests/translation/trials/drone.output.wasm) | 1 | 210 | 4,032 |

## Proofs and cases

The [proof archive](trial-proofs.tar.gz) contains `Batch.lean`, `base.wasm`, and `output.wasm` for each edit.  After `make build`, these commands check the archived recurrence proof against both Wasm files in its directory and print the axiom reports.

```sh
tar --keep-old-files -xzf docs/performance/trial-proofs.tar.gz -C build
lake env tests/verified/checked-env.sh lean -j1 -s 65536 build/trial-proofs/signed.triple/Batch.lean
```

`make translation-trials BENCH_CORE=2` regenerates all seven proofs, runs the audits, and times the examples on CPU 2.  The public [driver](../../tests/translation/trials.py) uses the registered source, the O3 input, and the proposed bytes.  It reproduces the archive contents under `build/translation/trials/`.

The kernel checks the O3 recipe, Wasm typing, the edit, and the encoding and decoding equations.  LeanChecker replays the proof.  The [axiom walk](../../tests/verified/AllAxioms.lean) permits only `propext`, `Classical.choice`, and `Quot.sound`.  The [statement check](../../tests/translation/Audit.lean) matches each file’s bytes, the scope of the edit, the transferred statements, and the two batch specifications.  In a separate test I added a premise of `False` to the theorem about the optimized scan.  The theorem passed kernel replay and the axiom audit.  The statement check rejected the extra premise.

A separate proof and replay cover the runtime recipe.  Each run checked 270 transfers of 98 distinct source statements and produced 645 axiom reports for the seven files.  The 4,473 signed cases, 233 scan-module cases, and 577 planner cases give 5,283 distinct cases.  Testing the planner cases on each of five proposals gives 7,591 comparisons per version.

## Calls and heap limits

The [batch proofs](../../tests/TestSupport/TranslationTrials.lean) apply to any checked file for the corresponding source.  With the heap pointer initially at 4,096 and fresh arguments for each call, each theorem gives the result and a bound on the heap pointer at every return, including the warm-up.  For example, all five changes to the planner use the same theorem about `compute`.

```lean
theorem optimized.batches : Translation.Trials.PlannerRuns optimized.bytes :=
  Translation.Trials.plannerRuns optimized.file
```

The signed computation consumes no heap.  A scan of `n` words allows `8n + 56` bytes each for the input and output.  The planner allows the same input cost plus its [uniform bound](../../Demos/Drone/Verified.lean) of 2,251,064 bytes per call.  Reusing released blocks keeps the planner’s measured heap below this bound.

| Input | Timed calls | Allocations | Releases | Final heap pointer | Proved limit |
|---|---:|---:|---:|---:|---:|
| 131,072 steps | 128 | 0 | 0 | 4,096 | 4,096 |
| 1,048,576 steps | 16 | 0 | 0 | 4,096 | 4,096 |
| 4,096 words | 256 | 514 | 0 | 16,875,632 | 16,875,632 |
| 131,072 words | 16 | 34 | 0 | 35,657,584 | 35,657,584 |
| 15 stations | 32 | 561 | 495 | 57,640 | 74,295,016 |
| 64 stations | 8 | 594 | 576 | 255,952 | 20,268,784 |

The counters include the warm-up and all argument placements.  The [counting test](../../tests/translation/trials.mjs) instruments a copy of O3 in memory.  It runs the same batch on both unmodified files, checks each result against [Lean’s answer](../../tests/translation/TrialInputs.lean), and compares hashes of the sequences of result words or addresses, allocation and release counts, and memory sizes.  It also compares hashes of the final contents of linear memory.  The timer uses the unmodified files.

Peak resident memory includes the host.  For 64 stations, changing `best` or `initial` raised the median paired peak by 0.88% to 0.89% on both Ryzen machines.  For the longer scan, the peak fell by 0.38% on both Arm cores.  The Wasm allocation and release counts matched O3 in every comparison.

## Measurement

The [benchmark](../../tests/performance/translation.py) ran on clean checkouts at [24b3ccf80](https://github.com/exaspec/leanexe/tree/24b3ccf8031b39913108437779c68f0e37d538d9) with Lean 4.36 and Wasmtime 44.0.0.  A and B used CPU 2 on separate Ryzen 3 PRO 7330U machines.  The X925 and A725 runs used CPUs 8 and 3 on one NVIDIA GB10.  For each file, separate compilations with Wasmtime produced identical text sections on the two Ryzen hosts and identical text sections on both Arm cores.

The [host](../../hosts/wasmtime-host.c) places the arguments before the timed interval, then measures the call.  The driver checks the count and compares the final result of each batch with Lean’s answer.  Across the four runs the host made 473,088 timed calls after 10,752 warm-ups.  Process time includes startup, initialization, argument placement, warm-up, calls, output, and teardown.  The driver writes the raw measurements and CSV summary under `build/translation/trials/`.

The [verification and compilation records](trial-checks.csv) give the hashes of the files, proof sources, and machine code.  Per proposal, elaboration and kernel checking took 16.8 to 50.6 seconds and replay took 13.1 to 40.5 seconds.  The records give separate times for the audits.  Across the six orders of O3, runtime, and the proposed file, median validation times for the O3 and proposed files ranged from 16.7 to 73.1 µs.  Median process times for compilation and serialization ranged from 3.09 to 9.70 ms.  The proofs cover Wasm semantics.  The host, engine, and timers run outside Lean.
