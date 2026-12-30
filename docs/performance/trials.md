# A signed recurrence, a nested loop, and the Drone planner

Each of seven files replaces multiplication by three in one Wasm function.  For a local `x`, the replacement computes `(x << 1) + x` modulo 2⁶⁴.  The [arithmetic proof](../../tests/TestSupport/TranslationFile.lean) applies to each occurrence, including those inside loops and branches.  The [single-export proof](translation.md#checking-one-export) identifies the changed body and preserves the other functions, locals, signatures, and module metadata.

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

After `make build`, `make translation-trials BENCH_CORE=2` runs the checks and measures all seven examples on CPU 2.  The [driver](../../tests/translation/trials.py) constructs the proof for each file from the registered source, the O3 input, and the proposed bytes.  The public checkout supplies all proof code.  The [proof archive](trial-proofs.tar.gz) contains the generated `Batch.lean`, `base.wasm`, and `output.wasm` for each edit.  The command reproduces those files under `build/translation/trials/`.

The kernel checks the O3 recipe, Wasm typing, the edit, and the encoding and decoding equations.  LeanChecker replays the proof.  The [axiom walk](../../tests/verified/AllAxioms.lean) permits only `propext`, `Classical.choice`, and `Quot.sound`.  The [statement check](../../tests/translation/Audit.lean) matches each file’s bytes, the scope of the edit, the transferred statements, and the two batch specifications.  In a separate test I added a premise of `False` to the theorem about the optimized scan.  The theorem passed kernel replay and the axiom audit.  The statement check rejected the extra premise.

A separate proof and replay cover the runtime recipe.  O3 and runtime produced identical Wasm bytes for all three modules.

The seven proofs transfer 270 named specifications across 98 distinct source statements.  The 4,473 signed cases, 233 scan-module cases, and 577 planner cases give 5,283 distinct cases.  Testing the planner cases on each of five proposals gives 7,591 comparisons per version.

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
