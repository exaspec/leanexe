# Public proofs for externally optimized Wasm files

A [private optimization VKB](optimization-vkb.md) can guide a producer’s search.  The recipient reconstructs a proof from the proposed bytes and the names of the exports and rules.  The [single-export check](#checking-one-export) and the [composition check](#checking-an-ordered-list-of-edits) use the public checkout.

## Checking one export

After `make build`, the [single-export check](../../tests/translation/file.py) takes a [registered module name](../../tests/verified/modules.txt), an export, a rule, and a Wasm file.  Both examples use files from the checkout.

```sh
make translation-file MODULE=folds EXPORT=xorArray RULE=loop-length WASM=tests/translation/Folds.wasm
make translation-file MODULE=fold EXPORT=calls RULE=scale-add WASM=tests/translation/Inline.wasm
```

The driver regenerates the O3 input with canonical local declarations.  The proposed file must change one defined function with a unique export and a unique body in that input.  The [scope theorem](../../tests/TestSupport/TranslationFile.lean) specifies the output as the original module with that function’s body replaced.  A change to a second body, a local declaration, an export, or a data segment fails the file check.

| Rule | Check on the selected body |
|---|---|
| `loop-length` | The public loop rule and interval folding produce a body whose instruction encoding must match the proposed one. |
| `scale-add` | The proof follows both bodies through blocks, loops, and branches.  Each edit replaces multiplication by 2ᵏ + 1 or a call to a matching integer helper with shifts and additions. |

The [initial comparison](../../tests/translation/Inspect.lean) diagnoses changes outside the requested function.  In a test on `calls`, changing the shift count from 2 to 3 passed that check and Wasm validation.  The proof failed at the replacement for the call, where the changed expression multiplied by 9 in place of 5.

The driver constructs the proof from the checkout’s Lean code and treats the proposed bytes as data.  It checks Wasm typing, encoding, and decoding for both files, replays the proofs, audits their axioms, and compares the [named transfers](../../tests/TestSupport/ArtifactAudit.lean) with the specifications in the registered source module.

The driver prints the path of a fresh directory under `build/translation/` containing `Proof.lean`, `base.wasm`, `output.wasm`, and `checked.json`.  The JSON record gives the inputs, hashes, and times for proof checking, replay, and the two audits.  The separate example and timing targets run Wasmtime and check additional specifications for their workloads.

## Checking an ordered list of edits

`make translation-chain` takes one final file and a JSON array of export and rule pairs.  This example uses the [published combination](../../tests/translation/Combined.wasm).

```sh
make translation-chain MODULE=fold WASM=tests/translation/Combined.wasm \
  STEPS='[["calls","scale-add"],["words","loop-length"],["words","scale-add"]]'
```

The [driver](../../tests/translation/file.py) regenerates the O3 module.  It constructs the intermediate body of `words` with the loop rule and takes both final bodies from the supplied bytes.  Each step must change its named function.  The checker requires a unique export and a unique current body at that step.  When a name recurs, only `loop-length` can precede another change to that name.  The rule `scale-add` checks the sites visible in the final body and can cover several replacements in one step.

[The composition theorem](../../tests/TestSupport/TranslationChain.lean) records the ordered pairs in its statement.  For each step it requires the rule applied to the preceding module, exact scope of the body update, Wasm typing of the result, and equivalence for every call and fuel limit.  In particular, a proof about a helper function must still apply after the preceding edits.  The file theorem composes these equivalences and checks the final encoding and decoding.  The [audit](../../tests/translation/Audit.lean) compares the path in the theorem with the request.  It also checks the existing batch statements for `fold`, `folds`, `libwordreductions`, `signed`, `wgsl`, and `drone`.

For the example, the second kernel invocation and axiom walk checked a proof with 23 named transfers.  Omitting `words` fails the initial scope check.  Declaring only the loop change to `words` fails the proof because the proposed body also uses the arithmetic rule.  In each case the driver writes the result directory only after every check succeeds.

## Examples

The [public check](../../tests/translation/check.py) starts from a LeanExe checkout and four Wasm files.  After `make build`, `make translation-check` emits the canonical and O3 inputs, checks the proofs, and runs the cases.  The compiler and the built-in profiles retain their existing behavior.

| Public file and proof | Registered module | Change from O3 | Named transfers | Cases |
|---|---|---|---:|---:|
| [Reductions](../../tests/translation/Reductions.wasm) · [Proof](../../tests/translation/Reductions.lean) | `libwordreductions` | Remove a repeated length check in `xorArray`.  Leave `productArray` unchanged. | 6 | 75 |
| [Folds](../../tests/translation/Folds.wasm) · [Proof](../../tests/translation/Folds.lean) | `folds` | Apply the same rule to XOR in a second module. | 4 | 70 |
| [Inline](../../tests/translation/Inline.wasm) · [Proof](../../tests/translation/Inline.lean) | `fold` | In `calls`, replace a call computing `5x + 1` with a shift and two additions. | 23 | 108 |
| [Combined](../../tests/translation/Combined.wasm) · [Proof](../../tests/translation/Combined.lean) | `fold` | Keep the change to `calls`.  In `words`, remove a length check and replace multiplication by three with a shift and addition. | 23 | 108 |

The first pair uses a [public loop rule](../../LeanExe/Optimization/IntegerLoops.lean) on one export.  The runtime profile applies the rule to both XOR and product.  The second pair uses a [new arithmetic proof](../../tests/TestSupport/Scale.lean) for multiplication by 2ᵏ + 1 modulo 2⁶⁴.  The second read of the local must yield the original operand.  The block around the shift count in the inlined code preserves fuel exhaustion at the call.  The proof covers every input and fuel value, including invalid operand states.

## What the recipient verifies

1. The [registry](../../tests/verified/modules.txt) identifies the source.  The O3 file theorem checks the public recipe on that source.  The four examples also check the canonical file theorem for the unoptimized bytes.
2. The [body proofs](../../tests/TestSupport/Translation.lean) use instructions read from both files.  For XOR, equality of two successful instruction encodings identifies the proposed body with the result of the selected rule.  For `words`, the shift proof starts at the body produced by the length rule.  Replacing a body changes every occurrence of that body.  A producer that wants to change only one function needs a unique match or a different proof.
3. `Context.correct` lifts the edits to the entire module, including internal and recursive calls.  `Equivalent.trans` composes that result with the O3 proof.  The [file theorem](../../Verified/Memory/Optimized.lean) proves that the module encodes to the delivered bytes and that those bytes decode to the same module.  Separate theorems prove Wasm typing for the O3 and proposed modules.
4. LeanChecker replays each proof in a fresh process with the same Lean kernel.  The [axiom walk](../../tests/verified/AllAxioms.lean) permits only `propext`, `Classical.choice`, and `Quot.sound`.  The [statement check](../../tests/translation/Audit.lean) compares both byte literals with the files and each named specification with its source, preserving the binders, premises, and postcondition.  The [shared audit](../../tests/TestSupport/ArtifactAudit.lean) requires the exact recipe for built-in profiles.
5. The reductions file also inherits the [three mathematical specifications](../../Library/Numerics/Reductions/Word/Master.lean) and the [session proof](../../tests/TestSupport/WordSession.lean).  The latter starts at the decoded file’s initial store and proves continued ownership of one array through any number of cycles of sum, product, and XOR.

The recipient controls the Lean declarations and proof code that run during elaboration.  A third party can supply Wasm data for a supported proof.  A new proof method requires review of its Lean code.  The [VKB entry](../../VKB/entries/wasm-file-pairs/README.md) describes the reusable steps.  Wasmtime, the host, and the timers run outside Lean.

## Batches with scalar or array results

`make translation-trials` checks [seven more files](trials.md) and compares them with O3 and runtime.  It times a signed recurrence, a scan with a nested loop, and the Drone planner.  The [batch proofs](../../tests/TestSupport/TranslationTrials.lean) cover each complete sequence of calls, including the warm-up.

## Test results

The four files differ from the outputs of O0, O1, O2, O3, Os, and runtime for their respective sources.  All 56 named transfers passed.  The two files for `fold` transfer the same 23 source theorems to different outputs.  The 361 cases per version include two expected traps.  The canonical, O3, and proposed files agreed on all results.  Across the 359 normal returns, each version recorded 581 allocations and 152 releases.  The driver compares the counter sequence per export and writes `build/translation/checked.json` after all checks pass.

Changing `i64.xor` to `i64.or` and renaming an export both passed Wasm validation.  The byte audit and the file proofs rejected each change.  Lean also [proved the mismatches](../../tests/translation/Rejection.lean).  The statement check rejected a different registered source, a missing session proof, and a theorem with an extra premise of `False`.  The last theorem passes the kernel with that premise.

## Timing

On Linux, `make translation-bench BENCH_CORE=2` runs the public check, verifies the [runtime files](../../tests/translation/Runtime.lean), and measures all three versions on CPU 2.  All ten files have proofs of Wasm typing, equivalence to the source module, and the decoding equation.  The [driver](../../tests/performance/translation.py) checks that the bytes still match the proofs.  It writes the measurements and a CSV summary under `build/translation/`.

The [batch proofs](../../tests/TestSupport/TranslationBatches.lean) apply to every array up to the stated length and every seed for `words`.  Each proof starts at the initial store of the decoded file and includes the warm-up and every timed call.  The host places a fresh array before each call.  The [placement proof](batches.md) bounds the heap pointer after placement and at return.

| Inputs | Words | Timed calls | Heap bound in bytes |
|---|---:|---:|---:|
| Reductions | 4,096 | 256 | 8,439,864 |
| Reductions | 131,072 | 32 | 34,608,952 |
| Folds, Inline, Combined | 131,072 | 16 | 17,830,840 |

The [inputs and expected results](../../tests/translation/Inputs.lean) come from Lean.  The [host](../../hosts/wasmtime-host.c) times the Wasmtime call, excluding argument placement.  The driver checks the count and last result of each batch and reads the allocation and release counters in a separate single call.  Process time includes startup, input reads, placement, warm-up, the timed calls, output, and teardown.  Peak resident memory covers the whole process.  Separate runs measure validation and compilation with serialization.

Each trial uses all 24 orders of O3, runtime, the proposed file, and a second run of the O3 file.  The second trial visits the orders in reverse.  A paired change is `100 × (proposed / baseline − 1)`.  For each CPU and metric, the threshold is the largest absolute median change between the two O3 runs across inputs and trials.  The summary counts a difference as repeatable when both trial medians exceed that threshold in the same direction.

## Execution results

The [raw measurements](translation.json.gz) follow the order of the runs in the table.  They come from clean checkouts at [82f169b76](https://github.com/exaspec/leanexe/tree/82f169b76bf4e2ab046c6d9c7c17bb5554b63478) with Lean 4.36 and Wasmtime 44.0.0.  Runs A and B used CPU 2 on separate Ryzen 3 PRO 7330U machines with the Linux `powersave` governor.  The X925 and A725 runs used CPUs 8 and 3 of the same NVIDIA GB10 with the `performance` governor.  The proof processes could run on any core.  The [summary](translation.csv) gives all twelve inputs per run, both trial medians, the middle half of the paired changes, and the control threshold for each metric.

The host called each [fold](../../Verified/Examples/Fold.lean) on 131,072 words.  Times are medians per call.  The percentage columns give medians of paired changes, so they can differ from ratios of the displayed times.

| Export | CPU | O3 µs | Runtime µs | Combined µs | Call vs O3 | Call vs runtime | Process vs runtime |
|---|---|---:|---:|---:|---:|---:|---:|
| `words` | 7330U-A | 123.95 | 122.96 | 66.36 | −46.66% | −46.36% | −5.01% |
| `words` | 7330U-B | 122.45 | 122.09 | 65.39 | −46.73% | −46.49% | −5.11% |
| `words` | X925 | 117.69 | 116.32 | 77.19 | −34.42% | −33.67% | −5.45% |
| `words` | A725 | 110.53 | 109.57 | 110.90 | +0.34% | +1.49% | +0.42% |
| `calls` | 7330U-A | 240.42 | 72.26 | 66.96 | −72.17% | −7.16% | −0.54% |
| `calls` | 7330U-B | 237.57 | 71.94 | 66.33 | −72.00% | −7.48% | −0.75% |
| `calls` | X925 | 214.35 | 53.37 | 71.33 | −66.71% | +34.69% | +2.73% |
| `calls` | A725 | 269.60 | 100.47 | 113.18 | −57.95% | +12.88% | +1.51% |

The control thresholds for call time ranged from 0.63% to 0.77%.  Only the 0.34% difference for `words` against O3 on the A725 fell below the threshold in this table.  Across the 48 comparisons with runtime, 13 call times fell, 15 rose, and 20 showed no repeatable change.  The counts give equal weight to all inputs, including unchanged functions and two versions of `fold`.

In `words`, each iteration computes `3 × accumulator + value`.  In `calls`, the multiplication in `5 × value + 1` uses a fresh array element.  Runtime already inlines that helper.  In the combined file, Wasmtime replaced the x86-64 `imul` with `lea` at both sites.  On AArch64 it emitted a shifted addition and a second addition in place of `madd`.  Both AArch64 cores ran the same code.  In the Inline file, which changes only `calls`, the same export took 9% less time than runtime on both Ryzen machines, 34% more on the X925, and 13% more on the A725.

For XOR, Reductions and Folds reduced call time by 16% to 43% against O3.  Their XOR bodies match runtime in Wasm and in all 60 bytes of the compiled function.  Keeping the O3 product loop moves XOR 32 bytes later in each code section.  Compared with runtime, XOR took 11% to 12% less time on Ryzen and up to 2.3% more on the X925.  Those measurements cannot isolate the effect of placement.  The unchanged product loop took 19% to 21% more time than runtime on the A725.  The two timed product inputs both return zero modulo 2⁶⁴.  The proofs quantify over every array within the length bounds.

The [function offsets and hashes](translation-code.csv) refer to the `.text` sections of serialized modules.  Recompiling each file with `LEANEXE_HOST_PARALLEL_COMPILATION=0 build/tools/leanexe-wasmtime-host compile INPUT.wasm IMAGE` reproduced the section hash recorded during the benchmark.  `wasm-tools print` identifies the function index for each export.  `nm -n -S --defined-only` gives the offset and length of `wasm[0]::function[index]`.  Each function hash covers that interval in the section extracted with `objcopy -O binary -j .text`.

## Process time and memory

Each of the 9,216 processes ran one warm-up.  The four runs covered 737,280 timed calls.  With argument placement and startup included, the largest repeatable saving against runtime was 5.45% for Combined `words` on the X925.  The largest increase was 3.58% for Reductions `productArray` on 131,072 words on the A725.  Initialization time increased by 0.69% to 1.25% in 18 comparisons and showed no repeatable change in the other 30.

The separate single-call measurements recorded one allocation for the argument and zero releases.  Process peak resident memory had medians from 18.9 to 47.5 MiB.  Median paired changes against runtime stayed within 0.08%.  Four X925 comparisons showed a repeatable decrease of 4 KiB with a control median of zero.  The Lean bounds apply to the Wasm heap pointer.  Process memory also includes the engine and host.

## Validation, compilation, and proof time

The validation and compilation columns give O3, runtime, and Combined in that order for `fold`.  Each median covers all six orders of the files.  Validation times measure one validation in a batch of 16 in memory.  Compilation times cover a fresh process including serialization.

The last four columns sum wall times for the four example proofs and the runtime proof of three files.  Each example proof includes its O3 input, so two proofs include O3 for `fold`.  The sums exclude the build, emission, support modules, rejection tests, and execution.

| Run | Validation µs | Compile and serialize ms | Proof s | Replay s | Axioms s | Statements s |
|---|---:|---:|---:|---:|---:|---:|
| 7330U-A | 36.36 / 36.64 / 36.67 | 6.70 / 6.54 / 6.53 | 298.4 | 287.5 | 46.4 | 17.8 |
| 7330U-B | 36.71 / 37.05 / 36.61 | 6.55 / 6.45 / 6.47 | 290.5 | 277.4 | 43.4 | 17.1 |
| X925 | 25.12 / 25.26 / 24.76 | 3.85 / 3.80 / 3.84 | 236.2 | 214.5 | 31.6 | 12.3 |
| A725 | 49.95 / 50.00 / 49.71 | 7.24 / 7.19 / 7.21 | 235.5 | 214.4 | 31.7 | 12.2 |

## Other targets

The checker uses Wasm semantics.  For [a counted register loop](registers.md#proofs-and-file-checks), separate AArch64 and x86-64 proofs identify both implementations in the linked executable and establish their results under the entry conditions of each machine.  The [NoCompiler experiment](../nocompiler.md#proposed-package) compares function outputs when both runs finish.  A native checker for general proposals would also need proofs of the loaded bytes, termination, and fault behavior.
