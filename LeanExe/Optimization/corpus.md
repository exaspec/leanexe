# Verified Wasm corpus

All 1,595 files from the five profiles of the 319 [registered modules](../../tests/verified/modules.txt) passed kernel verification.  Wasmtime produced the expected result or trap on all 1,731,840 calls.  O0 reproduced the canonical files byte for byte.  O2 and Os reduced their combined size from 2,851,264 to 2,767,201 bytes.  O3 used 132 more bytes than O2.

The [per-module results](corpus.csv) give the byte lengths of the original and each output, the Os recipe, and the proof and execution counts common to all five profiles.  All 319 canonical file hashes and all 1,775 shared case digests matched the verification record for [the base revision](https://github.com/exaspec/leanexe/commit/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34).

## Encoded size

The totals count each file once, including its copy of the allocator.  Size changes are relative to the canonical files.  The [in-memory check](../../tests/verified/OptimizedBodies.lean) decodes each canonical file, runs the profile on the module, and compares the assembled bytes with the emitted file.

| Profile | Bytes | Saved | Reduction | Smaller files | Unchanged files | Larger files |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| O0 | 2,851,264 | 0 | 0% | 0 | 319 | 0 |
| O1 | 2,788,776 | 62,488 | 2.192% | 319 | 0 | 0 |
| O2 | 2,767,201 | 84,063 | 2.948% | 319 | 0 | 0 |
| O3 | 2,767,333 | 83,931 | 2.944% | 319 | 0 | 0 |
| Os | 2,767,201 | 84,063 | 2.948% | 319 | 0 | 0 |

The two functions exported as `alloc` and `release` accounted for 390,775 bytes of the canonical files.  The remaining 7,227 function bodies accounted for 2,045,481 bytes.  O1 through O3 and Os reduced code outside the allocator in 309 modules.

| Profile | Bytes saved in `alloc` and `release` | Bytes saved in other bodies | Bytes saved in section lengths | Other bodies changed |
| --- | ---: | ---: | ---: | ---: |
| O1 | 10,208 | 52,278 | 2 | 5,253 |
| O2 and Os | 15,950 | 68,110 | 3 | 5,289 |
| O3 | 15,950 | 67,978 | 3 | 5,290 |

Body sizes include the local declarations, final `end`, and encoded body length.  The code sections of `libfouriercoeff` and `sha3` fell below 16,384 bytes at O1, saving a byte in each section's length field.  At O2, O3, and Os the code section of `ks` also crossed that threshold.

O2 saved another 21,575 bytes over O1.  Of those, 5,742 came from the allocator, 18 bytes per module.  In 150 modules O2 saved more than those 18 bytes.  Relative to the canonical files, O2's largest reduction was 4,933 bytes in `libpoissonlearned` (82,892 to 77,959).  The largest percentage reduction was 7.033% in `atcTerminal` (12,512 to 11,632).

### Size selection

Os selected `reuse` for every module and reproduced every O2 file byte for byte.  The choice was unique only for `randomHistogram`.  For `drone`, `alias` tied with `reuse`.  The other 317 modules had three shortest recipes, `reuse`, `alias`, and `aggressive`.  The [selector](Select.lean) keeps the input on a tie and otherwise favors the later recipe in [the list of alternatives](Profile.lean).

For an independent comparison, I ran each `Recipe.pass` on each decoded input and counted the bytes returned by `Wasm.Encoding.encode`.  All nine alternatives succeeded on all 319 modules.  The table gives the total for each recipe across the corpus.  Os compares sizes separately for each module.

| Recipe | Bytes | Rewrites |
| --- | ---: | --- |
| `compact` | 2,788,933 | Constants, branches, tests, and locals |
| `localRules` | 2,788,776 | `compact` plus shifts for powers of two |
| `bounds` | 2,776,300 | `localRules` plus bounds elimination and local forwarding |
| `loops` | 2,774,532 | `bounds` plus loop-invariant motion |
| `ranges` | 2,771,720 | `loops` plus array and integer range analysis |
| `reuse` | 2,767,201 | `ranges` plus [read reuse in arrays and the free list](Reuse.lean) |
| `alias` | 2,767,281 | `reuse` plus a guarded loop and interval folding |
| `specialized` | 2,771,772 | `ranges` plus direct call specialization |
| `aggressive` | 2,767,333 | `alias` plus direct call specialization |

Each Os file proof checks the selected recipe against the literal bytes.  Separately, `Level.sizeMinimum` proves that a successful run of the selector gives a minimum among the input and all successfully measured alternatives.  The independent comparison found the same minimum and the same bytes for all 319 inputs.

### Executed instructions

On [116 reference terrains](../../tests/drone/corpus.txt), O2 eliminated one in three loads in Drone's `floorAt`.  Each run allocated and freed 3,323 blocks.  O3 reproduced 317 O2 files byte for byte.  It added 52 bytes to `drone` and 80 to `randomHistogram`.

| Instructions executed | O0 and O1 | O2 and Os | O3 |
| --- | ---: | ---: | ---: |
| Drone, `i64.load` in `floorAt` | 18,806,130 | 12,537,420 | 12,537,420 |
| Drone, `i64.load` in `validHeights` | 7,236 | 3,676 | 3,676 |
| Drone, `i64.load` in `release` | 33,255 | 29,933 | 29,933 |
| Drone, calls to `altitude` | 11,674,740 | 11,674,740 | 6,150 |
| Drone, calls to `speed` | 11,674,740 | 11,674,740 | 0 |
| Histogram, `i64.load` in `histogram` on 2,048 elements | 4,097 | 4,097 | 2,050 |

O3 specialized the four calls to `altitude` and `speed` in `predecessor` and the call to `speed` in `output`.  The remaining call to `altitude` is in `output`.  Histogram checks that the header is unchanged and [disjoint from the output buckets](Alias.lean) before it reuses the saved length in the loop.  The extra check raised the load count from one to two on an empty input.  Every profile executed three loads on one element.

The measurements used temporary copies in Node 24.13.0.  As in the [load counter](../../tests/memory/load-meter.mjs), added Wasm globals counted executions of the selected instructions.  Load counts exclude callees.  Each Drone instance ran `compute` on all 116 terrains, releasing the input and output after each call.  The Histogram inputs used [the alias test's word sequence](../../tests/memory/aliases.mjs) with disjoint input and output arrays.  Original and instrumented instances agreed on results, allocation and free counts, and final memory.  The kernel and Wasmtime tests used the unmodified files.

## Kernel proofs

For each file, [the generator](../../Verified/Memory/Optimized.lean) proves that the output module is equivalent to the registered source, encodes to the literal file, and is the result of decoding it.  It checks the encodings of 7,865 function bodies in separate kernel proofs per profile.  It also reports equivalence separately and transfers any source `Wasm.Runs` proof to the decoded file with the same postcondition.  These three results per file account for 957 axiom reports per profile.

The [equivalence](Bodies.lean) preserves metadata and function frames and relates executions at every function index, fuel, store, argument list, and host environment.  The [result relation](Simulation.lean) allows different diagnostic strings when both results are invalid.  Proofs of intermediate access alignment, native code generation, and machine images lie outside this comparison.

An [independent scan](../../tests/verified/OptimizedEntries.lean) matched the audited names to 18,531 theorems in the defining imports of 317 modules.  It counts theorems without universe parameters whose conclusions use a supported specification and name the source module directly.  The defining imports for `byhand` and `treecopy` had no such theorem.  Both passed the three file checks and their execution tests.

| Named transfer | Count |
| --- | ---: |
| Reflected `implements` | 7,068 |
| Reflected `trapFree` | 7,068 |
| Reflected `pure` | 4,296 |
| Other implementation, call, and function specifications | 99 |
| Total | 18,531 |

The audit accepted 19,488 reports per profile, 97,440 across the five runs, with only `propext`, `Classical.choice`, and `Quot.sound`.

## Wasmtime execution

The shared suite reached 316 modules.  The separate suites added three modules and seven more exports of `sums`.  Together the suites directly exercised 1,870 of 4,355 application exports, excluding `alloc` and `release`.  The proof of equivalence also covers functions with no direct test.  The counts below apply to each profile.  All profiles agreed on the case inputs, expected results, and ordered pairs of allocation and free counts for each export.

| Suite | Exports | Calls | Expected traps | Allocations | Frees |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Shared cases](../../tests/verified/cases.py) | 1,775 | 336,854 | 317 | 3,923,274 | 1,230,986 |
| [Sums, Shape cases](../../tests/TestSupport/Native/ModuleCases.lean) | 7 | 226 | 0 | 12 | 0 |
| [Euler](../../tests/TestSupport/Native/ModuleCases.lean) | 36 | 3,096 | 0 | 512 | 128 |
| [GPT](../../tests/gpt/Cases.lean) | 47 | 2,733 | 0 | 17,334 | 7,912 |
| [Line rating](../../tests/linerating/linerating.py) | 5 | 3,459 | 0 | 7,099 | 3,640 |
| Total | 1,870 | 346,368 | 317 | 3,948,231 | 1,242,666 |

The [host](../../hosts/wasmtime-host.c) reads `allocCount` and `freeCount` after a normal return.  The counts include argument placement and stop before the host discards the instance, which can still hold inputs and results.  The 317 traps have no counter readings.  The shared suite checked the number of live blocks on 298,438 calls.  Of these, 293,131 also had an upper bound on allocations.  The [12 GPT sessions](../../tests/gpt/sessions.sh) kept instances across calls and freed all 235 blocks they allocated.  The table excludes those sessions and the 1,039 host-only line-rating scans.

The instruction rewrites preserved the baseline allocation counts.  For example, the 26 calls to `libpoissonlearned.learnedPoisson` accounted for 369,277 allocations and 369,199 frees at every level, including O2 with its 4,933-byte reduction.

## Verification cost

In an isolated `make verify-opt-euler OPT=2` run, checking the encoding in one kernel reduction used 30.8 GiB at peak and 165 CPU seconds.  [Checking each function separately](../../Verified/Memory/journal.md#corpus-verification) reduced the peak to 2.2 GiB and the CPU time to 93 seconds.  Both runs used the same file and produced the same 163 axiom reports.

Each `opt-check` ran up to seven jobs at a time on an AArch64 Linux host with 19 CPUs online and 122 GiB of memory.  The repository's full check ran concurrently in a separate checkout.  Each row covers emission, proof checking, the source inventory, and execution.  The control group for each Make invocation recorded peak memory, CPU time, and zero swap use.

| Profile | Elapsed | CPU seconds | Peak memory |
| --- | ---: | ---: | ---: |
| O0 | 28 min 54 s | 7,594 | 15.2 GiB |
| O1 | 32 min 17 s | 8,957 | 15.4 GiB |
| O2 | 41 min 9 s | 12,674 | 28.3 GiB |
| O3 | 44 min 39 s | 15,193 | 30.2 GiB |
| Os | 44 min 19 s | 14,308 | 27.0 GiB |

## Independent checks

On AArch64, [the repository check](../../docs/verified-manual.md#the-full-check) passed at [the verified revision](https://github.com/exaspec/leanexe/commit/dacf4ea8c2cc0228a8a2387bb2d4d2caaff872a2).  The axiom audit reached 623,490 constants from 537,739 project declarations and found only `propext`, `Classical.choice`, and `Quot.sound`.  LeanChecker replayed 5,024 built project modules, including all 4,974 from the base revision.  The kernel checked the generated file proofs separately during each `opt-check` run.

On x86-64 Linux, [a second checked build](https://github.com/exaspec/leanexe/commit/1b243e69e7b6231313da01d3071f449b6ff031b2) reproduced all 319 canonical files and the shared case list.  The SHA-256 digests matched across architectures for all 1,284 O2 outputs, including the Wasm files, Lean proof inputs, theorem inventories, and Wasmtime reports.  The x86-64 run took 86 min 16 s with three workers and used up to 21.0 GiB of memory and 5.6 GiB of swap.

## Reproduction

The [verification code](https://github.com/exaspec/leanexe/commit/dacf4ea8c2cc0228a8a2387bb2d4d2caaff872a2) used Lean 4.36.0 and wasm-tools 1.251.0.  The O2 row records a repeat from an empty output directory with the source inventory included in the [check](../../docs/verified-manual.md#optimized-wasm).  The files, generated proofs, and execution records matched the first successful O2 run byte for byte.  Each invocation below runs from the repository root.  The profiles share the canonical files and case generators.

```sh
make build
make -j7 opt-check OPT=2
make -j7 opt-check OPT=3
make -j7 opt-check OPT=s
make -j7 opt-check OPT=0
make -j7 opt-check OPT=1
make opt-corpus
```

`make opt-corpus` writes `build/optimized/corpus.csv` and `build/optimized/bodies.csv`.  The second file gives the allocator and other body sizes for each module and profile.  The [comparison](../../tests/verified/optimized_report.py) checks every binary digest and matches the proof names, case records, and counter sequences against O0.
