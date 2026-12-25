# Verified Wasm corpus

O2 reduced the combined size of the 319 [registered modules](../../tests/verified/modules.txt) from 2,851,264 to 2,767,201 bytes.  All 319 files shrank.  Every file passed kernel verification, and Wasmtime produced the expected result or trap on all 346,368 calls.

The [checked build](../../docs/verified-manual.md#optimized-wasm) uses `make build` followed by `make opt-check OPT=2`.  [The verification code](https://github.com/exaspec/leanexe/commit/dacf4ea8c2cc0228a8a2387bb2d4d2caaff872a2) includes the source inventory that ran separately during the first successful O2 run.

## Encoded size

The totals count each file once, including its copy of the allocator.  The [in-memory check](../../tests/verified/OptimizedBodies.lean) decoded each canonical file, ran the profile on the module, and compared the assembled bytes with the emitted file.

| Profile | Bytes | Saved | Reduction | Smaller files | Unchanged files | Larger files |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Canonical | 2,851,264 | | | | | |
| O2 | 2,767,201 | 84,063 | 2.948% | 319 | 0 | 0 |

O2 saved 50 bytes per module in the two functions exported as `alloc` and `release`, or 15,950 bytes across the corpus.  The remaining 7,227 function bodies shrank from 2,045,481 to 1,977,371 bytes in total.  Of these, 5,280 became shorter and nine changed at constant length.  O2 reduced code outside the two allocator functions in 309 modules.

Body sizes include the local declarations, final `end`, and encoded body length.  The code sections of `libfouriercoeff`, `ks`, and `sha3` each fell below 16,384 bytes, saving another byte in each section's length field.  The largest reduction was 4,933 bytes in `libpoissonlearned` (82,892 to 77,959).  The largest percentage reduction was 7.033% in `atcTerminal` (12,512 to 11,632).

## Kernel proofs

For each file, [the generator](../../Verified/Memory/Optimized.lean) proves that the output module is equivalent to the registered source, encodes to the literal file, and is the result of decoding it.  It also reports equivalence separately and transfers any source `Wasm.Runs` proof to the decoded file with the same postcondition.  These three results per file account for 957 axiom reports.

The [equivalence](Bodies.lean) preserves metadata and function frames and relates executions at every function index, fuel, store, argument list, and host environment.  The [result relation](Simulation.lean) allows different diagnostic strings when both results are invalid.  Proofs of intermediate access alignment, native code generation, and machine images lie outside this comparison.

An [independent scan](../../tests/verified/OptimizedEntries.lean) matched the audited names to 18,531 theorems in the defining imports of 317 modules.  It counts theorems without universe parameters whose conclusions use a supported specification and name the source module directly.  The defining imports for `byhand` and `treecopy` had no such theorem.  Both passed the three file checks and their execution tests.

| Named transfer | Count |
| --- | ---: |
| Reflected `implements` | 7,068 |
| Reflected `trapFree` | 7,068 |
| Reflected `pure` | 4,296 |
| Other implementation, call, and function specifications | 99 |
| Total | 18,531 |

The audit accepted all 19,488 reports with only `propext`, `Classical.choice`, and `Quot.sound`.

## Wasmtime execution

The shared suite reached 316 modules.  The separate suites added three modules and seven more exports of `sums`.  Together the suites directly exercised 1,870 of 4,355 application exports, excluding `alloc` and `release`.  The proof of equivalence also covers functions with no direct test.

| Suite | Exports | Calls | Expected traps | Allocations | Frees |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Shared cases](../../tests/verified/cases.py) | 1,775 | 336,854 | 317 | 3,923,274 | 1,230,986 |
| [Sums, Shape cases](../../tests/TestSupport/Native/ModuleCases.lean) | 7 | 226 | 0 | 12 | 0 |
| [Euler](../../tests/TestSupport/Native/ModuleCases.lean) | 36 | 3,096 | 0 | 512 | 128 |
| [GPT](../../tests/gpt/Cases.lean) | 47 | 2,733 | 0 | 17,334 | 7,912 |
| [Line rating](../../tests/linerating/linerating.py) | 5 | 3,459 | 0 | 7,099 | 3,640 |
| Total | 1,870 | 346,368 | 317 | 3,948,231 | 1,242,666 |

The [host](../../hosts/wasmtime-host.c) reads `allocCount` and `freeCount` after a normal return.  The counts include argument placement and stop before the host discards the instance, which can still hold inputs and results.  The 317 traps have no counter readings.  The shared suite checked 298,438 explicit allocation expectations.  The [12 GPT sessions](../../tests/gpt/sessions.sh) kept instances across calls and freed all 235 blocks they allocated.  The table excludes those sessions and the 1,039 host-only line-rating scans.
