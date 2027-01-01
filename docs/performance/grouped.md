# Grouped Wasm local declarations

With adjacent locals of one type grouped at O2, the median change in execution time across ten inputs ranged from −0.05% to 0.00% on three CPUs.  Wasmtime 44.0.0 generated identical machine code for both encodings [at all five levels](#wasmtime-machine-code) on x86-64 and AArch64.  Across the 319 [registered modules](../../tests/verified/modules.txt), the median reductions at O2 were 9.5% to 11.2% for validation and 0.6% to 0.9% for compilation.

The [grouped writer](../../LeanExe/Encoding/README.md#grouped-locals) represents a run of equal types by its length and type.  [`Grouped.locals_minimal`](../../LeanExe/Encoding/GroupedSize.lean) proves that this encoding uses the fewest bytes for a fixed sequence of numeric types in LeanExe’s grammar.  The comparison includes padded integers and zero counts.  [`Pass.grouped_size`](../../LeanExe/Optimization/File.lean) proves that when a pass produces a standard file, the grouped writer succeeds with the same decoded module and at most as many bytes.

## Execution and setup time

The [execution](grouped-execution.json.gz), [validation](grouped-validate.json.gz), and [compilation](grouped-compile.json.gz) measurements compare grouped O2 with standard O2, O2 with the canonical files, and two copies of the canonical files (O0).  Each trial used twelve pairs in alternating order.  For each [input](baseline.md#time-per-call) or module, the table uses the median percentage change within the 24 pairs from two trials.  The execution column gives the median over ten inputs.  The other two columns give the median over 319 modules.

| CPU | Comparison | Execution | Validation | Compilation |
|---|---|---:|---:|---:|
| Ryzen 3 PRO 7330U | O0 vs. canonical | −0.01% | −0.01% | +0.01% |
| | O2 vs. canonical | +0.25% | −1.23% | −1.23% |
| | Grouped vs. standard O2 | −0.05% | −11.19% | −0.58% |
| Cortex-X925 | O0 vs. canonical | +0.01% | −0.10% | +0.02% |
| | O2 vs. canonical | +0.22% | −1.59% | −1.45% |
| | Grouped vs. standard O2 | 0.00% | −10.28% | −0.84% |
| Cortex-A725 | O0 vs. canonical | 0.00% | 0.00% | 0.00% |
| | O2 vs. canonical | −0.94% | −1.69% | −1.33% |
| | Grouped vs. standard O2 | −0.02% | −9.53% | −0.91% |

The largest execution difference for grouping was +1.00% for sorting 4,096 words on Ryzen.  The two trials gave −0.20% and +1.62%.  With grouping, the change in median peak resident memory of the Wasmtime process ranged from 0 to +152 KiB.  The allocation and free counts matched on every input.

A [second comparison](grouped-references.json.gz) used `make perf-compare OPT=2 GROUP_LOCALS=1` to include the [C and Rust references](references.md) in each round.  Across ten inputs, the median change from standard to grouped O2 was −0.034% on Ryzen, +0.011% on the X925, and +0.004% on the A725.

The execution timer covers a batch of Wasmtime calls after warm-up.  The validation driver times sixteen calls to `wasmtime_module_validate` after one untimed call.  Compilation includes process startup, reading the module, compilation, serialization, and writing the image.  The [benchmark commands](../performance.md#grouped-local-declarations) and the archived records identify the versions, inputs, and run order.  The x86-64 tests used [daf8de6b0](https://github.com/exaspec/leanexe/tree/daf8de6b0787a64d53c2375662dd59b2b7742a0a) and the AArch64 tests [cc6d31499](https://github.com/exaspec/leanexe/tree/cc6d3149911af7c40ed4233ec10289af562350aa).

```sh
uv run tests/performance/report.py --pool docs/performance/grouped-execution.json.gz
uv run tests/performance/report.py --pool --validate docs/performance/grouped-validate.json.gz
uv run tests/performance/report.py --pool --compile docs/performance/grouped-compile.json.gz
```

## File sizes

The [per-module results](grouped.csv) compare each profile with and without `GROUP_LOCALS=1` at [daf8de6b0](https://github.com/exaspec/leanexe/tree/daf8de6b0787a64d53c2375662dd59b2b7742a0a).  Totals include the allocator in each file.  The gzip columns use level 9.

| Profile | Standard | Grouped | Saved | Reduction | Standard gzip | Grouped gzip |
|---|---:|---:|---:|---:|---:|---:|
| O0 | 2,851,264 | 2,343,443 | 507,821 | 17.81% | 1,054,723 | 1,035,112 |
| O1 | 2,788,776 | 2,280,987 | 507,789 | 18.21% | 1,046,767 | 1,027,140 |
| O2 and Os | 2,767,201 | 2,259,409 | 507,792 | 18.35% | 1,046,335 | 1,026,714 |
| O3 | 2,767,333 | 2,259,542 | 507,791 | 18.35% | 1,046,386 | 1,026,769 |

Each of the 1,595 comparisons gave a smaller file both before and after compression.  O2 with grouping saved 591,855 bytes (20.76%) relative to the canonical files.

At O2, the 7,865 function bodies contain 273,665 locals in 20,296 groups.  In these files a declaration takes two bytes for a run of up to 127 locals and three bytes for each of the 101 longer runs.  The declarations account for 506,637 of the 507,792 bytes saved.  Shorter vector counts account for 275 bytes, shorter body lengths for 868, and shorter code section lengths for 12.  The 1,784,543 instruction bytes and all other sections match byte for byte.

Grouping saved 32 bytes per module in `alloc` and `release` together and another 497,572 bytes across 6,653 of the 7,227 remaining functions.  The largest saving was 17,281 bytes in `sgp4box`.  The percentage reduction ranged from 1.74% in `crc` to 39.64% in `sha3`, with a median of 14.21%.

The [Os selector](../../LeanExe/Optimization/corpus.md#size-selection) still compares standard encodings.  A separate comparison of all 3,190 candidates found that the shortest grouped files came from the same recipes with the same ties.  O2 and Os produced identical bytes for each module in both formats.

O3 added 132 bytes to standard O2 and 133 to grouped O2.  The grouped body of Drone’s `predecessor` grew from 124 to 166 bytes, so its length field needed two bytes.  The standard body lengths of 194 and 236 bytes both needed two.

## Wasmtime machine code

The [Wasmtime host](../../hosts/wasmtime-host.c) compiled and serialized both files for every module at every level.  On each architecture, two runs over all 1,595 pairs gave identical `.text` bytes for the two formats.  Only `.wasmtime.addrmap` and `.wasmtime.info` differed.  At O2 the first kept its length and the second shrank by 392 bytes across 40 files on each architecture.  After alignment, 30 serialized images shrank on each architecture, saving 376 bytes in total on x86-64 and 384 on AArch64.

The [per-module measurements](images.csv.gz) use the function sizes in each image’s ELF symbol table.  The table gives totals in bytes across the 319 images.  Application code covers the 7,227 Wasm functions other than `alloc` and `release`.  Host code covers trampolines and Wasmtime built-ins.  The rest of `.text` consists of gaps between symbols and zero padding after the last symbol.  Wasmtime aligned the section to 4 KiB on x86-64 and 64 KiB on AArch64.

| Architecture | Level | Application | Allocator | Host | Outside symbols | Total `.text` |
|---|---|---:|---:|---:|---:|---:|
| x86-64 | O0 | 3,497,238 | 459,679 | 2,076,147 | 717,144 | 6,750,208 |
| x86-64 | O1 | 3,473,012 | 459,679 | 2,076,147 | 712,698 | 6,721,536 |
| x86-64 | O2 and Os | 3,453,087 | 457,127 | 2,076,147 | 706,503 | 6,692,864 |
| x86-64 | O3 | 3,453,109 | 457,127 | 2,076,147 | 706,481 | 6,692,864 |
| AArch64 | O0 | 2,828,840 | 428,736 | 2,004,960 | 16,823,096 | 22,085,632 |
| AArch64 | O1 | 2,809,332 | 428,736 | 2,004,960 | 16,842,604 | 22,085,632 |
| AArch64 | O2 and Os | 2,792,824 | 422,356 | 2,004,960 | 16,865,492 | 22,085,632 |
| AArch64 | O3 | 2,792,828 | 422,356 | 2,004,960 | 16,865,488 | 22,085,632 |

Moving from O0 to O2 reduced application code by 44,151 bytes (1.26%) on x86-64 and 36,016 (1.27%) on AArch64.  O2 shortened 1,370 application functions and lengthened 64 on x86-64.  On AArch64 it shortened 1,016 and lengthened 43.

[O3](../../LeanExe/Optimization/corpus.md#executed-instructions) added 52 bytes to Drone’s standard O2 file while reducing its application code by 72 bytes on x86-64 and 76 on AArch64.  For Histogram, O3 added 80 bytes to the file, 94 to x86-64 code, and 80 to AArch64 code.

The comparison used `LEANEXE_HOST_PARALLEL_COMPILATION=0` and `build/tools/leanexe-wasmtime-host compile INPUT.wasm IMAGE`, then `readelf -SWs IMAGE`.  The symbol ranges were disjoint and contained in `.text`.  The `shorter`, `longer`, and `identical` columns compare application symbols with O0 by function index.  The first two count length changes, and the last counts equal SHA-256 digests.  Wasmtime’s code generation and the measurements are outside the Lean proof.

## Verification

Each of the ten runs checked 319 [file theorems](../../Verified/Memory/Optimized.lean), including 7,865 individual body checks.  The [inventory check](../../tests/verified/OptimizedEntries.lean) matched the transfers to all 18,531 eligible source theorems in 317 modules.  The other two modules, `byhand` and `treecopy`, have the file, equivalence, and general call theorems.  Each run produced 19,488 axiom reports.  Only `propext`, `Classical.choice`, and `Quot.sound` occurred.

In each run the [test suites](../../LeanExe/Optimization/corpus.md#wasmtime-execution) exercised 1,870 of 4,355 application exports.  Wasmtime produced the expected value or trap on all 346,368 calls, including 317 traps.  The host counted 3,948,231 allocations and 1,242,666 frees on normal returns, including argument placement.  The live block counts matched all 298,438 expectations.  Of those calls, 293,131 also met an allocation limit.  Twelve additional GPT sessions allocated and freed 235 blocks.

The [decoder comparison](../../tests/decoder/DecodeTest.lean) used the 257 top-level scripts in the [pinned WebAssembly testsuite](https://github.com/WebAssembly/testsuite/tree/9233a0a8d5920a8d32358ee915a3662ff3385029).  With the scalar decoder, both writers round-tripped all 713 supported valid modules.  Only two shrank, saving twelve bytes in total.  The decoder rejected 679 malformed modules and classified 1,501 valid and 32 malformed inputs as outside its subset.  The [run with SIMD support](../../LeanExe/Encoding/README.md#tests) covered 726 valid modules on the same scripts.

The [in-memory comparison](../../tests/verified/OptimizedBodies.lean) matched each emitted file to the encoding of the module computed from its canonical input.  For standard output, `make opt-corpus` reproduced the [per-module](../../LeanExe/Optimization/corpus.csv) and `bodies.csv` tables from the [previous run](../../LeanExe/Optimization/corpus.md#encoded-size) byte for byte.

### Verification cost

Each `make opt-check` ran on an NVIDIA GB10 with other proof jobs on the machine.  The times include emission, elaboration, and execution.  The Linux control group for each command recorded total CPU time and peak memory.  One run per format and profile gives limited evidence about relative verification costs.

| Profile | Standard elapsed | Grouped elapsed | Standard CPU s | Grouped CPU s | Standard peak GiB | Grouped peak GiB |
|---|---:|---:|---:|---:|---:|---:|
| O0 | 31 min 06 s | 28 min 09 s | 8,837 | 7,553 | 16.33 | 14.75 |
| O1 | 34 min 02 s | 34 min 26 s | 9,289 | 9,460 | 15.02 | 15.40 |
| O2 | 40 min 55 s | 40 min 43 s | 12,677 | 12,371 | 29.52 | 26.67 |
| O3 | 41 min 01 s | 38 min 56 s | 13,151 | 12,970 | 27.96 | 28.58 |
| Os | 40 min 30 s | 41 min 45 s | 12,819 | 13,400 | 27.84 | 26.27 |

### Replay of the file proofs

A separate [measurement of all 3,190 file proofs](replay.csv.gz) at [daf8de6b0](https://github.com/exaspec/leanexe/tree/daf8de6b0787a64d53c2375662dd59b2b7742a0a) used the saved proof sources and Wasm files.  For each file, Lean elaborated the proof under a fresh module name.  [LeanChecker](../../tests/verified/Replay.lean) replayed the declarations in a separate process with the same kernel.  The [axiom walk](../../tests/verified/AllAxioms.lean) checked all the project declarations in that environment and their dependencies.  All three steps passed for every file.  The 194,880 axiom reports matched the original proof inventories.

The archive records SHA-256 digests of the Wasm file, proof source, and proof inventory.  For each step a monotonic clock measured elapsed milliseconds and Linux `wait4` reported CPU time and peak resident memory.  The table gives CPU time in milliseconds and memory in KiB.  On the GB10 the median CPU times per file were 12.68 s for elaboration, 10.98 s for replay, and 9.10 s for the axiom walk.  Standard O3 on `sgp4box` took the most CPU time for both elaboration (457 s) and replay (302 s).  Its peak resident memory was 22.94 GiB during elaboration and 22.66 GiB during replay.

The current [replay command](../verified-manual.md#optimized-wasm) also compares the byte literal with the Wasm file and checks the theorem statements and their proof dependencies.  The [second replay](verification.md) used this command on all six profiles with both encodings.

## Reproduction

The [comparison commands](../performance.md#grouped-local-declarations) use a checked build with Lean 4.36.0 and wasm-tools 1.251.0.  `make opt-replay OPT=2` and `make opt-replay OPT=2 GROUP_LOCALS=1` check the saved O2 proofs after both runs.  Each profile uses the same canonical output paths.  The runs used `LC_ALL=en_US.UTF-8`, which determines the order of the GPT session files.  For each of `OPT=2`, `3`, `s`, `0`, and `1`, the two `opt-check` runs and `grouped-report` ran in sequence.  The [per-module table](grouped.csv) combines the five `comparison.csv` files in O0, O1, O2, O3, Os order with one header.
