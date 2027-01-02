# Verification of the optimized Wasm corpus

Lean checked the exact bytes of all 319 registered modules on AArch64 and x86-64 across six profiles and two encodings of local declarations.  The builds agreed byte for byte on the Wasm files, generated proof sources, proof inventories, and execution records.  For each of the 3,828 outputs, the [file table](kernel.csv.gz) gives the axiom report count and SHA-256 digests of the Wasm file, proof source, and inventory.

## Proof checks

Each [file proof](../../Verified/Memory/Optimized.lean) combines the correctness theorem for the selected recipe with the decoding theorem for the selected encoding.  For each combination the kernel checked three general theorems per file and 18,531 named transfers from 317 modules.  The [runtime report](runtime.md#proofs-of-the-output) describes the composition and the [separate imports](masters.md) supply additional specifications and initial memory proofs.

On AArch64, `make opt-replay` checked all 3,828 file proofs at [cc6d31499](https://github.com/exaspec/leanexe/tree/cc6d3149911af7c40ed4233ec10289af562350aa) and again at [5a6d08830](https://github.com/exaspec/leanexe/tree/5a6d08830f7c289da80c0960721ed1d2d3c8f8a6).  Each replay matched 233,856 axiom reports to the inventories, including 222,372 transfers across the twelve combinations.  The second run reproduced all three digests and both audit counts in each row of the file table.  The 3,190 files in the [earlier replay](grouped.md#replay-of-the-file-proofs) also matched on all three digests.  The x86-64 replay of both runtime encodings matched AArch64 on all 638 file digests, transfer counts, and dependency counts.

The [replay driver](../../tools/optimized.mjs) elaborates each proof under a fresh name.  LeanChecker rechecks the declarations in another process with the same kernel.  The [statement check](../../tests/verified/OptimizedEntries.lean) compares the byte literal, theorem types, and proof dependencies with the file and the source declarations.  The [axiom audit](../../tests/verified/AllAxioms.lean) walks all project declarations in that environment and their dependencies.  The table records their respective counts in `declarations` and `visited`.  These counts agreed for all 1,914 pairs of standard and grouped files.  Every audit found only `propext`, `Classical.choice`, and `Quot.sound`.

## Repository check

[`make verification-record`](../../tests/verified/record.py) ran `make check` and replayed the checked build on the GB10.  Each run used a clean checkout with a populated build cache.  The second build added one module, [`TestSupport.TranslationTrials`](../../tests/TestSupport/TranslationTrials.lean).  The separate [trial command](trials.md#proofs-and-cases) applies its batch theorems to the seven external files.  The times cover the build, repository tests, and kernel replay.

| Revision | Modules replayed | Project declarations | Constants reached | Elapsed seconds | Peak memory GiB |
|---|---:|---:|---:|---:|---:|
| [5a6d08830](https://github.com/exaspec/leanexe/tree/5a6d08830f7c289da80c0960721ed1d2d3c8f8a6) | 4,935 | 538,250 | 624,030 | 15,806 | 51.49 |
| [a3727c0c2](https://github.com/exaspec/leanexe/tree/a3727c0c2bb480915d7dad5fe2a16eb37b6dfcd6) | 4,936 | 538,289 | 624,069 | 14,482 | 65.71 |

Both axiom audits found only the three permitted axioms.  The build logs include a separate report for the Talos example [`CodeLib.IEEE64.arithmetic_examples`](https://github.com/jsmorph/talos/blob/2425580bde9971fd45c7c1a19edfdcc7f22bc701/codelib/CodeLib/IEEE64/Operations.lean#L631).  That example uses `native_decide`.  No audited project declaration depends on it.

The earlier [5,030-module replay](https://github.com/exaspec/leanexe/tree/d85b873584f340167cd8bdbf500fb7ea055d53a5) included 102 modules outside the default build.  At `5a6d08830` the build included seven new support modules for the [external file proofs](translation.md).  A separate checked build and replay of the 102 modules brought that revision’s total to 5,037.  The [focused audits](standalone.csv) list the modules and declaration counts for 61 invocations of `make axioms-modules`.  Some standalone tests define the same names and need separate imports.  All 61 audits passed.

Both runs in the table reproduced the 319 canonical files and the shared case list from [the baseline](../../LeanExe/Optimization/corpus.md) byte for byte.  Wasmtime and the native executables each passed 336,854 shared cases on 1,775 exports.  The aligned native check passed 1,024 shared cases on 28 exports of five modules.  A separate case list covers `euler`, the sixth aligned module.  The optimized file checks cover the 318 modules of the [canonical file suite](../../tests/verified/numerics.txt) and the hand-written module `byhand`.

The file hashes changed for all 325 native executables.  In each ELF file, only two temporary CompCert object names differed in the string table outside the loadable segments.  The generated C, glue code, object files, and loaded bytes matched.

## FFT and SIMD checks

After the [SIMD extension](fft-simd.md#file-proofs), `make verification-record WORKERS=8` at [5f4ff899e](https://github.com/exaspec/leanexe/tree/5f4ff899e1a9de2b589a61ce6f3aec7648596d3b) took 22,985 seconds on the GB10 while the optimized corpus checks ran in a separate checkout.  Lean replayed 5,140 modules, including the 102 standalone modules.  These passed all 61 [focused axiom audits](fft-standalone.csv).  Five groups reached more declarations than in the [earlier audit](standalone.csv).  The repository axiom audit reached 629,566 constants from 543,682 project declarations and found only the three permitted axioms.  The [FFT file checks](fft.md#file-checking-time) replay the proofs of the emitted bytes separately.

All 319 canonical Wasm files and all 4,355 export coverage records matched `5a6d08830`.  The same 336,854 shared cases passed on Wasmtime and native AArch64.  The aligned suite passed 1,024 shared cases and 3,096 separate calls to `euler`.  The 325 native executables differed from the earlier files in 3,648 bytes, all in temporary CompCert object names outside loadable segments.  All 1,950 accompanying files matched, including the generated C and the object code.

At [6b7ef3653](https://github.com/exaspec/leanexe/tree/6b7ef365379dedcbd0f3bf2628ded5b41ae4bd67) the GB10 checked and replayed all 3,828 outputs.  Each Wasm file, generated proof source, and inventory matched its digest in the [file table](kernel.csv.gz).  `make opt-check` and `make opt-replay` each produced 233,856 axiom reports across the twelve combinations.  Every name matched its inventory, and all reports used only the three permitted axioms.

The [audit counts after the SIMD changes](fft-audits.csv) give one row per module.  Each module had identical counts across all twelve combinations.  Compared with the earlier file table, each walk covered 101 to 168 more project declarations and reached 139 to 218 more constants.  The [elapsed times](fft-times.csv) cover each command separately.  Replay overlapped the execution tests, and some commands shared the machine with the repository check.

The [direct x86-64 proof](../direct-x86.md#supported-wasm-and-verification-scope) derives the scalar restriction from successful compilation.  The x86 sources in [60fc33823](https://github.com/exaspec/leanexe/tree/60fc338233f2f52accb0c8c9d907ba3703131f4b) passed `make x86-check`, including all 37 axiom audits.  A separate kernel replay covered the 28 changed modules, the compiler theorem, its statement, and the library root.  In `make mem-x86`, all 26 axiom reports named only permitted axioms.  Lean checked the [packed Wasm file](../../tests/memory/Closed.lean).  The [native execution test](../../Verified/Memory/README.md) compiled the loop to x86-64, linked it, and checked that 4,096 iterations returned 436,865.

On a Ryzen 3 PRO 7330U, the per-module `opt-check` and `opt-replay` targets covered `fft` and `fftbridge` in both encodings across all six profiles.  All 24 Wasm files, proof sources, and inventories matched the [file table](kernel.csv.gz).  For each combination, all 230 calls across five exports passed the result and allocation checks.  Replay checked 198 named transfers and six general theorems per combination.  The counts of declarations and dependencies matched the GB10 for all 24 files.

## Checks at 9b119547b

On the GB10, `make verification-record WORKERS=8` at [9b119547b](https://github.com/exaspec/leanexe/tree/9b119547b698bc7b538e7fbcd5b955aa090db6b8) took 22,340 seconds while the Wasm checks ran in another checkout.  Lean replayed all 5,197 modules of the checked build, including 57 additions since [the FFT run](#fft-and-simd-checks).  The main axiom audit covered 4,692 modules and reached 631,621 constants from 545,732 project declarations.  The [197 additional audits](standalone-perf2.csv) covered the remaining 505 modules.  All audits found only `propext`, `Classical.choice`, and `Quot.sound`.  The table gives the `AUDIT_MODULES` argument of each `make axioms-modules` command and the two counts for that invocation.  The imports overlap.

All 319 canonical Wasm files, the shared case list, and all 4,355 export coverage records matched `5f4ff899e`.  Wasmtime and native AArch64 each passed 336,854 shared cases.  The aligned executables passed 1,024 shared cases.  The 325 native executables differed from their predecessors in 3,649 bytes, all in temporary CompCert object names outside the loadable segments.  The 1,950 accompanying files matched.

### Optimized Wasm files

On the GB10, `make opt-check` and `make opt-replay` each matched 233,856 proof reports to their inventories, including 222,372 named transfers.  For all 3,828 files, the three digests in the [file table](kernel.csv.gz) and the [counts from the axiom walks](fft-audits.csv) matched.  The [command times](perf2-times.csv) totaled 18,144 seconds for the initial checks and 21,567 for replay.  The number of concurrent jobs varied, and other proof checks shared the machine.

Across the twelve combinations, Wasmtime passed 4,156,416 cases, including 3,804 expected traps, and 3,581,256 live block checks.  The standard encodings of O0, O1, O2, O3, and Os each matched all 1,604 archived checksums for that profile.  Repeating the measurements at those five levels reproduced the published [corpus report](../../LeanExe/Optimization/corpus.csv) and [heap and instruction counts](counts.csv) byte for byte.

A separate parser compared all 47,190 pairs of function bodies from the two local encodings across the six profiles.  Expanding the local declarations gave identical types in order.  All 10,812,795 instruction bytes matched.  The [runtime profile](runtime.md#corpus) changed the same 23 exports in 17 modules relative to O3.

For each runtime encoding, the [separate imports](masters.md#reproduction) supplied 637 additional specifications.  Lean also checked the exact initial heap bounds for all 319 registered modules and for Fma, Uscale, and Kalman.

On a Ryzen 3 PRO 7330U, the per-module `opt-check` and `opt-replay` targets covered the 20 modules in the [batch table](batches.csv) plus `fft`, `fftbridge`, `liblinalgchannel32`, `signed`, and `wgsl`.  The digests of all 300 Wasm files and their proof sources and inventories matched the [file table](kernel.csv.gz).  For each profile and encoding, Lean checked 1,003 theorems, including 928 named transfers, and Wasmtime ran 15,018 cases on 193 exports with one expected trap and 6,979 allocation checks.  The [375 supplementary cases](#execution-checks) reproduced all twelve archived reports.  Lean checked and replayed the [38 batch proofs](batches.md#proof) for each runtime encoding.

### Files read during elaboration

The [shared file reader](../../LeanExe/FileNat/Bytes.lean) combines adjacent digits, starting in base 256 and squaring the base at each round.  [`natOfBytesPaired_eq`](../../LeanExe/FileNat.lean) proves equality with the original little-endian conversion.  The length distinguishes files that differ only by trailing zeros.

The [file inventory](file-inputs.csv) covers 141 uses of `file_nat%` in 84 Lean sources.  The [ESP32-C3 suffix proof](../../tests/baremetal/Esp32Tail.lean) checks the final 240 bytes of each of two images, giving 142 comparisons in all.  A separate program assembled each number from the file in groups of eight bytes.  Every number and length matched the declarations in the corresponding compiled Lean module.  A declaration that stores both values appears in both the `numeral` and `length` columns.  The 128 distinct files, identified by host architecture and path, totaled 4,394,890 bytes.

Tests on the AArch64 division image, ESP32-C3 firmware, and the [AArch64 register loop](registers.md#proofs-and-file-checks) each detected an appended zero, reversed bytes, and a changed final byte.

The [x86-64 replay](../direct-x86.md#kernel-replay) covered the file reader, ELF parser, and all 963 modules of the back end.  The revised proof derives the text length from the ELF section and checks consecutive groups of instructions.  The 231,517 instruction bytes of the binary64 sum object stayed unchanged.

### Emulator and hardware coverage

The AArch64 model agreed with QEMU on 11,800 cases.  The [Cortex-M7](../m7-bare-metal.md#validating-the-model-against-the-processor) tests with seeds 1 and 20261107 each checked 7,869 cases of 39 instruction forms and 330 division cases, including division path lengths.  The RV32 tests covered 7,068 instruction cases and 101,589 code generator cases.  The [battery management system](../rv32-bare-metal.md#the-images-on-qemus-sifive_e) matched all 261 Lean answers in 33 scenarios under QEMU.  Four further scenarios require board resets.  A proof of the complete RV32 image for this program remains open.

No boards were connected for this run.  The seven M7 timing estimates use new traces with the earlier calibration.  The physical M7 instruction comparison, cycle-counter measurements, UART diagnostics, and [ESP32-C3](../rv32-bare-metal.md#the-esp32-c3-board) serial tests remain untested on this revision.

## Execution checks

For O0, O1, O2, O3, and Os with standard local declarations, the second AArch64 run reproduced the [original corpus](../../LeanExe/Optimization/corpus.md).  All 1,595 Wasm files, their Lean proof sources and inventories, the shared case list, and the execution and counter records matched the SHA-256 digests archived for [`mem`](https://github.com/exaspec/leanexe/tree/dacf4ea8c2cc0228a8a2387bb2d4d2caaff872a2).

All 48 [Wasmtime runs](runtime.md#corpus) matched the expected results.  Each run had 346,368 calls with 317 expected traps.  The 346,051 normal returns used 3,948,231 allocations and 1,242,666 frees, including argument placement.  All 298,438 live block checks passed.  Twelve GPT sessions per run used another 235 allocations and 235 frees.

Both timed inputs for the [word product](references.md) give zero modulo 2⁶⁴.  The [supplementary cases](edges.tar.gz) use arrays of odd words so every product is odd.  They also vary the position of the highest nonzero digit and the number and lengths of exact cover options.  Each host matched all 375 expected results and allocation counts for every profile and encoding.  The counters recorded one allocation and no frees per call.

| Export | Modules | Cases per module |
|---|---:|---:|
| `significant` | 4 | 79 |
| `nodeCount` | 1 | 17 |
| `productArray` | 2 | 21 |

## Cost of verification

The [command records](verification.csv) give the revision, elapsed seconds, CPU microseconds, and peak memory and swap in bytes.  Each row covers a separate Linux control group.  The `opt-check` times include emission, proof checking, and execution.  The `opt-replay` times cover elaboration, kernel replay, and the statement and axiom checks.  Other builds ran concurrently, and the number of workers varied.

CPU hours include all processes in the control groups for that row.  Each peak is the largest value recorded for one command.  The second AArch64 run used `5a6d08830` for all 24 commands.

| Run | Command | Runs | CPU hours | Peak memory GiB | Peak swap GiB |
|---|---|---:|---:|---:|---:|
| AArch64 | `opt-check` | 12 | 39.37 | 29.52 | 0.00 |
| AArch64 | `opt-replay` | 12 | 66.80 | 38.22 | 0.00 |
| x86-64 | `opt-check` | 12 | 55.15 | 23.78 | 12.09 |
| x86-64 | `opt-replay` | 2 | 17.79 | 25.51 | 12.42 |
| AArch64, second | `opt-check` | 12 | 38.83 | 42.48 | 0.00 |
| AArch64, second | `opt-replay` | 12 | 67.65 | 49.26 | 0.00 |

## Reproduction

After [a checked build](../verified-manual.md#the-full-check), these commands check both runtime encodings.  The other settings are `OPT=0`, `OPT=1`, `OPT=2`, `OPT=3`, and `OPT=s`.  Each run writes to the same canonical input paths.

```sh
make opt-check OPT=runtime
make opt-check OPT=runtime GROUP_LOCALS=1
make grouped-report OPT=runtime
make opt-replay OPT=runtime
make opt-replay OPT=runtime GROUP_LOCALS=1
```

The [O3 checksums](o3.sha256.gz) come from [the original run](https://github.com/exaspec/leanexe/tree/dacf4ea8c2cc0228a8a2387bb2d4d2caaff872a2).  They cover 319 canonical files, the shared case list, four files per O3 module (Wasm, proof source, emission record, and inventory), and eight reports and counter files.  A repeat of `make opt-check OPT=3` on the GB10 matched all 1,604 digests.

The [GPT session test](../../tests/gpt/sessions.sh) hashes the input checksums in the order Bash expands the filenames.  `en_US.UTF-8` reproduced the archived order.  With `C.UTF-8`, `layerNorm.txt` precedes `layerNormRows.txt`, and the two `softmax` filenames also change order.  The two runs gave the same counts for all 12 sessions.

```sh
make opt-check OPT=3 LC_ALL=en_US.UTF-8
gzip -dc docs/performance/o3.sha256.gz >build/optimized/o3.sha256
sha256sum --check --strict --quiet build/optimized/o3.sha256
```

The supplementary archive contains the Lean generator, case lines, and twelve execution reports.  These commands repeat the cases for the standard runtime encoding and compare the results.

```sh
tar --keep-old-files -xzf docs/performance/edges.tar.gz
lake env tests/verified/checked-env.sh lean -j1 --run tmp/perf/edges/Boundary.lean >tmp/perf/edges/recomputed.txt
cmp tmp/perf/edges/cases.txt tmp/perf/edges/recomputed.txt
uv run tests/verified/cases.py --wasm-dir build/optimized/Oruntime --precompile --counters --report tmp/perf/edges/new.json <tmp/perf/edges/cases.txt
cmp tmp/perf/edges/standard-Oruntime.json tmp/perf/edges/new.json
```
