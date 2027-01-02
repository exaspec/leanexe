# Heap use and Wasm instruction counts

A single call to `linear32` with a 768 × 768 matrix used 4,737,248 bytes of live blocks.  The inputs occupied 4,731,048 of those bytes before the call.  The output accounted for the remaining 6,200 bytes, which is also the [proved bound](../../tests/performance/Bounds.lean) on heap growth for that width.  For each of the [ten inputs](baseline.md#time-per-call), the storage measurements agreed across all five optimization levels and both local declaration formats.

## Storage in bytes

The [allocator](../../LeanExe/Pipeline/Runtime.lean) keeps a 48-byte header on each block.  Live bytes include the header and the full payload capacity.  The peak includes any overlap of the old and new blocks when an array grows.  Live bytes at return include the inputs and result.  Growth measures the change in the allocator's `top` from call entry to return.  Reusing a free block can increase live storage without raising `top`.

| Case | Input bytes | Peak live | Live at return | Growth | Proved bound on growth |
|---|---:|---:|---:|---:|---:|
| LCG and xorshift, both sizes | 0 | 0 | 0 | 0 | 0 |
| Sort 1,024 | 8,248 | 22,168 | 17,512 | 18,824 | 81,992 |
| Sort 4,096 | 32,824 | 88,216 | 69,736 | 74,216 | 327,752 |
| Linear 128 | 133,288 | 134,368 | 134,368 | 1,080 | 1,080 |
| Linear 768 | 4,731,048 | 4,737,248 | 4,737,248 | 6,200 | 6,200 |
| Norm 128 | 3,240 | 4,320 | 4,320 | 1,080 | 1,080 |
| Norm 768 | 18,600 | 24,800 | 24,800 | 6,200 | 6,200 |

The [call proofs](../verified-manual.md#bounds-and-total-execution) give a sufficient memory budget under their store and argument premises.  The [transferred theorems](../../Verified/Memory/Optimized.lean) retain those bounds.  Both array kernels build a result of `n` elements in one block of `8n + 56` bytes.  Insertion sort charges 72 bytes for the initial array and its credit, then at most 80 bytes per insertion.  The measured run on 4,096 words made 14 allocations including the input, freed 12 blocks, and left 37,304 bytes on the free list.

A [proof from the initial store](array-call.md) also accounts for the input.  For 4,096 words it gives a total growth bound of 360,576 bytes.  The measured total was 107,040 bytes.

Linear memory started at 16 pages of 65,536 bytes.  Only the 768 × 768 matrix required growth, to 73 pages.  The [resident memory measurements](baseline.md#initialization-memory-and-sizes) cover the Wasmtime process and include multiple calls with fresh inputs.

## Operations per call

The counts include direct calls and instructions in application callees.  They exclude the allocator bodies and the structural markers `else` and `end`.  A branch back to a loop executes the body again.  The count for `loop` records entry from outside.  The profile columns sum the opcode columns in the [raw counts](counts.csv).  Load and store counts agree across all levels.

| Case | O0 | O1 | O2, O3, and Os | `i64.load` | `i64.store` |
|---|---:|---:|---:|---:|---:|
| LCG 1,048,576 | 25,165,837 | 22,020,109 | 22,020,109 | 0 | 0 |
| Xorshift 1,048,576 | 33,554,445 | 28,311,565 | 28,311,565 | 0 | 0 |
| Sort 4,096 | 489,808,091 | 447,838,424 | 447,838,420 | 20,934,938 | 4,149,530 |
| Linear 768 | 41,336,092 | 38,386,201 | 38,386,201 | 2,360,832 | 769 |
| Norm 768 | 64,989,726 | 59,679,003 | 59,679,003 | 3,543,552 | 769 |

The [LCG](../../Library/Random/Lcg/Program.lean) calls `step` once per iteration, and each step calls `affine`.  The [xorshift loop](../../Library/Random/Xorshift/Program.lean) makes one call per step.  O1 removes one conditional branch per iteration in both loops.

[Insertion sort](../../Library/Sorting/Insertion/Program.lean) compared 8,386,560 pairs on the longer input.  Each access to an earlier element read the array length and the element.  Inserting values shifted 4,136,743 words.  Moving to larger blocks copied another 4,594.  O2 executed four fewer instructions than O1 on this input.  Relative to the canonical file, the [O2 times](baseline.md#time-per-call) rose on the Cortex-X925 and fell on the Cortex-A725.

Each inner iteration of [`linear32`](../../Library/Numerics/LinearAlgebra/Binary32/Program.lean) loaded two array lengths and two values.  At width 768, consecutive matrix reads in the inner loop were 6,144 bytes apart.  For each output, [layer normalization](../../Demos/Gpt32/Program.lean) read each element once for the mean and twice for the variance.  The two sums took 1,179,648 iterations per row, and normalization used 768 square roots.

The [verified replacements](numerical.md#proofs) read adjacent weights in pairs and compute the normalization statistics once per row.  At width 768 the two sums take 1,536 iterations, and normalization uses one square root.  The [counts for the new files](numerical-counts.csv) include the cost of initializing the destination.

## Runtime profile

The [runtime measurements](runtime-counts.csv) cover one call on each of 38 inputs to [the profile comparisons](../performance.md#comparing-execution-across-profiles).  The 20 original inputs ran at all six profiles.  The 18 additional inputs ran at O2, O3, and runtime.  For each input, all profiles tested gave the same allocation and free counts, requested bytes, peak and final live bytes, heap growth, and final number of pages.  The tables from x86-64 and AArch64 agreed in every column.

| Larger input | Change from O3 to runtime | Fewer counted Wasm instructions |
|---|---|---:|
| LCG, 1,048,576 steps | 2,097,152 fewer calls | 4,194,304 |
| Xorshift, 1,048,576 steps | 1,048,576 fewer calls | 1,048,576 |
| Insertion sort, 4,096 words | 8,386,560 fewer length loads | 50,319,360 |
| Product, 131,072 words | 131,072 fewer length loads | 786,432 |
| Exclusive or, 131,072 words | 131,072 fewer length loads | 786,432 |

The [loop analysis](../../LeanExe/Optimization/IntegerLoops.lean) removed an array length load and its check in 20 exports.  On these inputs, each removed check saved six counted instructions.  The [call rule](../../LeanExe/Optimization/IntegerCalls.lean) specialized integer helpers in three other exports.  It eliminated both calls per LCG step and one per iteration in xorshift and `fold.calls`.

The [batch proofs](batches.md) give heap limits for the entire sequence of warm-up and timed calls.  The [session measurements](reuse.md) compare the costs of loading an input array before each call, each cycle of three calls, or once per process.

## Binary32 loops in Wasmtime

The [host](../../hosts/wasmtime-host.c) enables Cranelift's NaN canonicalization to match [Talos's arithmetic](../trusted-base.md#wasm-webassembly-modules-of-the-verified-compiler).  After each binary32 arithmetic instruction in these loops, Wasmtime 44.0.0 selects the bit pattern `0x7fc00000` if the result is a NaN.  On Ryzen the sequence is `vxorps`, `vmovss`, `vcmpunordps`, and `vpblendvb`.  On both Arm cores it is `fmov`, two `fcmeq` instructions, `and`, `mvn`, and `bsl`.

Each total counts one iteration from the loop test through the branch back to it, with every array index in bounds.  The NaN columns count the instructions in the sequences above.  On each architecture the runtime text section matched the [O2 and O3 text sections](images.csv.gz) for `gpt32`.

| Inner loop | Arithmetic operations | x86-64 total | x86-64 NaN | AArch64 total | AArch64 NaN |
|---|---:|---:|---:|---:|---:|
| Mean | 1 | 17 | 4 | 20 | 6 |
| Variance | 4 | 40 | 16 | 46 | 24 |
| Dot product | 2 | 33 | 8 | 37 | 12 |

The variance loop reads each element twice and subtracts the mean twice.  Both [native references](references.md) compute the difference once and square it.  The C compiler grouped four subtractions and four multiplications into two vector instructions on each architecture.  Neither reference selects a canonical NaN after each operation.  These counts do not measure the time attributable to any one difference.

A completed normalization at width `d > 0` performs `5d² + 9d` binary32 arithmetic operations, including division and square root.  At width 768 the [count](runtime-counts.csv) was 2,956,032.  Sharing the sums and scale gives `9d + 5` operations.  The [verified replacement](numerical.md) also shares the difference in the variance loop, giving `8d + 5`, or 6,149 at width 768.

After the [profile comparison](../performance.md#comparing-execution-across-profiles), these commands show the normalization and linear loops, respectively.

```sh
LEANEXE_HOST_PARALLEL_COMPILATION=0 build/tools/leanexe-wasmtime-host compile build/optimized/Oruntime/gpt32.wasm build/performance/gpt32.cwasm
objdump -d --no-show-raw-insn --disassemble='wasm[0]::function[4]' build/performance/gpt32.cwasm
objdump -d --no-show-raw-insn --disassemble='wasm[0]::function[5]' build/performance/gpt32.cwasm
```

## Reproduction

After `make perf-inputs OPT=2 GROUP_LOCALS=1`, `make perf-counts OPT=2 GROUP_LOCALS=1` checks the bounds and writes `build/performance/counts-O2-grouped.csv`.  Without grouping it writes `counts-O2.csv` for the standard writer.  The [counter program](../../tests/performance/counts.mjs) produced the combined table on Node 24.13.0 and wasm-tools 1.251.0 after the [corpus checks](grouped.md#reproduction) and `make perf-cases`.

```sh
node tests/performance/counts.mjs --group-locals O0 O1 O2 O3 Os
```

The program checks the files against their proof records and compares the Wasm text printed for the two encodings.  It adds counters to a copy in memory and checks the results against [Lean](../../tests/performance/Cases.lean).  The return value, allocation and free counts, and digest of final linear memory must match the original files.  The table reports observations of these runs.  Lean checks the bounds on heap growth independently.

For the runtime comparison, `make perf-levels OPT=runtime` and `make perf-extra` produce `levels.csv` and `extra.csv` under `build/performance/`.  The combined table retains the order of both files and fills absent opcode columns with zeros.

In both tables, `requested` sums payload bytes requested from the allocator, including argument placement.  `heap` counts all bytes from the heap base at 4,096 to the final `top`, including free blocks.  `pages` gives the final linear memory size in pages.  Columns after `pages` count Wasm operations, with `call.N` for a direct call to function index `N`.
