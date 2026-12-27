# Wasmtime, C, and Rust measurements

At [b07277fad](https://github.com/exaspec/leanexe/tree/b07277fad4c3f241e295a144ff4fc49ba7d49ad9), the O2 Wasm file took 8.74% longer than the canonical file to sort 4,096 words on the Cortex-X925 and 8.06% less time on the Cortex-A725.  The two cores are on the same NVIDIA GB10.  The Ryzen 3 PRO 7330U took 2.99% less time with O2 and 15.91% more with O1.

## Method

The [measurement procedure](../performance.md#wasmtime-baseline) used Wasmtime 44.0.0 on Linux.  Each of the ten inputs ran in twelve pairs of identical Wasm files at O0, two sets of twelve canonical and O1 pairs, and two sets of twelve canonical, O2, C, and Rust runs.  The programs made 342,720 timed calls.  The last result of each of 5,040 batches matched Lean.  The file hashes and result hashes agreed across machines for each level.  All batches contribute to the tables.

| CPU | Logical CPU | Clock policy | C compiler | Rust compiler |
|---|---:|---|---|---|
| AMD Ryzen 3 PRO 7330U | 2 | powersave | GCC 14.2.0 | 1.100.1 |
| Arm Cortex-X925 | 8 | performance | GCC 13.3.0 | 1.99.1 |
| Arm Cortex-A725 | 3 | performance | GCC 13.3.0 | 1.99.1 |

The [raw records](baseline.json.gz) include each batch, run order, tool versions, flags, and hashes.  `uv run tests/performance/report.py docs/performance/baseline.json.gz` prints one CSV row per variant, workload, and run.  The `--pool` option combines the two runs at O1 and the two at O2 as in the tables.  The sample covers two machines, a single engine, normal operating-system scheduling, and one input per size.  The compiler versions and CPU clock policies differ between machines.

## Time per call

Times are median microseconds for the four-way comparisons.  The change columns give the median of the paired percentage changes from the canonical file, with the O2 quartiles in the last column.  Positive changes mean longer execution.  The control compares canonical files with their byte-identical O0 versions.  The size counts generator steps, words to sort, or the row width.  Linear uses a square matrix.

| CPU | Case | Canonical | O2 | C | Rust | Control % | O1 % | O2 % | O2 middle 50% |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| 7330U | LCG 131072 | 408.70 | 417.45 | 121.41 | 15.17 | -0.15 | +2.21 | +2.14 | +1.91 to +2.32 |
| 7330U | LCG 1048576 | 3257.81 | 3332.46 | 972.62 | 121.16 | +0.11 | +2.63 | +2.33 | +2.09 to +2.48 |
| 7330U | xorshift 131072 | 183.44 | 183.46 | 182.21 | 182.48 | +0.07 | -0.12 | +0.06 | -0.03 to +0.13 |
| 7330U | xorshift 1048576 | 1468.75 | 1469.61 | 1456.65 | 1458.29 | 0.00 | -0.15 | 0.00 | -0.09 to +0.22 |
| 7330U | sort 1024 | 674.16 | 672.47 | 147.75 | 118.88 | +0.22 | +9.90 | -0.38 | -0.73 to -0.01 |
| 7330U | sort 4096 | 9436.43 | 9139.15 | 2239.52 | 1765.32 | +0.59 | +15.91 | -2.99 | -3.93 to -1.30 |
| 7330U | linear 128 | 34.37 | 32.60 | 19.60 | 18.30 | +0.03 | -4.03 | -5.45 | -5.92 to -2.61 |
| 7330U | linear 768 | 1457.22 | 1421.38 | 1672.79 | 1497.15 | +0.02 | -3.59 | -2.44 | -2.98 to -1.99 |
| 7330U | norm 128 | 67.49 | 67.59 | 20.61 | 21.06 | -0.03 | -0.53 | +0.29 | -0.27 to +1.25 |
| 7330U | norm 768 | 2364.98 | 2371.50 | 808.54 | 812.21 | +0.01 | -0.87 | +0.30 | +0.23 to +0.37 |
| X925 | LCG 131072 | 194.78 | 195.94 | 113.58 | 113.34 | -0.34 | +0.62 | +0.82 | +0.20 to +1.28 |
| X925 | LCG 1048576 | 1553.82 | 1562.85 | 908.06 | 906.28 | +0.75 | +0.50 | +1.00 | +0.21 to +1.40 |
| X925 | xorshift 131072 | 211.00 | 210.31 | 113.38 | 113.38 | -0.11 | -0.34 | -0.36 | -0.43 to -0.26 |
| X925 | xorshift 1048576 | 1686.74 | 1681.01 | 906.64 | 906.32 | 0.00 | -0.32 | -0.36 | -0.51 to -0.26 |
| X925 | sort 1024 | 401.30 | 431.42 | 176.63 | 66.66 | -0.01 | +7.87 | +7.55 | +7.31 to +7.85 |
| X925 | sort 4096 | 6157.88 | 6693.80 | 2754.15 | 953.50 | -0.03 | +9.11 | +8.74 | +8.26 to +8.83 |
| X925 | linear 128 | 70.58 | 70.51 | 8.38 | 9.69 | +0.10 | -0.04 | +0.04 | -0.52 to +0.34 |
| X925 | linear 768 | 2662.83 | 2645.48 | 440.99 | 433.77 | 0.00 | -0.64 | -0.61 | -0.69 to -0.52 |
| X925 | norm 128 | 143.42 | 143.74 | 16.72 | 13.99 | +0.02 | +0.07 | +0.13 | +0.04 to +0.37 |
| X925 | norm 768 | 5159.67 | 5176.51 | 665.98 | 650.83 | -0.01 | +0.33 | +0.31 | +0.27 to +0.35 |
| A725 | LCG 131072 | 422.30 | 369.70 | 105.69 | 105.73 | 0.00 | -12.47 | -12.45 | -12.50 to -12.41 |
| A725 | LCG 1048576 | 3372.89 | 2951.90 | 844.42 | 844.32 | -0.02 | -12.48 | -12.48 | -12.51 to -12.47 |
| A725 | xorshift 131072 | 261.57 | 264.75 | 158.36 | 158.37 | +0.20 | +1.06 | +1.20 | +0.86 to +1.66 |
| A725 | xorshift 1048576 | 2108.62 | 2120.50 | 1265.76 | 1265.59 | +0.10 | +0.41 | +0.55 | +0.30 to +0.74 |
| A725 | sort 1024 | 785.71 | 727.31 | 270.67 | 166.26 | +0.01 | -10.63 | -7.42 | -7.46 to -7.38 |
| A725 | sort 4096 | 12280.99 | 11291.65 | 4243.07 | 2564.48 | +0.01 | -11.76 | -8.06 | -8.11 to -8.02 |
| A725 | linear 128 | 115.34 | 114.04 | 53.86 | 48.65 | -0.10 | -1.27 | -1.16 | -1.40 to -0.98 |
| A725 | linear 768 | 4265.06 | 4237.97 | 2226.82 | 2094.36 | 0.00 | -0.64 | -0.70 | -0.88 to -0.50 |
| A725 | norm 128 | 253.70 | 254.12 | 28.37 | 28.15 | +0.02 | +0.13 | +0.17 | +0.09 to +0.26 |
| A725 | norm 768 | 8918.33 | 8948.29 | 986.18 | 1028.05 | -0.01 | +0.33 | +0.34 | +0.32 to +0.36 |

For the [LCG](../../Library/Random/Lcg/Program.lean), `objdump -d --disassemble=lcg` on the x86-64 Rust executable shows [one affine update for eight steps](jump.md#eight-steps-per-update) followed by a scalar remainder loop.  The AArch64 executable performs a multiply-add per step.  Both implement the `advance` loop.

In [insertion sort](../../Library/Sorting/Insertion/Program.lean), the innermost loop counts earlier elements smaller than the next value.  In Wasmtime’s AArch64 code this loop spans 18 instructions at O0 and 15 at O1 and O2.  It starts at offsets `0x620`, `0x618`, and `0x5f4` in the respective text sections.  O1 removes a comparison of a constant with zero.  The generated register assignments and instruction positions change as well.  Isolating the cause of the timing differences requires a placement experiment.

[Layer normalization](../../Demos/Gpt32/Program.lean) computes the row statistics for each element.  At width 768, the two sums take 1,179,648 loop iterations in the source.  Sharing the statistics across the row would reduce that count to 1,536.  A verified transformation needs to preserve the order of each sum, handle empty rows, and justify moving reads before intervening writes.  The table measures the current implementation.

## Initialization, memory, and sizes

Initialization in milliseconds includes Wasmtime compilation.  The last four columns give median peak resident memory in MiB for a process that performs one warm-up plus the indicated timed calls.  The row for the matrix includes seventeen copies of the 4.5 MiB matrix.  The [single-call measurements](counts.md) give peak live storage and compare heap growth with the proved bound.

| CPU | Case | Calls | Canonical init | O2 init | Canonical MiB | O2 MiB | C MiB | Rust MiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 7330U | LCG 1048576 | 24 | 3.16 | 3.17 | 13.7 | 13.7 | 1.5 | 2.0 |
| 7330U | sort 4096 | 8 | 2.75 | 2.70 | 14.3 | 14.3 | 2.1 | 2.5 |
| 7330U | linear 768 | 16 | 9.31 | 8.90 | 95.2 | 95.2 | 78.4 | 78.8 |
| 7330U | norm 768 | 32 | 9.26 | 8.71 | 14.8 | 14.8 | 2.4 | 2.7 |
| X925 | LCG 1048576 | 24 | 1.83 | 1.80 | 10.9 | 10.9 | 1.2 | 1.7 |
| X925 | sort 4096 | 8 | 1.65 | 1.59 | 11.5 | 11.5 | 1.8 | 2.3 |
| X925 | linear 768 | 16 | 5.85 | 5.42 | 92.5 | 92.6 | 78.1 | 78.6 |
| X925 | norm 768 | 32 | 5.62 | 5.18 | 11.9 | 11.8 | 2.0 | 2.6 |
| A725 | LCG 1048576 | 24 | 3.36 | 3.30 | 10.9 | 10.9 | 1.2 | 1.7 |
| A725 | sort 4096 | 8 | 2.84 | 2.73 | 11.5 | 11.5 | 1.8 | 2.3 |
| A725 | linear 768 | 16 | 11.21 | 10.41 | 92.5 | 92.6 | 78.1 | 78.6 |
| A725 | norm 768 | 32 | 10.95 | 10.16 | 11.9 | 11.8 | 2.0 | 2.6 |

The allocation and free counts per Wasm call agreed across all three levels.  The scalar loops allocated nothing.  Sorting 1,024 words made 12 allocations and 10 frees, and sorting 4,096 words made 14 allocations and 12 frees.  Both array kernels made four allocations and zero frees, including placement of the three input arrays.

| Wasm module | Canonical bytes | O2 bytes | Canonical gzip | O2 gzip |
|---|---:|---:|---:|---:|
| LCG | 1,884 | 1,819 | 862 | 849 |
| Xorshift | 2,335 | 2,216 | 990 | 967 |
| Insertion sort | 2,084 | 1,987 | 901 | 889 |
| GPT-2 binary32 | 8,032 | 7,637 | 2,231 | 2,195 |

The file sizes include all exports of each module.  The [corpus results](../../LeanExe/Optimization/corpus.md) cover all 319 modules.  The timing results above cover the four listed modules.
