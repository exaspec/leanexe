# Runtime Wasm compared with C and Rust

On the Ryzen 3 PRO 7330U, the linear congruential generator (LCG) and xorshift took 0.39% and 0.08% longer in Wasmtime than in C for 1,048,576 steps.  The product of 131,072 words took 0.32% longer.  At 4,096 words the product took 6.93% longer.  Insertion sort on 4,096 words took 2.74 times as long as C and 3.47 times as long as Rust.

For layer normalization at width 768, the ratio to C ranged from 2.94 on Ryzen to 9.07 on the Cortex-A725.  At width 128, the Cortex-X925 took 143.53 µs in Wasmtime and 13.98 µs in Rust, a ratio of 10.27.  All three implementations recompute the mean and variance for each output.  Only Wasmtime [canonicalizes NaNs after every arithmetic operation](counts.md#binary32-loops-in-wasmtime).

## Time per call

Each row gives the larger of two inputs.  The sizes count words, generator steps, or columns.  Linear uses a square matrix.  The table gives medians over 20 rounds.  Each round compares the runtime profile's time per call with C and Rust on the same core.

| Input | CPU | Runtime µs | C µs | Rust µs | Runtime / C | Runtime / Rust |
|---|---|---:|---:|---:|---:|---:|
| Sum 131,072 | 7330U | 65.36 | 31.14 | 27.44 | 2.11 | 2.40 |
| Sum 131,072 | X925 | 43.17 | 38.30 | 11.36 | 1.12 | 3.89 |
| Sum 131,072 | A725 | 93.44 | 55.88 | 26.99 | 1.67 | 3.47 |
| Product 131,072 | 7330U | 93.74 | 93.37 | 93.14 | 1.00 | 1.01 |
| Product 131,072 | X925 | 78.12 | 76.26 | 19.52 | 1.02 | 3.99 |
| Product 131,072 | A725 | 109.0 | 109.8 | 35.86 | 0.99 | 3.04 |
| XOR 131,072 | 7330U | 66.11 | 31.24 | 27.53 | 2.13 | 2.41 |
| XOR 131,072 | X925 | 42.84 | 38.34 | 11.15 | 1.11 | 3.85 |
| XOR 131,072 | A725 | 93.65 | 57.82 | 27.10 | 1.62 | 3.46 |
| LCG 1,048,576 | 7330U | 974.6 | 971.7 | 121.1 | 1.00 | 8.05 |
| LCG 1,048,576 | X925 | 917.5 | 907.6 | 905.9 | 1.01 | 1.01 |
| LCG 1,048,576 | A725 | 1,247.1 | 844.3 | 844.3 | 1.48 | 1.48 |
| Xorshift 1,048,576 | 7330U | 1,461.5 | 1,460.5 | 1,459.1 | 1.00 | 1.00 |
| Xorshift 1,048,576 | X925 | 1,298.6 | 905.6 | 905.5 | 1.43 | 1.43 |
| Xorshift 1,048,576 | A725 | 1,855.5 | 1,266.0 | 1,265.5 | 1.47 | 1.47 |
| Sort 4,096 | 7330U | 6,129.9 | 2,241.9 | 1,762.8 | 2.74 | 3.47 |
| Sort 4,096 | X925 | 4,012.0 | 2,752.8 | 952.8 | 1.46 | 4.21 |
| Sort 4,096 | A725 | 7,832.8 | 4,243.3 | 2,563.9 | 1.85 | 3.06 |
| Linear 768 | 7330U | 1,416.7 | 1,645.5 | 1,427.8 | 0.86 | 0.99 |
| Linear 768 | X925 | 2,645.0 | 438.4 | 435.0 | 6.04 | 6.10 |
| Linear 768 | A725 | 4,235.6 | 2,261.7 | 2,143.4 | 1.87 | 1.98 |
| Norm 768 | 7330U | 2,375.2 | 807.5 | 812.7 | 2.94 | 2.92 |
| Norm 768 | X925 | 5,177.4 | 665.9 | 650.5 | 7.78 | 7.96 |
| Norm 768 | A725 | 8,946.8 | 986.4 | 1,028.2 | 9.07 | 8.70 |

Both native compilers used vector instructions for sum and XOR on x86-64 and AArch64.  Wasmtime emitted scalar instructions for sum, XOR, and product.  On x86-64, the Rust binary combined [eight LCG steps per update](jump.md#eight-steps-per-update).  On AArch64, the native binaries set up the multiplier and increment before the loop.  Wasmtime executed eight instructions inside each iteration to construct those constants.

The [results for all 16 inputs](direct.csv) give median nanoseconds per call and peak resident memory in KiB for each implementation.  The `q1`, `q2`, and `q3` columns give the quartiles of `100 × (runtime / reference − 1)` for each reference, including O2 and O3.  The trial columns give the two medians separately.  For the X925 sum in the table, the ratio to Rust was 3.73 in the first trial and 4.00 in the second.

## Process time and memory

On Ryzen, the 32 timed calls to multiply 131,072 words took 3.00 ms in Wasmtime and 2.99 ms in C.  From fork to exit, the median times were 25.03 and 27.64 ms, respectively.  Median peak resident memory was 47.49 and 34.60 MiB.  Each process allocated and read a fresh 1 MiB input for the warm-up and each call, retaining 33 copies.  The [session experiment](reuse.md) measures the effect of reusing one copy.

The last four columns of the results give [single-call Wasm measurements](counts.md) shared by O2, O3, and runtime.  `peak` includes the live input blocks.  `growth` counts bytes added to the heap after input placement.  Allocation and free counts include placement.

## Method

The [measurements](direct.json.gz) at [cc6d31499](https://github.com/exaspec/leanexe/tree/cc6d3149911af7c40ed4233ec10289af562350aa) used the [baseline compilers and CPU settings](baseline.md#method) and Wasmtime 44.0.0.  The Ryzen machine differs from the one in the [profile comparison](runtime.md#timing).  Both have the same CPU model.  The two Arm cores share an NVIDIA GB10.

Each input ran twice on each core, with ten rounds per trial.  Each of the five implementations occupied each position four times and followed every other implementation four times over the two trials.  A fresh process warmed up once per batch.  The timer included output allocation and the Wasmtime API call.  It excluded compilation, input placement, and printing.  The native sort allocated its full output at once.  The Wasm sort grew its output in stages.

The 4,800 batches contained 463,200 timed calls.  Each batch's last result matched Lean, including the binary32 bit patterns.  The [runtime file and batch proofs](batches.md) cover every Wasm return in the runtime profile.  The [C](../../tests/performance/reference.c) and [Rust](../../tests/performance/reference.rs) references, Wasmtime, and the timers remain outside those proofs.

The [four-way comparison](references.json.gz) used `make perf-compare OPT=runtime` on the ten baseline inputs, with the canonical file in place of O2 and O3.  It ran two trials of twelve rounds per CPU.  Across the 60 common ratios to C and Rust, the largest relative difference between the two experiments was 2.43% for the width-128 linear layer against Rust on Ryzen.

## Reproduction

The commands use a clean checkout after `make build` and [the six profile checks](../performance.md#comparing-execution-across-profiles).  The [archive](comparisons.tar.gz) contains the reduction sources, their driver, and the measurement program.  The extraction step is common to this experiment and the [generator comparison](jump.md#reproduction).

```sh
make perf-levels OPT=runtime BENCH_CORE=2
make perf-compare OPT=runtime BENCH_CORE=2
tar --keep-old-files -xzf docs/performance/comparisons.tar.gz
uv run tmp/perf/direct/compare.py build
uv run tmp/perf/direct/compare.py 2 1
uv run tmp/perf/direct/compare.py 2 2
```

The two numbers select the logical CPU and trial.  The [report program](../../tests/performance/report.py) reads the archived samples directly.

```sh
uv run tests/performance/report.py --pool --base c docs/performance/direct.json.gz
uv run tests/performance/report.py --pool --base rust docs/performance/direct.json.gz
```
