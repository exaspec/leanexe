# Multicore FFT batches

`make fft-workers` on a checked Linux build runs the O3 exports `fftBatch` and `ifftBatch` in one, two, and four Wasmtime instances.  Each instance has its own process and linear memory.  The first four CPUs in the affinity mask supply the workers by default.  The driver uses the first remaining CPU or shares the last worker's CPU.  The Ryzen run specified both sets.

```sh
make fft-workers FFT_CPUS=2,4,6,0 FFT_DRIVER_CPU=7
```

## Results

The table gives median wall time in milliseconds for 16 rows of 4,096 complex points.  The call interval includes the commands and the wait for every worker's reply.  The last two columns also include placement of the inputs, readback, and concatenation of the outputs.  The ratio divides the one-worker call time by the four-worker time.

| CPU | Direction | One | Two | Four | Ratio | One with I/O | Four with I/O |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ryzen 3 PRO 7330U | Forward | 11.327 | 5.833 | 3.016 | 3.76× | 13.081 | 3.886 |
| Ryzen 3 PRO 7330U | Inverse | 11.585 | 5.999 | 3.096 | 3.74× | 13.340 | 3.968 |
| Cortex-X925 | Forward | 10.065 | 5.099 | 2.590 | 3.89× | 11.236 | 2.960 |
| Cortex-X925 | Inverse | 10.206 | 5.142 | 2.615 | 3.90× | 11.335 | 2.983 |
| Cortex-A725 | Forward | 23.708 | 12.185 | 6.371 | 3.72× | 25.918 | 7.274 |
| Cortex-A725 | Inverse | 23.607 | 12.155 | 6.350 | 3.72× | 25.525 | 7.251 |

Across four shapes in both directions on all three CPUs, four workers took between 24.7% and 29.9% of the one-worker call time.  With placement and readback the range was 25.5% to 31.9%.  Each additional instance repeats the table construction and needs its own heap.  At 16 × 4,096, total final linear memory rose from 163 to 172 Wasm pages.  During the forward test on Ryzen the median sum of the workers' peak RSS rose from 19,712 to 45,038 KiB.  Each process reports its own peak, so the sum can count shared pages more than once and the peaks may occur at different times.

[The driver](../../tests/fft/workers.py) compiles the file once before starting the sessions.  Each session performs one warm-up and four measured calls, with fresh placement each time, for 25 guest allocations and 15 releases per worker.  The driver tests all six orders of worker counts and repeats them in reverse.  Each time is the median of twelve four-call means.  The combined times use the sums within each round.  Process startup, splitting the input files, and checking the results fall outside these times.

[The full table](fft-workers.csv) includes the ranges of the round means.  `sum_process_us` adds elapsed process lifetimes, including waits.  [The observations](fft-workers.json.gz) record the affinity, file hashes, individual times, and counts at [bc5eb3dcb](https://github.com/exaspec/leanexe/tree/bc5eb3dcb0410bf106194237e6affd63801efccc).  The X925 run used CPUs 19, 18, 17, and 16.  The A725 run used CPUs 0 through 3.  CPU 10 ran the driver in both.  On Ryzen the driver shared a physical core with CPU 6.

## Proof and inputs

[The splitting theorem](../../Library/Numerics/Fourier/Fft/SplitBatch.lean) allows any positive number of complete rows in each part.  If one part rejects an input, the combined result is empty.  Otherwise concatenation in row order gives exactly the result of processing the full array.  The result holds in both directions for width `n = 2^m` with `m ≤ 28` and fewer than `2^62` input words in total.

[The file theorem](../../tests/fft/SimdFiles.lean) applies [the partition proof](../../tests/TestSupport/FftPartitions.lean) to the exact O3 bytes.  Each worker starts with the module's initial store.  For `r` rows and `c` calls including warm-up, its heap bound in bytes is `4288 + c (32 n r + 40 n + 280)`.  The bound must fit in 65,535 pages of 65,536 bytes.  The proofs cover independent calls and the rule for combining the results.  The host controls scheduling and copies.

[The input generator](../../tests/fft/WorkerInputs.lean) uses 1,024 × 64, 63 × 1,024, 16 × 4,096, and 4 × 16,384 complex points.  Worker `j` of `k` receives rows from `⌊jr/k⌋` up to but excluding `⌊(j+1)r/k⌋` for a batch of `r` rows.  The 63-row case gives unequal partitions.  All 3,360 worker calls per CPU contributed to 1,440 complete batches.  The driver compared every output word, including warm-up, with the result of the undivided Lean call.
