# Reusing a word array across Wasm calls

The [word reductions](../../Library/Numerics/Reductions/Word/Master.lean) compute sum and product modulo 2⁶⁴ and bitwise exclusive or.  The caller can allocate an input once and pass the same pointer to all three exports, in that order, any number of times.  For any [verified file](../../Verified/Memory/Optimized.lean) of this module, [the shared theorem](../../tests/TestSupport/WordSession.lean) proves the results, continued ownership of the array, and the exact heap pointer after each cycle.

## Timing

After `make build`, `make perf-session BENCH_CORE=2` checks the [runtime file](../../LeanExe/Optimization/README.md#runtime-profile) for the three exports, replays its generated proofs, and checks the [proof of reuse](../../tests/performance/Session.lean).  `BENCH_CORE` defaults to the first available logical CPU.

The [driver](../../tests/performance/session.py) runs 1, 8, and 32 cycles on arrays of 4,096 and 131,072 words.  Each cycle calls the three exports in order.  The host reads the same file and places a fresh array before each call (`call`), before each cycle (`cycle`), or once at the start (`once`).  A second run of the last script (`repeat`) measures variation.  The host retains every array until exit.  The [batch proofs](batches.md) cover fresh placements before repeated calls to a single export.

Each trial runs all 24 orders of the four scripts.  The second trial reverses the order of the 24 permutations.  The [timer](../../tests/performance/process.c) measures each process from fork through exit, including Wasmtime compilation, file reads, copying, allocation, calls, and printing.  The driver checks every answer against [Lean](../../tests/performance/Applications.lean), then checks the allocation and free counts and the final size of linear memory.

The output gives the median process time and peak resident memory for each script.  `once_change_pct` is the median of `100 × (once / script − 1)` over the 48 paired times.  A negative value means that loading once took less time.  The compressed JSON file under `build/performance/session-*.json.gz` records the environment, digests, commands, expected output, order, and measurements.

## Results

The [measurements](sessions.json.gz) used [48bcb2363](https://github.com/exaspec/leanexe/tree/48bcb2363b613829602bc30133bbc0128b542709) and Wasmtime 44.0.0.  All 141,696 calls in 3,456 processes gave the expected results.  Each process reported the expected allocation count, free count, and linear memory size.

For 96 calls on 1 MiB, the table gives median process times in milliseconds.  The percentages compare one load with the loads per call and per cycle, respectively.

| CPU | Per call | Per cycle | Once | Repeat | Once vs. per call | Once vs. per cycle |
|---|---:|---:|---:|---:|---:|---:|
| Ryzen 3 PRO 7330U | 61.330 | 29.903 | 13.213 | 13.210 | −78.47% | −55.56% |
| Cortex-X925 | 42.753 | 20.148 | 8.969 | 8.950 | −79.10% | −55.84% |
| Cortex-A725 | 58.363 | 29.833 | 15.308 | 15.280 | −73.84% | −48.88% |

Median peak resident memory fell from 113,244 to 15,848 KiB on Ryzen, from 110,380 to 12,924 KiB on the X925, and from 110,384 to 12,924 KiB on the A725.  The per-cycle runs used 47,704, 44,872, and 44,868 KiB, respectively.

With 32 KiB of input, loading once instead of before each call saved 28.02% to 32.65% across 96 calls.  With three calls the differences were 1.25% to 1.79%, and two identical scripts differed by 0.96% on the X925.  All four schedules use the same Wasm file.

A [repeat on Ryzen](session-repeat.json.gz) at [9b119547b](https://github.com/exaspec/leanexe/tree/9b119547b698bc7b538e7fbcd5b955aa090db6b8) used the same Wasm module, host, input bytes, and command sequences.  All 47,232 calls in 1,152 processes passed.  Across 96 calls on 1 MiB, loading once reduced median process time from 61.602 to 13.240 ms and median peak resident memory from 113,156 to 15,788 KiB.  The duplicate run took 13.243 ms.

## Calls from Wasmtime

In a [Wasmtime session](../../hosts/wasmtime-host.c), `file-u64 0` reads a file of words, allocates an array in the module, and saves its pointer in slot 0.  Each `arg-ptr 0` passes that pointer to the next export.  Further cycles need only the six `arg-ptr` and `call` commands.

After `make perf-session`, this script runs one cycle on the [131,072-word input](../../tests/native/bench_inputs.py).

```sh
build/performance/process build/tools/leanexe-wasmtime-host session build/optimized/Oruntime/libwordreductions.wasm <<'EOF'
file-u64 0 build/performance/inputs/words-1m.bin
arg-ptr 0
call sumArray 1
arg-ptr 0
call productArray 1
arg-ptr 0
call xorArray 1
stats
memory-size
done
EOF
```

The sum, product, and exclusive or are 17,488,189,038,905,589,760, zero, and 7,141,459,535,563,194,368.  The final counters show one allocation and zero frees.  Linear memory occupies 17 pages, or 1,114,112 bytes.

## Proof of reuse

The [host model](../../Verified/Examples/HostArrays.lean) places the first array at address 4,144.  Allocation takes 48 bytes for the header, eight for the length, and eight per element.  For `n` words, the heap pointer after placement is `4,096 + 56 + 8n`.  With the [initial memory allowance](masters.md#initial-memory) of this file, the array can contain up to 536,862,201 words.

`Input` states that the heap owns the array and its last byte lies just below the heap pointer.  Each transferred `trapFree` proof bounds growth by zero.  The [region proof](../../LeanExe/Pipeline/Allocation.lean) preserves the header and contents.  The block therefore gives a lower bound on the final heap pointer equal to the upper bound.  The heap pointer has the same value before and after each call.

`file` checks the decoding equation and all four export indices.  In `session`, induction on the number of cycles applies each call theorem to the preceding call's final store.  [`Runs false`](../../LeanExe/Pipeline/Aborts.lean) gives each call a fuel threshold at or above which it returns the specified result without a trap.  The proof covers the Wasm file and the modeled host writes.  The host's file reader, Wasmtime, and the timer remain outside the proof.

For the [grouped encoding](grouped.md), `make file-opt-libwordreductions OPT=runtime GROUP_LOCALS=1` prepares the file.  The same proof uses `grouped_file` in place of `optimized_file` and `build/grouped` in place of `build/optimized`.  Lean checked both versions.

### Reloading the array

The [batch archive](batches.tar.gz) includes a second proof for the comparison scripts.  `Reload.file` in `PerformanceLoads.lean` allows any list of groups of calls to the three exports.  Each group places the array once.  For `k` groups of calls on `n` words, an upper bound on the final heap pointer is `4,096 + k × (8n + 56)`, provided that the bound fits the module's memory cap.

Induction on the calls in a group preserves a borrow of the input.  The induction on groups then needs the remaining heap allowance and the readiness of the store.  `Reload.measured` applies the result to the three load schedules for up to 32 cycles on up to 131,072 words.  The `repeat` control uses the same schedule as `once`.

| Load schedule for 96 calls on 131,072 words | Placements | Proved heap limit in bytes | Observed linear memory in pages |
|---|---:|---:|---:|
| Before each call | 96 | 100,672,768 | 1,537 |
| Before each cycle | 32 | 33,560,320 | 513 |
| Once | 1 | 1,052,728 | 17 |

After [checking the batch proofs](batches.md#reproduction) for `Scalar`, the following commands check the schedule proof for the same file.  The grouped proof uses `ScalarGrouped` and `PerformanceLoadsGrouped`.

```sh
lake env tests/verified/checked-env.sh lean -j1 -R tmp -o .lake/build/lib/lean/Verified/PerformanceLoads.olean tmp/Verified/PerformanceLoads.lean
make replay-modules REPLAY_MODULES=Verified.PerformanceLoads axioms-modules AUDIT_MODULES=Verified.PerformanceLoads
```
