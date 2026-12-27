# Reusing a word array across Wasm calls

The [word reductions](../../Library/Numerics/Reductions/Word/Master.lean) compute sum and product modulo 2⁶⁴ and bitwise exclusive or.  In the [runtime file](../../LeanExe/Optimization/README.md#runtime-profile), the caller can allocate an input once and pass the same pointer to all three exports, in that order, any number of times.  Lean proves the results, continued ownership of the array, and the exact heap pointer after each cycle.

## Timing

After `make build`, `make perf-session BENCH_CORE=2` checks the standard runtime file for the three exports, replays its generated proofs, and checks the [proof of reuse](../../tests/performance/Session.lean).  `BENCH_CORE` defaults to the first available logical CPU.

The [driver](../../tests/performance/session.py) runs 1, 8, and 32 cycles on arrays of 4,096 and 131,072 words.  Each cycle calls the three exports in order.  The host reads the same file and places a fresh array before each call (`call`), before each cycle (`cycle`), or once at the start (`once`).  A second run of the last script (`repeat`) measures variation.  The host retains every array until exit.

Each trial runs all 24 orders of the four scripts.  The second trial reverses the order of the 24 permutations.  The [timer](../../tests/performance/process.c) measures each process from fork through exit, including Wasmtime compilation, file reads, copying, allocation, calls, and printing.  The driver checks every answer against [Lean](../../tests/performance/Applications.lean), then checks the allocation and free counts and the final size of linear memory.

The output gives the median process time and peak resident memory for each script.  `once_change_pct` is the median of `100 × (once / script − 1)` over the 48 paired times.  A negative value means that loading once took less time.  The compressed JSON file under `build/performance/session-*.json.gz` records the environment, digests, commands, expected output, order, and measurements.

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
