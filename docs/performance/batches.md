# Heap bounds for timed Wasm batches

The [timing host](../../hosts/wasmtime-host.c) calls each export once before starting the timer.  It places fresh arguments for the warm-up and for each timed call.  Lean checked the results and an upper bound on the heap pointer for all 38 inputs to [`perf-levels` and `perf-extra`](../performance.md) with `OPT=runtime`.  The proofs cover 28 exports of 20 modules, including all 23 exports whose bodies changed from O3.  Each proof starts at the initial store of the decoded file.

In the [table of bounds](batches.csv), `n` identifies the workload size and `calls` includes the warm-up.  The initial heap pointer is 4,096 for all 20 files.  Each limit uses the same formula, in bytes.

```text
heap_top = 4096 + calls × (placement + growth)
```

Each argument array of `n` words contributes `8n + 56` bytes to `placement`.  The source proof bounds the increase in the heap pointer during one call by `growth`.  Reuse of free blocks can reduce the increase.  The proof bounds the heap pointer after the host places the arguments and at each return.  It leaves engine storage and host resident memory outside the model.

| Export | Input | Calls | Placement per call | Growth per call | Heap limit |
|---|---:|---:|---:|---:|---:|
| `arrays.dot` | 131,072 words per array | 17 | 2,097,264 | 0 | 35,657,584 |
| `libsort.sortInsert` | 4,096 words | 9 | 32,824 | 327,752 | 3,249,280 |
| `gpt32.linear32` | Width 768 | 17 | 4,731,048 | 6,200 | 80,537,312 |

The two arrays for the dot product can have different lengths up to 131,072 words each.  For `linear32`, the dimensions are fixed at 768.  Each vector can contain up to 768 binary32 values and the matrix up to 589,824.  Each value occupies one eight-byte slot.

## Proof

The [original Lean sources](batches.tar.gz) include the proof in `PerformanceBatch.lean`.  The [shared test module](../../tests/TestSupport/Batch.lean) supplies the same proof for [external optimizations](translation.md).  `Batch.load` applies the [allocator theorem](../../LeanExe/Pipeline/RuntimeSpec.lean) through module equivalence and models the [host writes](../../Verified/Examples/HostArrays.lean).  Induction on the list of arguments proves that later placements preserve the earlier arrays.  `Batch.Args` relates the resulting pointers and trailing scalar arguments to the Lean input.  These calls borrow their arguments.

`Batch.calls` uses the transferred `trapFree` proof at the store after placement.  Each call produces the Lean result in the specified representation and a heap ready for the next placement.  Induction on the number of calls bounds the heap pointer throughout the sequence of returns.  [`Runs false`](../../LeanExe/Pipeline/Aborts.lean) supplies a sufficient fuel threshold for each call.  `Batch.result` adds the decoding equation, both export indices, and the initial store.  The [file proof](../../Verified/Memory/Optimized.lean) supplies equivalence with the compiled module.

For [the dot product](../../Verified/Examples/Arrays.lean), `opt.file` identifies the runtime file, and `opt.dot.trapFree` bounds growth during each call by zero.  Placing the two arguments accounts for the entire allowance above 4,096 bytes.

```lean
theorem dot_131072 (x y : Array UInt64) (hx : x.size ≤ 131072) (hy : y.size ≤ 131072) :
    Result opt.bytes "dot" [x, y] []
      (Verified.Examples.Arrays.dot x y) 17 35657584 := by
  have growth : Verified.Examples.Arrays.compiled.dot.bound (x, y) ≤ 0 := by
    rw [Verified.Examples.Arrays.compiled.dot.bound_eq]
  have cost : charge [x, y] ≤ 2097264 := by
    simp only [charge]
    omega
  exact result (B := Verified.Examples.Arrays.compiled.dot.bound) (x := (x, y)) opt.file
    ⟨rfl, rfl, rfl, rfl⟩ rfl opt.dot.trapFree rfl (Ready.initial rfl Verified.Examples.Arrays.compiled.initial)
    (cons (words x) rfl (words y)) (fun _ _ _ => trivial)
    (by change 4096 + 17 * (charge [x, y] + Verified.Examples.Arrays.compiled.dot.bound (x, y)) ≤ 35657584; omega)
    (by decide +kernel)

#print axioms dot_131072
```

For 26 of the 38 inputs the source proof bounds growth during a call by zero.  The [session experiment](reuse.md) uses a different calling sequence.  It places an array once and proves continued ownership across each cycle of three calls.  Both proofs cover the modeled writes and Wasm executions.  The input reader, Wasmtime implementation, and timing code run outside Lean.

## Reproduction

In a clean checkout after `make build`, `make opt-check OPT=runtime` and `make opt-check OPT=runtime GROUP_LOCALS=1` produce the files for both encodings.  The archive contains source and tables under `tmp/`.  The following commands check the common proof and the standard array examples, replay both modules in fresh Lean processes, and audit their dependencies.

```sh
tar --keep-old-files -xzf docs/performance/batches.tar.gz
lake env tests/verified/checked-env.sh lean -j1 -R tmp -o .lake/build/lib/lean/Verified/PerformanceBatch.olean tmp/Verified/PerformanceBatch.lean
make replay-modules REPLAY_MODULES=Verified.PerformanceBatch axioms-modules AUDIT_MODULES=Verified.PerformanceBatch
lake env tests/verified/checked-env.sh lean -j1 -R tmp -o .lake/build/lib/lean/Verified/PerformanceBatchesBase.olean tmp/Verified/PerformanceBatchesBase.lean
make replay-modules REPLAY_MODULES=Verified.PerformanceBatchesBase axioms-modules AUDIT_MODULES=Verified.PerformanceBatchesBase
lake env tests/verified/checked-env.sh lean -j1 --run tmp/perf/CheckBatches.lean Base
```

The remaining sets use `Number`, `Sort`, or `Scalar` in place of `Base`.  All four names also accept the suffix `Grouped`.  `CheckBatches.lean` compares the byte literals with the files and checks the optimizer, encoding, theorem dependencies, export names, call counts, and heap limits in the compiled declarations.  Each replay and transitive axiom audit passed with only `propext`, `Classical.choice`, and `Quot.sound`.
