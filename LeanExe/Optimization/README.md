# Verified Wasm instruction optimization

The optimizer rewrites function bodies in a LeanExe Wasm module. It can run on the compiler's output or after [allocation elimination](../../Verified/Memory/README.md). Both the source language and the normal compiler pipeline stay unchanged.

## Run it

Run `make opt-verify` at the repository root with Lean, Node and wasm-tools. This builds with kernel checking, audits the optimizer and its imports, regenerates the demonstration files and checks the resulting bytes. To optimize another canonical LeanExe file with the same build, give [the CLI](../../tools/Optimize.lean) a fresh output path.

```sh
lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean input.wasm shorter.wasm
wasm-tools validate shorter.wasm
```

The CLI accepts multiple input and output pairs. It refuses to overwrite an existing file. The [file adapter](File.lean) requires the input to re-encode byte for byte. This prevents silently losing custom sections. Use a separate Wasm validator to check types. The pass checks the instruction and block forms supported by the LeanExe encoder.

For an in-memory module, import `LeanExe.Optimization.Peephole` and use `LeanExe.Optimization.peepholes.run m`. Use `peepholes.runFile input` on bytes. The two soundness theorems are `peepholes_sound` and `peepholes_file`. The [renderer example](../../Verified/Examples/Lines/Optimize.lean) uses `Pass.compose` to run the allocation pass before the local rules. Its combined contract preserves the allowance for the returned bytes and the zero extra heap allowance for Choice's second caller, `putPicks`. The [composition check](../../tests/memory/OptimizeInputs.lean) compares the in-memory and file routes against separate invocations of the two tools.

## Rules and order

The [default pipeline](Peephole.lean) runs these groups once in order. Each traversal works right to left within a control frame. It descends into blocks, loops and both arms of conditionals up to 64 levels by default. Deeper bodies stay unchanged.

| Group | Example | Condition |
| --- | --- | --- |
| [Constant folding](Shorten.lean) | Two i64 constants followed by add, subtract or multiply become one constant | Arithmetic wraps at 64 bits. The pass also folds constant zero tests and i32 wraps. |
| [Branch simplification](Shorten.lean) | `i64.const 1` and `i64.eqz` expose a false `br_if` | A true branch becomes `br` and drops the rest of that frame. A final false guard leaves a nop to preserve zero-fuel behavior. |
| [Zero tests](Arithmetic.lean) | `i64.const 0` and `i64.eq` become `i64.eqz` | A preceding unsigned i32 extension can then disappear into `i32.eqz`. |
| [Local forwarding](Shorten.lean) | `local.set i` followed by `local.get i` becomes `local.tee i` | The indices must agree. Both parameters and local slots are covered. |
| [Strength reduction](Arithmetic.lean) | Multiply by 8 becomes shift left by 3 | The effective shift must reproduce the multiplier as a power of two. |

## Choosing a target cost

A 64-bit shift can take more instructions than a multiplication on M7. The in-memory `byCost` pass compares the original, all five groups, and `bodyPass compact` which omits strength reduction. Supply a function of type `Wasm.Module → Except String Nat`. For example, this version minimizes encoded bytes among those alternatives.

```lean
import LeanExe.Optimization.Peephole

open LeanExe.Optimization

def encodedBytes : Cost := fun m => (Wasm.Encoding.encode m).map ByteArray.size

def smallest := byCost encodedBytes
```

The [selector](Select.lean) also accepts an arbitrary list of passes with the `Equivalent` contract. Each sees the same original input. An unmeasurable baseline is an error. Failed or unmeasurable alternatives are skipped. Ties keep the input first, then favor the later candidate. `leastCost_sound` proves equivalence and a score no higher than the baseline or any successful measured alternative. Trying several backends or variants costs extra compilation time. The CLI uses the fixed five groups.

## Results on the checked files

The numbers below are file sizes in bytes from `make opt-verify`. Renderer inputs already have the allocation rewrite. The four scalar inputs are already memory-free.

| Wasm input | Before | After | Proof on the emitted output |
| --- | ---: | ---: | --- |
| RandomChoice | 4,079 | 3,971 | [Original and final render and putPicks contracts](../../tests/memory/OptimizedLines.lean) |
| RandomHistogram | 4,306 | 4,165 | [Original and final render contracts](../../tests/memory/OptimizedLines.lean) |
| Drone, whole module | 5,696 | 5,570 | [Module equivalence and trap-free compute with 2,251,064 bytes of available growth](../../tests/memory/OptimizedDrone.lean) |
| Drone.ceilSqrt | 260 | 253 | [Memory-free scalar entry](../../tests/memory/OptimizedScalar.lean) |
| GCD | 146 | 143 | Memory-free scalar entry |
| Fibonacci | 148 | 141 | Memory-free scalar entry |
| Packed literal loop | 160 | 155 | Memory-free scalar entry |

The [V8 checks](../../tests/memory/optimized.mjs) compare Drone against 116 reference terrains and 1,975 helper cases. They check allocator counts and final memory and count eliminated instruction patterns on all three larger modules. The [renderer tests](../../tests/memory/lines.mjs) still observe 69 allocations across 71 Choice calls and 70 across 70 Histogram calls. The instruction rules preserve these counts.

The [backend test](../../tests/memory/OptimizedBackends.lean) uses generated instruction list length as the cost. For memory-free entries, AArch64 gets a private fixed page at the backend handoff. The full planner uses a 64-page AArch64 configuration. Its 16-page minimum exceeds the current M7 generator's one-page area.

| Entry | M7 input | M7 selected | AArch64 input | AArch64 selected |
| --- | ---: | ---: | ---: | ---: |
| Packed literal loop | 315 | 300 | 155 | 148 |
| Fibonacci | 255 | 236 | 137 | 129 |
| Drone.ceilSqrt | 508 | 489 | 213 | 205 |
| Drone.compute | — | — | 4,482 | 4,372 |

M7 generated 306 instructions for the packed loop with all five groups. The selector chose the version without shifts. These measurements cover code generation only. They give no timing result or native image correctness theorem.

## Proof boundary and extension

[Equivalent](Bodies.lean) preserves module metadata, function signatures and frame layouts. For every entry index, host environment, caller store, argument list and fuel, it relates the complete interpreter results. The only permitted difference is the diagnostic string when both executions report invalid Wasm. Traps, fuel exhaustion and observable state must agree. [Transfer](../../Verified/Memory/Transfer.lean) carries existing scalar, heap and ownership theorems through this relation.

To add a [rule](Walk.lean), prove `SameCode` for every replacement and every remaining suffix. The [simulation](Simulation.lean) handles sequencing and nested control, including loop restarts. `Rewrite.correct` first relates unchanged instructions across modules with rewritten callees, using smaller fuel at calls, and then uses each local proof in the rewritten module. This covers recursive direct calls. See the [proof notes](../../VKB/entries/wasm-local-rewrites/README.md) and [rule tests](../../tests/memory/Peepholes.lean).

This contract rules out changing observable allocation, memory or addresses. Use a separate [pass contract](Pass.lean) for those optimizations. The interpreter theorem does not establish general Wasm typing preservation or the correctness of a downstream machine translation.
