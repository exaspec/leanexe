# Verified Wasm instruction optimization

The optimizer rewrites function bodies in a LeanExe Wasm module.  It accepts the compiler's output or the result of [allocation elimination](../../Verified/Memory/README.md), in memory or as a canonical file.  A [proof of equivalence](Bodies.lean) covers every function, including unexported callees.

A [private optimization VKB](../../docs/performance/optimization-vkb.md) can guide a search outside the built-in profiles.  For [one externally optimized export](../../docs/performance/translation.md#checking-one-export), `make translation-file` constructs a proof from the module name, export, rule, and proposed Wasm file.  [`make translation-chain`](../../docs/performance/translation.md#checking-an-ordered-list-of-edits) reconstructs an ordered composition from one final file.  `make translation-check` checks [four examples](../../docs/performance/translation.md#examples), including a file with two changed functions.  The [VKB entry](../../VKB/entries/wasm-file-pairs/README.md) describes the proofs.  The [fold comparison](../../docs/performance/translation.md#timing) and [seven arithmetic examples](../../docs/performance/trials.md) use O3 and runtime as baselines.

## Standard profiles

After `make build`, `make opt-check OPT=2` emits and verifies every registered module
at O2 and runs its Wasmtime cases.  `make opt-replay OPT=2` repeats the kernel check on each file proof,
audits its dependencies, compares the byte literal with the file, and checks the general and transferred statements against their sources.
`make opt-check-randomHistogram OPT=2` checks Histogram alone.  The standalone `make opt-smoke-verify` builds and verifies ten examples.

The [file proof](../../Verified/Memory/Optimized.lean) checks the encoding of each
rewritten function separately, assembles the bytes, and compares them with the file.
The [proof generator](../../docs/verified-manual.md#optimized-wasm) transfers matching
call theorems with their original premises and postconditions.  The separate import
`Verified.Memory.Master` transfers a [library specification](../../docs/performance/masters.md)
and the initial heap requirements.  `make opt-master` checks the [generator proofs](../../docs/performance/jump.md).
After all five standard runs,
`make opt-corpus` compares the files with the in-memory results and checks the
[proof, execution, and allocation counts](corpus.md).

| Make option | CLI | Work performed |
| --- | --- | --- |
| `OPT=0` | `-O0` | Reproduce the canonical bytes |
| `OPT=1` | `-O1` | Apply local instruction rules |
| `OPT=2` (default for registry targets) | `-O2` | Add bounds and loop rewrites, unsigned ranges, array header analysis, and read reuse |
| `OPT=3` | `-O3` | Add guarded loops and direct call specialization, which can increase code size |
| `OPT=s` | `-Os` | Minimize encoded length over the original and nine recipes |

In Lean, `import LeanExe.Optimization.Profile` provides
`LeanExe.Optimization.Level.O2.pass.run m` for a module and
`LeanExe.Optimization.Level.O2.pass.runFile bytes` for its canonical encoding.
The [profile theorems](Profile.lean) `Level.sound` and `Level.fileSound` prove
equivalence for the two interfaces.  `Level.sizeMinimum` proves minimal encoded
size for Os within its candidate set.  The older `--smallest` mode considers
seven recipes plus the original.

All five profiles preserve call behavior, including the allocation counters.
The separate allocation passes require stronger assumptions about callers.

## Runtime profile

`OPT=runtime` adds two optimizations to O3.  The [integer loop analysis](IntegerLoops.lean) extends the proofs that an instruction preserves a local slot and leaves the store unchanged.  For example, a comparison in insertion sort uses `i32.eqz`.  Proving that this instruction preserves the saved length and pointer allows [the loop rule](ArrayRange.lean) to remove one header load and comparison per pair.  The same rule applies to product and exclusive or.  It checks the whole iteration, including writes after the read.

The [call rule](IntegerCalls.lean) specializes a multiply-add, a wrapper that supplies constants to a multiply-add, and three successive shifts and exclusive ors.  It checks both bodies for the wrapper and both absolute function indices against the import table.  The shifts reuse the caller’s input slot only if the caller writes the result back to it.  A result block for each call preserves the interpreter’s fuel requirement.  The [traversal](Context.lean) applies these rules inside loops, including branches and blocks nested in the loop.

```sh
make opt-check OPT=runtime
make opt-replay OPT=runtime
make runtime-report
lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean -Oruntime input.wasm result.wasm
```

`runtime-report` compares completed O2, O3, and runtime checks.  It checks the proof inventories, execution results, and allocation counters against O2, then compares all three directories with the in-memory transformations.  The [Wasmtime measurements](../../docs/performance/runtime.md) cover the 23 exports whose bodies differ from O3.  [`make perf-levels OPT=runtime`](../../docs/performance.md#comparing-execution-across-profiles) covers five, and `make perf-extra` covers the other 18.

In Lean, `Level.runtime.pass.run m` and `Level.runtime.pass.runFile bytes` use the same [equivalence proofs](Profile.lean) as the standard levels.  The Os candidate list stays fixed.

## Grouped local declarations

`GROUP_LOCALS=1` selects a [file encoding](../Encoding/README.md#grouped-locals) for any profile.  Each run of adjacent locals of one type uses one declaration with a count.  The kernel checks the exact bytes and proves that they decode to the module selected by the profile.  The input must use the canonical encoding.  At O0 this option changes only the local declarations and their enclosing length fields.  Os still selects a recipe by the canonical size, then groups locals in the selected module.

```sh
make opt-check-drone OPT=2 GROUP_LOCALS=1
lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean --group-locals -O2 input.wasm grouped.wasm
```

The first command writes `build/grouped/O2/drone.wasm` and checks its proof and cases.  The second writes a new file.  For a module in memory, `Wasm.Encoding.Grouped.encode m` returns the bytes.  For a file, `Level.O2.pass.runFileWith .grouped input` has the same equivalence guarantee as the standard writer by [`Pass.fileWith_sound`](File.lean).

[`Grouped.locals_minimal`](../Encoding/GroupedSize.lean) proves that the local declarations have minimum length for the given sequence of numeric and vector types.  [`Pass.grouped_size`](File.lean) proves that whenever a pass writes a standard file, the same pass with grouped locals succeeds, decodes to the same module, and uses at most as many bytes.  The [corpus comparison](../../docs/performance/grouped.md) found a reduction of 18.35% at O2, with identical instruction bytes in each pair.  The [measurement commands](../../docs/performance.md#grouped-local-declarations) compare both writers on the same inputs.

## Command line and individual passes

After a checked build, [the command-line tool](../../tools/Optimize.lean) takes one optional mode and one or more pairs of input and output paths.  Each output path must be new.

```sh
lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean -O2 input.wasm output.wasm
wasm-tools validate output.wasm
```

The [file adapter](File.lean) requires byte-for-byte re-encoding of the input to avoid losing custom sections.  The pass checks supported instructions and block forms.  `wasm-tools validate` checks types.  The [registry targets](../../docs/verified-manual.md#optimized-wasm) also check proofs against the emitted bytes.

Without a flag the tool runs the local rules.  The following modes select individual stages independently of the standard profiles.

| Mode | Cumulative work | In-memory pass in [Advanced.lean](Advanced.lean) |
| --- | --- | --- |
| Default | Five local rule groups | `peepholes` |
| `--bounds` | Remove proved redundant guards, then forward newly adjacent locals | `bodyPass checkedBounds` |
| `--loops` | Fold nonzero literal guards and move invariant assignments out of counted loops | `bodyPass prepare` |
| `--ranges` | Use array length and unsigned interval facts to remove repeated reads and simplify tests | `ranges` |
| `--alias` | After ranges, reuse equal reads and guard loops with bounded writes | `aliases` |
| `--advanced` | After ranges, specialize direct calls to recognized arithmetic helpers | `advanced` |
| `--smallest` | Select by encoded size across the original, both local variants and the five added stages | `smallest` |

`make opt-verify` builds and audits the optimizer and checks these stages on the renderers, four scalar examples, and the complete Drone planner.  The following commands use the planner file that the square root extraction test writes.

```sh
lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean --ranges build/mem-closed/ceilSqrt-source.wasm ranges.wasm
lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean --advanced build/mem-closed/ceilSqrt-source.wasm specialized.wasm
lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean --smallest build/mem-closed/ceilSqrt-source.wasm small.wasm
```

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

## Beyond adjacent instructions

[Fixed guards](Bounds.lean) require strict unsigned inequality between literal sizes. The [counted loop rule](Range.lean) uses a copy of the length and a loop exit on `index ≥ bound` to prove an inner `index < length` test. The [stability check](Stable.lean) covers the slots on the way to the test and both copies of the bound through the entire iteration. A write on a back edge invalidates the argument. Unsupported instructions also prevent the proof. The selected arm remains in a block at the same control depth. The actual Wasm load still traps on an invalid address.

[Loop motion](Motion.lean) moves a literal assignment to a guarded preheader only when its slot is distinct from the counter and bound and the remaining body preserves it. Repeating the exit test keeps the slot untouched on a zero-trip loop. [Divisor normalization](Hoist.lean) exposes this pattern for division by 10 in both renderers. The extra entry test means short loops can do more work.

[Call specialization](Specialize.lean) recognizes two normalized helper bodies computing `(x % d) * a` and `x + (y / d) * a` on unsigned 64-bit values. It checks the signature, body, local operands, imported index range and nonzero divisor. Producing the divisor in nested result blocks preserves the original interpreter fuel depth. Helper functions remain available to other callers. The [contextual proof](Context.lean) first justifies the edit against the original callees and then transports the result across the changed module. Import `LeanExe.Optimization.Advanced` for `advanced.run`, `advanced.runFile`, `advanced_sound` and `advanced_file`.

## Range analysis

Import `LeanExe.Optimization.Advanced` and use `ranges.run m` or `ranges.runFile bytes` in the `LeanExe.Optimization` namespace. The theorems `ranges_sound` and `ranges_file` cover the module and byte interfaces. Two analyses run in order after loop motion.

1. [Array bounds](ArrayRange.lean) relate an initial successful header load to a saved length. Inside a counted loop, passing the exit test proves that the current unsigned index is below that length. The optimizer checks that neither the pointer nor the saved length can change and that the index survives up to the repeated check. A [read-only check](ReadOnly.lean) covers the entire iteration, following internal calls into their bodies. This includes effects after the element read that could change the next iteration. The transformation replaces the redundant header load and comparison with a true flag. It keeps the first header load and the element load.
2. [Forward analysis](Flow.lean) tracks closed [unsigned i64 intervals](Interval.lean) for locals and a prefix of the stack. It handles literals, copies, zero extension, addition, subtraction, multiplication, unsigned division and remainder, and bitwise AND. Possible wrap in arithmetic widens the result to the full range. Division and remainder facts apply only if the instruction succeeds. A call discards stack facts and preserves local facts. Each control frame starts with unknown facts. Unmodeled instructions clear the state. [Folding](RangeFold.lean) uses the facts to simplify tests and guards, including the flag from the first step.

For example, `3 * (x % 10) + 2` is in [2, 29] for any unsigned input. A guard rejecting values at least 30 can disappear. A guard rejecting 29 must stay. A positive lower bound by itself cannot justify taking a branch after an i32 wrap because 2^32 wraps to zero. The [kernel tests](../../tests/memory/Intervals.lean) cover these cases.

The read-only check declines imported or unresolved calls, stores and unsupported instructions. It also stops at a combined control and call depth of 12. Local stability checks stop at depth 8. These conservative limits affect which rewrites fire. The equivalence theorems hold for every execution fuel.

## Alias analysis

Use `--alias` on a canonical LeanExe module. The in-memory entry is `aliases.run m` and the file entry is `aliases.runFile bytes`. Import `LeanExe.Optimization.Advanced` for these passes and their theorems `aliases_sound` and `aliases_file`. Both the alias and arithmetic specialization stages start from the range stage. To run the alias stage on the allocation-optimized renderer, use a fresh output path.

```sh
lake env tests/verified/checked-env.sh lean -j1 --run tools/Optimize.lean --alias build/mem-lines/histogram.wasm histogram-alias.wasm
wasm-tools validate histogram-alias.wasm
```

Histogram saves the source length, allocates and clears ten buckets, then calls `countWord` for each input. The allocator could overwrite the original header. A bucket store could change it again on a later iteration. The [loop rewrite](Version.lean) handles the two effects separately.

1. Prove that memory cannot shrink between the successful initial read and loop entry. Check that initialization preserves the source pointer and length slots. Read the header once more after initialization and compare it with the saved length.
2. Infer a [write summary](Bucket.lean) from a direct callee's signature and decoded instructions. Its unsigned remainder bounds the bucket index by a nonzero constant `n`, and the helper returns the original destination. The [loop checker](LoopEffect.lean) verifies the surrounding instructions, including those after the call.
3. Require `8 * (n + 1) < 2^32` at compile time. Test `u32(source - destination) >= 8 * (n + 1)` at loop entry. This [sufficient separation test](Alias.lean) excludes even a one-byte overlap of a bucket write with the eight-byte source header, including across a wrapped address. It permits overlap with source elements because the loop still reads each element at its original point.
4. Replace the outer block with a conditional at the same control depth. If both tests pass, the saved length justifies the inner comparison on every iteration. Otherwise execute the original loop. Unrecognized callees, unstable slots and unknown effects prevent versioning. No export name, function number or allocator freshness promise is required.

[Read reuse](Reuse.lean) also forwards an earlier header value while both slots and the store are stable. In `Drone.floorAt` this preserves the first header load and the checked element access. In `release` the successful adjacency test fixes the size of a block including its metadata. Subtracting its address from the neighbor address recovers that size without rereading the same cell.

The [kernel tests](../../tests/memory/Alias.lean) cover rejected call targets, writes, slot changes and mismatched field offsets. The [execution tests](../../tests/memory/aliases.mjs) use overlapping inputs, wrapped pointers, changed headers and traps. They compare the original and instrumented files on results, allocator counters and all linear memory.

## Choosing a target cost

A 64-bit shift can take more instructions than a multiplication on M7. The in-memory `byCost` pass compares the original, all five groups, and `bodyPass compact` which omits strength reduction. Supply a function of type `Wasm.Module → Except String Nat`. For example, this version minimizes encoded bytes among those alternatives.

```lean
import LeanExe.Optimization.Peephole

open LeanExe.Optimization

def encodedBytes : Cost := fun m => (Wasm.Encoding.encode m).map ByteArray.size

def smallestLocal := byCost encodedBytes
```

The [selector](Select.lean) also accepts an arbitrary list of passes with the `Equivalent` contract. Each sees the same original input. An unmeasurable baseline is an error. Failed or unmeasurable alternatives are skipped. Ties keep the input first, then favor the later candidate. `leastCost_sound` proves equivalence and a score no higher than the baseline or any successful measured alternative. Use `chooseStage cost` to include the five additional stages. Trying several backends or variants costs extra compilation time.

## Results on the checked files

These sizes in bytes come from `make opt-verify`.  The renderer inputs already have the allocation rewrite, and the four scalar inputs are memory-free.  The [five-profile comparison](corpus.md#encoded-size) starts from the canonical compiler output.

| Wasm input | Before | Default | Proof on the emitted output |
| --- | ---: | ---: | --- |
| RandomChoice | 4,079 | 3,971 | [Original and final render and putPicks contracts](../../tests/memory/OptimizedLines.lean) |
| RandomHistogram | 4,306 | 4,165 | [Original and final render contracts](../../tests/memory/OptimizedLines.lean) |
| Drone, whole module | 5,696 | 5,570 | [Module equivalence and trap-free compute with 2,251,064 bytes of available growth](../../tests/memory/OptimizedDrone.lean) |
| Drone.ceilSqrt | 260 | 253 | [Memory-free scalar entry](../../tests/memory/OptimizedScalar.lean) |
| GCD | 146 | 143 | Memory-free scalar entry |
| Fibonacci | 148 | 141 | Memory-free scalar entry |
| Packed literal loop | 160 | 155 | Memory-free scalar entry |

The [stage tests](../../tests/memory/advanced.mjs) check the instruction changes and compare the chosen bytes. The Lean file proofs cover every column, reusing a proof by byte equality for identical files. The renderer proofs start at the compiler output before allocation elimination.

| Module | Default | Bounds | Loops | Ranges | Advanced | Alias | Smallest |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| RandomChoice | 3,971 | 3,965 | 3,945 | 3,928 | 3,928 | 3,914 | 3,914 |
| RandomHistogram | 4,165 | 4,145 | 4,125 | 4,121 | 4,121 | 4,187 | 4,121 |
| Drone | 5,570 | 5,542 | 5,512 | 5,477 | 5,529 | 5,459 | 5,459 |

The bounds stage removes one parser test in each renderer, one fixed size guard in Histogram and two in Drone. The loop stage moves the divisor assignment out of each renderer's digit loop and simplifies constant divisor tests in Drone. Specialization removes five of six calls to Drone's speed and altitude helpers. The remaining site lacks the required local operands. The size selector avoids the 52-byte growth.

The range stage removes a header reload, comparison and fallback branch per iteration from `Choice.textSize` and `Drone.validHeights`. The call to `digitCount` passes the read-only check. Histogram's `countWord` can write memory, so the corresponding guard remains. Intervals also remove three divisor guards in Drone and shorten two masked tests in each module's release routine. The [stage checks](../../tests/memory/advanced.mjs) exercise header and element traps separately and check long arrays with an invalid last element.

The [load counter](../../tests/memory/range-loads.mjs) instruments temporary copies in memory and checks their results against the original files. It counts `i64.load` instructions executed directly in the named function. Each loop reads one header before entry and saves one load per element. On 2,048 elements, each function executed 2,049 loads compared with 4,097 at the loop stage. Across the 116 reference terrains, `validHeights` executed 3,676 loads compared with 7,236. These are measured Wasm instruction counts. The kernel proofs use the uninstrumented files.

The alias stage adds 66 bytes to Histogram compared with ranges, so the size selector keeps the range file. On disjoint input of length `k`, the Histogram caller executes `k + 2` word loads instead of `2k + 1`. Empty input costs one extra load and one element breaks even. The fallback costs one extra load. Counts exclude callees and do not measure elapsed time.

| Executed i64 loads in the named function | Ranges | Alias |
| --- | ---: | ---: |
| Histogram, 2,048 disjoint input elements | 4,097 | 2,050 |
| Drone.floorAt, 2,048 in-range calls | 6,144 | 4,096 |
| Drone.floorAt inside compute, all 116 reference terrains | 18,806,130 | 12,537,420 |
| One release joining both neighbors, each demo | 13 | 11 |

The [V8 checks](../../tests/memory/optimized.mjs) compare Drone against 116 reference terrains and 1,975 helper cases. They check allocator counts and final memory and count eliminated instruction patterns on all three larger modules. The [renderer tests](../../tests/memory/lines.mjs) still observe 69 allocations across 71 Choice calls and 70 across 70 Histogram calls. The instruction rules preserve these counts.

The [backend test](../../tests/memory/OptimizedBackends.lean) uses generated instruction list length as the cost. For memory-free entries, AArch64 gets a private fixed page at the backend handoff. The full planner uses a 64-page AArch64 configuration. Its 16-page minimum exceeds the current M7 generator's one-page area.

| Entry | M7 input | M7 selected | AArch64 input | AArch64 selected |
| --- | ---: | ---: | ---: | ---: |
| Packed literal loop | 315 | 300 | 155 | 148 |
| Fibonacci | 255 | 236 | 137 | 129 |
| Drone.ceilSqrt | 508 | 489 | 213 | 205 |
| Drone.compute | — | — | 4,482 | 4,235 |

M7 generated 306 instructions for the packed loop with all five groups. The selector chose the version without shifts. For the planner the AArch64 generator produced 4,372 instructions with local rules, 4,362 after bounds elimination, 4,323 after the loop stage, 4,272 with range analysis, 4,281 with specialization and 4,235 with alias analysis. The selector chose the alias stage. These measurements cover code generation only. They give no timing result or native image correctness theorem.

## Proof boundary and extension

[Equivalent](Bodies.lean) preserves module metadata, function signatures and frame layouts. For every entry index, host environment, caller store, argument list and fuel, it relates the complete interpreter results. The only permitted difference is the diagnostic string when both executions report invalid Wasm. Traps, fuel exhaustion and observable state must agree. [Transfer](../../Verified/Memory/Transfer.lean) carries existing scalar, heap and ownership theorems through this relation.

To add a [rule](Walk.lean), prove `SameCode` for every replacement and every remaining suffix. The [simulation](Simulation.lean) handles sequencing and nested control, including loop restarts. `Rewrite.correct` first relates unchanged instructions across modules with rewritten callees, using smaller fuel at calls, and then uses each local proof in the rewritten module. This covers recursive direct calls. See the [proof notes](../../VKB/entries/wasm-local-rewrites/README.md) and [rule tests](../../tests/memory/Peepholes.lean).

Changing the loop structure can change the fuel at which a call finishes.  The [numerical replacements](../../docs/performance/numerical.md#interpreter-fuel) share the reductions in normalization and pair columns in matrix-vector multiplication.  Each decoded file has a proof of the original result and heap bounds at sufficient fuel.  Both proofs allow the same class of traps when space runs out.  The [VKB entry on export replacement](../../VKB/entries/wasm-export-replacement/README.md) explains the proof.

Changes to observable allocation, memory, or addresses require a separate [pass specification](Pass.lean).  Wasm typing and downstream machine translation each require their own proofs.
