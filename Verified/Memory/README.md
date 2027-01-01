# Removing allocation after Wasm generation

These experimental passes take a pure LeanExe `Wasm.Module` before relocation. They leave the source language, compiler and default output unchanged. The runtime in [the input](../../LeanExe/Runtime/Defs.lean) counts references, traverses children on release and reuses free blocks. The optimizations here remove specific temporary objects and discard unreachable runtime code. General heap programs still need the runtime.

| Operation | Accepted export | Result |
| --- | --- | --- |
| `--close` | A scalar function with only the supported integer and control operations | One function at index zero, with no imports, globals, table, linear memory, data or allocator |
| `--pack-loop` | A counted sum of a nonempty cyclic literal of up to eight bytes | The same single-export interface after replacing allocation, copying, load and release with arithmetic |
| `--leanexe-values` | A single literal lookup | All original exports and indices, with the selected body reading static memory |
| [`MemLines`](#writing-directly-into-the-result-across-calls) | `render` in the RandomHistogram or RandomChoice pure core | Write bytes into the result across calls, preserving public names and signatures |

Use `--close` and `--pack-loop` when one scalar export is the entire public computation. The allocation rewrites change allocator observations. Use them when clients preserve the static data and treat temporary storage and allocator counters as private. Outputs use fresh paths.

The [Wasm instruction optimizer](../../LeanExe/Optimization/README.md) can run after these passes or directly on compiled modules.  Its [five standard profiles](../../LeanExe/Optimization/corpus.md) and the optional [runtime profile](../../LeanExe/Optimization/README.md#runtime-profile) preserve the interface and allocation counters.  The [file proof generator](Optimized.lean) checks either canonical or [grouped local declarations](../../LeanExe/Optimization/README.md#grouped-local-declarations) against the same module and transfers the same call theorems.  `make opt-verify` checks instruction rewrites on both renderers after allocation elimination, on four scalar artifacts, and on the complete Drone planner.

[Transfer of library specifications](Master.lean) uses module equivalence to preserve the result relation, readiness, and heap bound.  `make opt-master` checks the [agreement of two generator exports](../../docs/performance/jump.md) on the decoded files.  In [`make perf-session`](../../docs/performance/reuse.md), the [proof of repeated calls](../../tests/TestSupport/WordSession.lean) combines the transferred bounds with the frame property to prove that the caller retains the same array and the heap pointer stays fixed.  The [batch proof](../../tests/TestSupport/Batch.lean) for [externally optimized files](../../docs/performance/translation.md#timing) accounts for fresh arguments before each call.

For [one proposed edit](../../docs/performance/translation.md#checking-one-export), `make translation-file` checks the change against O3 and transfers the registered source’s call specifications to the supplied Wasm file.  The [scope proof](../../tests/TestSupport/TranslationFile.lean) identifies the one changed function.  For [an ordered list of edits](../../docs/performance/translation.md#checking-an-ordered-list-of-edits), `make translation-chain` checks each intermediate module and [composes the proofs](../../tests/TestSupport/TranslationChain.lean) against one final file.

Sharing a reduction can change the amount of interpreter fuel a call needs.  [`make perf-numerical`](../../docs/performance/numerical.md) checks the O3 and replacement files against the same source functions and heap bounds.  The [fuel bounds](../../docs/performance/numerical.md#interpreter-fuel) depend on the dimensions and free-list length.  The separate [buffer entries](../../tests/TestSupport/Numerical/ReuseFiles.lean) take ownership of the destination and return an owned result without increasing the heap top.

## Running the passes

Run `make mem-verify` from the repository root with the pinned Lean toolchain, Node and wasm-tools. It builds the required modules with kernel checking enabled, checks the two renderers, audits both groups of modules with their imports, then runs the length, literal, file and Arm checks. It also resets a previous fast Lake configuration. The optional Linux x86-64 check uses a separate workspace.

`make mem-standalone` needs only Node. It uses [hand-assembled scalar fixtures](../../tests/memory/fixtures.mjs) and [allocating loops](../../tests/memory/packed.mjs) with a test allocator. It checks the independent byte-level implementations. This test cannot certify the Lean pass or any compiler-produced artifact.

`make mem-lengths` uses [typed test programs](../../tests/memory/Lengths.lean) and the real Wasm generator and allocator. It checks rejection at lengths zero and nine, validates the original and optimized Wasm at lengths one through eight, compares the output bytes to the independent oracle and executes both versions at counts 0 through 256. For the three-byte program the original performs 32,896 allocation and release pairs across these calls. The closed output is 160 bytes, down from 1,604 bytes including the original runtime. This test starts at the compiler’s typed expression representation. The file checks below start at the source examples.

From a checked `make build`, use `make mem-closed` with Node and wasm-tools. It emits the sources, rewrites them, compares the packed result with the in-memory transformation, validates the outputs, runs [the binary and arithmetic tests](../../tests/memory/closed.mjs) and audits [the file theorems](../../tests/memory/Closed.lean). The files are under `build/mem-closed/`. For example, with new destinations one can run the transformations separately.

```sh
lake env lean -j1 --run tools/Mem.lean --close ceilSqrt build/mem-closed/ceilSqrt-source.wasm sqrt-only.wasm
lake env lean -j1 --run tools/Mem.lean --pack-loop loop build/mem-closed/literals.wasm sum-only.wasm
```

The [Node extractor](../../tools/close-wasm.mjs) also works on its own for the scalar case. For example, run `node tools/close-wasm.mjs gcd input.wasm gcd-only.wasm`. It validates the input without instantiating it. Its restricted binary profile requires a module with no imports, start, tables or custom sections. It preserves the exact selected body and checks the resulting module. It does not pack loops.

## Verification scope

| Source | Output | What the checks cover |
| --- | --- | --- |
| [Drone planner](../../Demos/Drone/Verified.lean), `ceilSqrt` | `ceilSqrt.wasm` | Only the integer square-root entry. The arithmetic oracle tests the boundaries of every step through 2^32. |
| [Euclid](../../Library/Numerics/Arithmetic/Gcd/Compiled.lean), `gcd` | `gcd.wasm` | Tail recursion compiled to a loop, including unsigned high-bit inputs. |
| [Loops](../Examples/Loops.lean), `fib` | `fib.wasm` | Pair state and word overflow. |
| [Literals](../Examples/Literals.lean), `loop` | `loop.wasm` | One temporary per iteration disappears. Check the original counters and compare the results with the sum of repeating 65, 0, 255. |

The following sizes are for the files checked by `make mem-verify`. Each final file keeps one export. Only the loop removed an allocation from the selected entry.

| Entry | Input module | After packing, all exports | Single export |
| --- | ---: | ---: | ---: |
| Drone `ceilSqrt` | 5,696 B | — | 260 B |
| `gcd` | 1,461 B | — | 146 B |
| `fib` | 2,271 B | — | 148 B |
| Literals `loop` | 5,615 B | 5,498 B | 160 B |

Across the ten counts in the [loop regression](../../tests/memory/closed.mjs), the original made 69,792 allocation and release pairs. The packed module made zero during those calls and left memory unchanged. The separate 1,475-byte `loop-source.wasm` is the scalar proof witness. The optimizer reads `literals.wasm`.

The first three entries already perform scalar computation. [Inspection](Inspect.lean) walks the whole function, including cold branches and nested loops. It rejects ordinary and tail calls, global accesses and memory operations. [Portability](Portable.lean) compares executions across modules with the same fuel, store and locals. [Extraction](Close.lean) lifts that result to the entry and the encoded file. An entry theorem that varies the store in a single module could still depend on functions removed during extraction.

For the fourth entry, [the rewrite](Pack.lean) matches the complete function, both runtime declarations, the static byte range and the initial allocator globals. It reads the bytes from the module and packs them little-endian into a word. The original residue bounds the shift. The outer loop still performs one 64-bit addition per iteration. [The proof witness](../Examples/MemoryLoop.lean) is separate from the transformation. It relates the packed calculation to the original Lean definition for all inputs and checks the concrete input and output patterns against the compiler. The file checks compare the decoded result with that witness. The theorems `Pack.read_mod` and `Pack.loop_eq` prove the arithmetic for all accepted byte strings and all word inputs. The link to exact Wasm instructions and emitted bytes is specific to the three-byte example.

The file statements require the exact emitted bytes. A passing execution test alone does not check them. The unchanged source result, including word overflow, is the observation for the packed loop. The transformation may avoid an out-of-memory trap and changes allocation counters, contents of scratch memory and future allocation addresses.

## Writing directly into the result across calls

The [histogram](../../Demos/RandomHistogram/Compiled.lean) and [choice](../../Demos/RandomChoice/Compiled.lean) passes operate on the **complete pure cores**, before WASI assembly. Each changes the implementation of `render` and the writer it calls. Both take a borrowed array of words and return owned decimal text, one line per value. The caller still releases a nonempty result. Neither pass changes source definitions, runs the source compiler on the input, or installs itself in the default pipeline.

| Core | Original path | Rewritten path |
| --- | --- | --- |
| RandomHistogram | Grow a word vector with `appendLine` and copy low bytes | Measure ten lines, allocate the output and fill it through a private byte writer. Missing counts still read as zero. |
| RandomChoice | Allocate one word per character, call `putLine` and copy low bytes | Use `textSize`, allocate the output and share the existing `putLineBytes` with `putPicks`. Empty text needs no block. |

The [Wasm edit](LineCode.lean) resolves the named exports, rewrites instructions and repairs type and export tables. Histogram moves the public word helper from index 8 to 10. Choice exchanges the writers at 8 and 11 and [redirects the direct call](../../LeanExe/Optimization/DirectCalls.lean) from `putPicks`. Export names and signatures remain available. Consumers must resolve names again because indices and export order change. An enclosing command that already uses the old indices needs relinking.

### Running either pass

After a checked build, `make mem-lines` emits the original cores, exercises the in-memory passes and runs the [standalone tool](../../tools/MemLines.lean) on the binaries. The target validates the Wasm, compares both routes byte for byte, runs the [execution tests](../../tests/memory/lines.mjs) and checks [the exact files in Lean](../../tests/memory/Lines.lean). For separate invocations, choose fresh output paths.

```sh
lake env tests/verified/checked-env.sh lean -j1 --run tools/MemLines.lean histogram build/mem-lines/histogram-source.wasm counts.wasm
lake env tests/verified/checked-env.sh lean -j1 --run tools/MemLines.lean choice build/mem-lines/choice-source.wasm picks.wasm
```

In memory, import `Verified.Examples.Lines.Histogram` or `Verified.Examples.Lines.Choice` and use `Verified.Memory.Lines.Histogram.pass.run m` or `Verified.Memory.Lines.Choice.pass.run m`. The [file API](../../LeanExe/Optimization/File.lean) gives every pass a `runFile` operation on byte arrays. It rejects noncanonical input to avoid discarding sections on re-encoding. `Pass.file_sound` recovers both decoder results and the pass contract.

### What is verified

The [validator](../../LeanExe/Optimization/Validate.lean) checks the whole input against the original compiled core and the proposed output against a [separately compiled reference](../Examples/Lines/DirectLines.lean). The verified encoder round trip turns equal encodings into module equalities. The guards cover runtime code, all callees and exports. An extra no-op, a mismatched profile or a second application is rejected. Supporting another core requires a certificate for that core. The instruction builder alone carries no such guarantee.

[Projection through the writer and fold](../Examples/Lines/LinesProof.lean) relates the two representations even for out-of-range writes. The [call contract](LinePass.lean) connects both Wasm entries to the same existing demo specification under the usual ready-store, argument and space conditions. Each gets its own fuel and heap allowance. The result address, counters, scratch memory and future addresses can differ. The [Choice certificate](../Examples/Lines/Choice.lean) also covers the other user of the shared writer, with its moved output argument and zero heap-growth allowance.

For both cores the new allowance is just the [cost of the returned bytes](../Bytes/Cost.lean). For Choice, the old allowance exceeds this by exactly `8 * textSize + 56` bytes. For [Histogram](../Examples/Lines/Histogram.lean), the difference is at least 72 bytes per input and the new uniform upper bound is 264 bytes, down from 17,136. These numbers bound growth of the heap top. Reuse of free blocks can make actual growth smaller.

The file theorems `RenderFiles.histogram_sites` and `RenderFiles.choice_sites` also enumerate the direct call sites and their enclosing loop depths on the decoded outputs. From each renderer there is one site calling `alloc`, at depth zero. No writer, sizing helper or digit function reached from that path calls the allocator or `release`. The site may be skipped for empty output. Other public operations still have access to the runtime.

### Measurements on the emitted cores

These are cumulative `allocCount` deltas inside `render` in `make mem-lines` with Node 24.24.0 and wasm-tools 1.251.0. The test allocates inputs outside the measured calls and releases the outputs afterwards. It checks every byte against an independent decimal representation, checks that inputs are unchanged and balances all releases.

| Core | Renders | Allocations before | Allocations after | Wasm bytes before | Wasm bytes after |
| --- | ---: | ---: | ---: | ---: | ---: |
| RandomHistogram | 70 | 678 | 70 | 3,925 | 4,306 |
| RandomChoice | 71 | 140 | 69 | 4,184 | 4,079 |

Two Choice cases are empty. The largest has 8,192 words. After the whole Choice workload, including a 4,096-draw pipeline, linear memory occupied 25 pages before and 16 after, at 64 KiB per page. This is the final memory size, independent of the proved allowance for any single call. Histogram pays for an additional sizing scan and a private writer while retaining its public word helper. The tests do not measure elapsed time.

## In-memory and native consumers

The [Wasm pass interface](../../LeanExe/Optimization/Pass.lean) takes a contract, a proposition relating two Wasm modules. A successful `Pass.apply` returns the output together with evidence for that contract. `Pass.run` exposes the module alone, and `Pass.sound` recovers the contract from the success equation. The runtime does not carry the proof.

```lean
open Verified.Memory

def pipeline (name : String) := (packBody name).followedBy (closePass name)

example {m out : Wasm.Module} (h : (pipeline "loop").run m = .ok out) :
    ∃ mid, PackedEntry "loop" m mid ∧ ClosedEntry "loop" mid out :=
  (pipeline "loop").sound h
```

`PackedEntry` records the exact instruction pattern and static slice that were replaced. It leaves the entry indices, memory, and other functions in place. `ClosedEntry` compares the intermediate module's named function with the final module's entry zero on the same store at every fuel. The return-value argument for the original allocating program still needs the proof witness above. A pipeline that wants a single end-to-end relation can use `Pass.compose` with a proof that the two contracts imply that relation. This prevents silently extending equal-fuel or unchanged-store claims across an allocation rewrite.

The file test saves the intermediate module as `packed.wasm`. It checks that calls leave its whole memory and allocation counters unchanged and that the untouched `helper` still uses the allocator. The runtime disappears only after extraction.

Import `Verified.Memory.Pack` and call `Verified.Memory.packLoop m "loop"` or `Verified.Memory.closeExport m "fib"`. Both return `Except String Wasm.Module`. For an existing scalar function, `selectExport` also retains the old index and a `Leaf` witness. Use `entry.run_eq` for execution at equal fuel or `entry.implements` to transfer a scalar contract. The new index is always zero.

- `make mem-arm` passes the packed in-memory module to [two code generators](../../tests/memory/Backends.lean). The [M7 generator](../../LeanExe/M7/Gen.lean) can omit its area when the reachable functions use no globals or memory. A unary word function fits the step interface with an empty state.
- [AArch64](../../LeanExe/A64/Gen.lean) checks [areaOk](../../LeanExe/Area.lean) even for a scalar entry. `Leaf.areaOutput` supplies a single fixed, unexported page at that handoff. The file remains memory-free. Both Arm generators already follow calls from the entry, so dropping unreachable allocator functions alone may save no native instructions.
- `make mem-x86` is an optional Linux compile, link and execution check using the separate x86 workspace. The [object writer](../../x86/DirectX86/Object.lean) accepts zero memory pages. Existing proofs for the old entry indices and image layout still need retargeting.

These native checks exercise integration. They supply no native image theorem. For mixed modules with live calls, the next step is to retain the reachable functions, remap call indices and carry the callee contracts through the remapping.

## Removing the allocation for a literal lookup

The accepted function takes a word index and returns the byte at that index in a nonempty literal, or zero outside the literal. Its entire body must match the compiler's lowering of that expression.

The new body compares the full unsigned index, reads the byte directly from static memory when in range, and returns a word. It has no calls, stores, scratch locals, growth or dynamic allocation. It keeps the original function index and signature. Callers such as `helper` still call that index. The module retains its allocator, destructor and public memory.

### Run the regression

From a checked build, run `make mem-literals`. The target uses Lean, Node and wasm-tools. It runs the [recognizer tests and axiom reports](../../tests/memory/Literals.lean), emits the [literal example](../Examples/Literals.lean), rewrites `lookup`, validates the result and [compares repeated calls](../../tests/memory/lookup.mjs) through both `lookup` and `helper`. The expected values are independent of the old implementation. Each original call allocates and releases once. The optimized calls must leave the counters and the entire memory unchanged.

For an existing pure module, use a fresh destination path.

```sh
lake env lean -j1 --run tools/Mem.lean --leanexe-values lookup input.wasm output.wasm
wasm-tools validate output.wasm
```

The [file command](../../tools/Mem.lean) requires a canonical encoding and a unique named function export. Re-encoding the input must reproduce the original bytes because the decoder skips custom sections. The command refuses to overwrite a file. Only use it on compiler-generated modules with a known client contract. It does not establish that an arbitrary input is valid Wasm or that every caller respects the contract.

### Interface and limits

The [module pass](Optimize.lean) takes a `Wasm.Module` and a function index. Use `Verified.Memory.lookupPass` for composition, `Verified.Memory.optimize` for the module alone, or `Verified.Memory.plan` for a witness with an `output` field. From a successful module result, `optimize_runs` recovers the witness and the static-read guarantee. Its `Plan.stored` field ties the literal to the source data segment. The first two constants suggest an address and length. The pass checks the static range and initial globals, extracts the literal, and regenerates the function with `bodyFunction`. The [matcher](Match.lean) compares declarations and successful program encodings. The decoder supplies the equality argument. The plan records equality to the complete generated function and the runtime layout.

The [load rule](LiteralGet.lean) and [entry statements](Correct.lean) distinguish three obligations.

- The proposed call result in `Plan.runs` requires the literal bytes to be present at call time. It specifies the entire final store and has no free-space premise.
- `Plan.implementsStatic` uses the protected pool and the offset of the selected literal. `Plan.encodedRuns` relates a successful output encoding to its decoded module under the decoder's local limit.
- `Plan.other` gives the unchanged declarations at other indices. A caller's correctness proof still needs to use the new callee contract. The input module's old proof package cannot simply be attached to the new bytes.

Clients may observe different allocator counters, scratch bytes and future addresses. A call can succeed where the temporary would have exhausted memory. The value contract assumes the client preserves the literal pool and treats allocation details as private. A client that observes those effects must retain the original module.

The pass refuses imports, altered runtime functions, modified lookup bodies and missing or truncated static ranges. A literal returned as an owned value must still be copied. This first rule does not handle reads inside a larger body, change WASI compaction or remove the allocator from a closed module.

## Proof notes

The [development journal](journal.md) records the proof strategy and verification runs. The VKB entries on [narrowing a writer](../../VKB/entries/narrow-array-writer/README.md), [packing short literals](../../VKB/entries/short-literal-word/README.md), [reading a static literal](../../VKB/entries/static-literal-read/README.md), and [moving a Wasm entry](../../VKB/entries/wasm-entry-dependencies/README.md) cover the relevant memory and control-flow lemmas.
