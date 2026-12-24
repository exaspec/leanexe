# Removing the allocation for a literal lookup

This experimental pass rewrites one pure LeanExe function at a time, before WASI relocation. The source language and default compiler output stay unchanged. The accepted function takes a word index and returns the byte at that index in a nonempty literal, or zero outside the literal. Its entire body must match the compiler's lowering of that expression.

The new body compares the full unsigned index, reads the byte directly from static memory when in range, and returns a word. It has no calls, stores, scratch locals, growth or dynamic allocation. It keeps the original function index and signature. Callers such as `helper` still call that index. The module retains its allocator, destructor and public memory.

## Run the regression

From a checked build, run `make mem-literals`. The target uses Lean, Node and wasm-tools. It runs the [recognizer tests and axiom reports](../../tests/memory/Literals.lean), emits the [literal example](../Examples/Literals.lean), rewrites `lookup`, validates the result and [compares repeated calls](../../tests/memory/lookup.mjs) through both `lookup` and `helper`. The expected values are independent of the old implementation. Each original call allocates and releases once. The optimized calls must leave the counters and the entire memory unchanged.

For an existing pure module, use a fresh destination path.

```sh
lake env lean -j1 --run tools/Mem.lean --leanexe-values lookup input.wasm output.wasm
wasm-tools validate output.wasm
```

The [file command](../../tools/Mem.lean) requires a canonical encoding and a unique named function export. Re-encoding the input must reproduce the original bytes because the decoder skips custom sections. The command refuses to overwrite a file. Only use it on compiler-generated modules with a known client contract. It does not establish that an arbitrary input is valid Wasm or that every caller respects the contract.

## Interface and limits

The [module pass](Optimize.lean) takes a `Wasm.Module` and a function index. Use `Verified.Memory.optimize` for the module alone or `Verified.Memory.plan` for a witness with an `output` field. The first two constants suggest an address and length. The pass checks the static range and initial globals, extracts the literal, and regenerates the function with `bodyFunction`. The [matcher](Match.lean) compares declarations and successful program encodings. The decoder supplies the equality argument. The plan records equality to the complete generated function and the runtime layout.

The [load rule](LiteralGet.lean) and [entry statements](Correct.lean) distinguish three obligations.

- The proposed call result in `Plan.runs` requires the literal bytes to be present at call time. It specifies the entire final store and has no free-space premise.
- `Plan.implementsStatic` uses the protected pool and the offset of the selected literal. `Plan.encodedRuns` relates a successful output encoding to its decoded module under the decoder's local limit.
- `Plan.other` gives the unchanged declarations at other indices. A caller's correctness proof still needs to use the new callee contract. The input module's old proof package cannot simply be attached to the new bytes.

Clients may observe different allocator counters, scratch bytes and future addresses. A call can succeed where the temporary would have exhausted memory. The value contract assumes the client preserves the literal pool and treats allocation details as private. A client that observes those effects must retain the original module.

The pass refuses imports, altered runtime functions, modified lookup bodies and missing or truncated static ranges. A literal returned as an owned value must still be copied. This first rule does not handle reads inside a larger body, change WASI compaction or remove the allocator from a closed module.
