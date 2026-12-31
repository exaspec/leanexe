# Verified WASM encoding

## Interface

`LeanExe.Encoding` defines the encoder.  `Wasm.Encoding.encode` accepts a
`Wasm.Module` and returns `Except String ByteArray`, and
`Wasm.Encoding.writeModule path module` writes a successful result and raises an
I/O error if encoding fails.  [`Decode.lean`](Decode.lean) defines the decoder,
`Wasm.Encoding.decode`, which is part of the trusted base and defines the
meaning of the bytes, and [`RoundTrip.lean`](RoundTrip.lean) relates the two.  The verified
compiler checks encoder success when it generates a module and applies
`decode_encode` in its [bytes theorems](../../Verified/Reflect/Command.lean).

The [Wasm optimizer's file interface](../Optimization/File.lean) requires the
decoded input to re-encode byte for byte.  This check prevents a rewrite from
discarding custom sections that the decoder skips.  The [optimized file proof](../../Verified/Memory/Optimized.lean)
checks the rewritten encoding one function at a time and uses `decode_encode`
to identify the module that the output bytes represent.

| Theorem | Statement |
| --- | --- |
| `encode_correct` | Every successful result satisfies `Encodes` for the input module. |
| `encode_complete` | Every input satisfying `Ready` succeeds and satisfies `Encodes`. |
| `encode_valid_complete` | `Ready` and `Spec.Validity.Module` imply success, representation, and `ValidBinary`. |
| `encode_behavior` | `Ready`, `Spec.Validity.Module`, and any property of the input module imply an encoding representing a module with that property. |
| `decode_encode` | `decode` reads every successful encoding of a module whose functions have at most `Decoder.maxLocals` locals back as that module. |
| `round_trip` | For such a module whose encoding evaluates to success, `encode` succeeds and the decoder returns the module.  The WASI examples of `Verified/` and the table-profile proofs use it. |

`Ready` states the representable shapes and the format's size bounds.  It
checks function type indices against the preserved type table, numeric and vector
value types, the instruction forms below, UTF-8 byte counts, vector counts, local
counts, and body and section sizes.  Its size functions count the specified
output form independently of module encoder success.

`Spec.Validity.Module` states WASM typing, memory limits, resolved
function signatures, export bounds, and distinct export names.  Its shape
condition also fixes the admitted table and table-export profile.  `ValidBinary`
means that the binary represents a module satisfying this predicate.
Validity and application behavior remain input proof obligations.  The encoder
preserves the represented module, so the composition theorem applies to an
existing behavioral theorem about that module.

## Representation and specification

The grammar in [the specification directory](Spec) imports Talos syntax and
Lean's core library.  It defines binary relations without calling the encoder.
These definitions and their correspondence with the published WASM rules form
the trusted specification.  Lean checks proofs relative to those definitions.
The [binary specification review](BinaryReview.md) and
[typing specification review](ValidityReview.md) record the rule comparisons,
source revisions, and theorem premises.  The binary review also records
discrepancies in the cited Core 3 snapshot's UTF-8 formulas and integer aliases,
with the authoritative references used to resolve them.

| Part | Official rules | Lean definition |
| --- | --- | --- |
| Integers, vectors, and names | [Binary values](https://webassembly.github.io/spec/core/binary/values.html), [lists](https://webassembly.github.io/spec/core/binary/conventions.html#lists) | `Spec.Values` |
| Numeric, vector, and function types, limits | [Binary types](https://webassembly.github.io/spec/core/binary/types.html) | `Spec.Types` |
| Instructions and control delimiters | [Binary instructions](https://webassembly.github.io/spec/core/binary/instructions.html) | `Spec.Instructions` |
| Sections and complete modules | [Binary modules](https://webassembly.github.io/spec/core/binary/modules.html) | `Spec.Modules` |
| Typing and module validity | [Instruction validation](https://webassembly.github.io/spec/core/valid/instructions.html), [module validation](https://webassembly.github.io/spec/core/valid/modules.html) | `Spec.Validity` |

The encoder accepts the compiler's scalar types `i32`, `i64`, `f32`, and `f64`,
integer and floating-point operations, direct calls, function imports,
integer globals, exports, and one optional 32-bit memory.  Functions
may return multiple values.  Structured controls have zero parameters and
zero or one result, with matching explicit Talos annotations.

A Wasm module can also use `v128` parameters, results, locals, and block
results.  The [SIMD test](../../tests/decoder/Simd.lean) checks the
instruction bytes, typing, and round trip for `f64x2.add`, `f64x2.sub`,
`f64x2.mul`, `v128.load`, `v128.load64_splat`, and `v128.store`.
The source compiler emits scalar instructions.

The optional WASI table profile admits exactly one empty 32-bit nullable
`funcref` table with minimum zero and no maximum.  It requires exactly the
table export `__indirect_function_table` at index zero.  Table-free modules
have no table exports.  Both encoder and decoder reject other table shapes
or table-export arrangements.  Element segments and indirect calls remain
outside this profile.  The [pinned WASI application ABI](https://github.com/WebAssembly/WASI/blob/fae981bae14809d91f9bc2d63852d461f331d161/application-abi.md)
requires the export for applications that call WASI.

The encoder retains duplicate and unused type entries and declared function
type indices.  Function imports select the first matching signature in that
table.  The canonical encoder uses a one-element declaration group for each local.  Memory instructions
use alignment zero, which is a valid alignment hint for every emitted load and
store.  Every conditional includes an explicit `else`.  The module contains
the type, import, function, memory, global, export, and code sections, including
empty sections, and a data section when the memory has data segments.  Each
data segment is active, in memory 0, at an `i32.const` offset.  These choices
select permitted binary forms.

The table profile adds section 4 between the function and memory sections.
Its bytes are `04 04 01 70 00 00`: section id, payload length, table count,
nullable `funcref`, limits flag, and minimum.  The table-free path omits that
section.  The checked-parts encoder retains
six section parts for table-free modules and appends the table section as a
seventh part for the WASI profile.  Assembly places that part in section order.

The accepted Talos metadata includes canonical function `gcTypes`, integer
global initializers with matching declared types and constant `sourceInit`,
and data segments with Talos's default metadata: memory index 0, no offset
type, and no offset expression.  Unsupported syntax or inconsistent metadata produces
an error.  The theorem's subject is the returned Lean byte array.  Running
those bytes also depends on the external runtime and host environment.

## Grouped locals

The [grouped encoder](Grouped.lean) writes a count and a type for each run of adjacent locals of one type, as specified by the [Wasm code section](https://webassembly.github.io/spec/core/binary/modules.html#binary-codesec).  For three `i64` locals followed by one `f32`, the declaration changes from `04 01 7e 01 7e 01 7e 01 7d` to `02 03 7e 01 7d`.

The [module encoder](Modules.lean) takes a `LocalFormat`, a relation between bytes and types with a writer that proves the relation.  `Spec.ModuleBytes` fixes `Vector Local` for the canonical API.  `Grouped.encode` instead uses `Spec.GroupedLocals`, which bounds the expanded count below 2³².  Both formats share the section encoders, the [per-function file proofs](Completeness/Writes.lean), and the [proof about the module parser](DecodeCorrect/Modules.lean).

`Grouped.expand_groups` proves that expansion restores every type at its original index.  `Grouped.parses_locals` connects the bytes to the decoder's `vec localGroup`.  For a module within the 50,000-local limit per function, `Grouped.decode_encode` identifies the decoded bytes of every successful grouped encoding with the same input module.

[`Grouped.locals_minimal`](GroupedSize.lean) proves that the writer emits a shortest vector for the given sequence of numeric and vector types.  The comparison includes zero counts and padded integers.  Combining two adjacent counts can increase the width of a single integer, but [`Size.u32_add`](SizeBound.lean) bounds the width of their sum by their combined widths.

`Grouped.encode_minimal` extends the result to the file when only the local writer varies and its rule implies `Spec.GroupedLocals`.  The proof includes the length fields of the vector, body, and code section.  For every successful canonical encoding, `Grouped.encode_size` proves that grouped encoding succeeds and uses at most as many bytes.  `Grouped.encode_complete` follows for every module satisfying `Ready`.

## Tests

`make grouped-locals` checks [local declaration bytes](../../tests/decoder/GroupedLocals.lean) at changes in the encoded width of counts, including a vector of 128 groups.  It exercises the decoder’s local limit and its rejection of a total count of 2³².

On a checked build, `make decoder-round-trips` reads the top-level scripts
from the WebAssembly testsuite commit pinned by WasmInterpreterLean.
Lake leaves the [testsuite submodule](../../docs/verified-manual.md#talos-conformance)
uninitialized.  The first run needs its Git objects.

```sh
git -C .lake/packages/WasmInterpreterLean submodule update --init vendor/testsuite
make decoder-round-trips
```

The [decoder test](../../tests/decoder/DecodeTest.lean) compares each supported
module with Talos's reading of its text form.  When canonical encoding succeeds,
[verified module equality](../Optimization/Validate.lean) checks the results of
decoding both encodings against the original module.  The test reports the byte
counts and rejects larger grouped files.  It also checks rejection of malformed
binary modules and counts inputs outside the decoder's subset.

On AArch64 and x86-64, `wasm-tools` 1.251.0 extracted 2,214 valid modules
from the 257 top-level scripts at [testsuite revision 9233a0a8](https://github.com/WebAssembly/testsuite/tree/9233a0a8d5920a8d32358ee915a3662ff3385029).
At [6b7ef3653](https://github.com/exaspec/leanexe/tree/6b7ef365379dedcbd0f3bf2628ded5b41ae4bd67),
the decoder accepted 726, up from [713 with the scalar profile](../../docs/performance/grouped.md#verification).
All 726 matched Talos's text decoder and round-tripped through both writers.
The binary decoder rejected 679 malformed modules.  It classified 1,488 valid
and 32 malformed modules as outside its subset.

[The SIMD proofs](../../tests/decoder/Simd.lean) check literal instruction
bytes, module validity, and a round trip with vector parameters, locals, and
results.  They cover padded and malformed subopcodes, the maximum 32-bit
offset, and alignment limits.

[`tools/Emit.lean`](../../tools/Emit.lean) also checks, for each module it
writes, that the decoder reads the bytes back as the module.  The tests, such
as `make cases`, run the written files in Wasmtime.
[The table-profile proofs](../../tests/decoder/TableProfile.lean) check the
table-free empty module's exact bytes, the admitted table's round trip,
table-export bounds, and rejection of unsupported table types, limits,
counts, export names, and export indices.
