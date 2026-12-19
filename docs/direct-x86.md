# Direct x86-64 code from LeanExe

The optional x86 backend compiles a LeanExe WebAssembly module to an ELF64
object on Linux. [The compiler](../x86/Compile.lean) generates machine code
in Lean and checks it with [Rattle](https://github.com/anthropics/rattle).
The C compiler builds the host and links it with the generated object.
The resulting process needs neither Lean nor a Wasm runtime.

## Try it

Run from the repository root on Linux x86-64 with SSE4.1, a C11 compiler
and GNU-compatible assembler. The [x86 Lake workspace](../x86/lakefile.toml)
uses the repository's toolchain and fetches a pinned Rattle fork. The
default LeanExe workspace has no Rattle dependency.

```sh
make x86-modules
make x86-invoke WASM=build/x86/general/calls.wasm X86_OUT=build/x86/calls
./build/x86/calls pick 3 4 7
./build/x86/calls sumSq 3 4
```

The two calls print `674` and `25`. The [driver](../x86/invoke.c) takes a
function name followed by unsigned decimal or `0x` words, one per argument.
It writes all results as unsigned decimal words in source order. Supply
floats as their IEEE bit patterns. Each process starts a new instance.

To embed a module, run `make x86-compile WASM=input.wasm X86_OUT=build/x86/myapp`.
Link `build/x86/myapp.o` with [native.c](../x86/native.c) and your own
caller. The object provides `lx_code` and `lx_info`. Link one module per
executable, with as many independent instances as needed.

### Linux commands

```sh
make x86-wasi-check
make x86-wasi WASM=build/x86/wasi/readall.wasm X86_OUT=build/x86/copy
printf 'hello\n' | ./build/x86/copy
```

The [WASI host](../x86/wasi.c) invokes `_start` with no arguments or results.
Use `--env NAME=VALUE` once per environment entry, `--dir PATH` to preopen
one directory as `.` at descriptor 3, and `--` before guest arguments.
The guest sees its program name and the arguments following `--`. The
default environment is empty and the default descriptors are the inherited
standard streams. Only grant a directory whose contents the guest may
read and change. File operations require Linux `openat2` with resolution
beneath the directory, no symbolic links and no mount crossings.

The host checks the module name and signature of each Preview 1 import.
It implements the Linux command subset used in this repository.

| Area | Imports and limits |
| --- | --- |
| Streams and exit | `fd_read`, `fd_write`, `proc_exit`. Exit codes above 125 map to 1. A host failure or trap exits with 126. |
| Arguments and environment | `args_sizes_get`, `args_get`, `environ_sizes_get`, `environ_get` |
| Time and random bytes | `clock_time_get` for realtime and monotonic clocks, `random_get` |
| Files | `fd_prestat_get`, `fd_prestat_dir_name`, `path_open`, `fd_close`, `fd_filestat_get`. Slots 4 through 63 accept read, write and filestat rights. |

### Module interface

[The header](../x86/native.h) exposes the instance and the System V AMD64
call interface. [The state tests](../x86/state.c) show repeated calls and
custom imports. [The array tests](../x86/arrays.c) allocate through the
module and write a length and elements in its linear memory.

1. Call `lx_init` with an instance, an optional import callback and its user
   pointer. The loader initializes globals and copies data segments in order.
2. Use `lx_find` for functions or `lx_lookup` for a length-delimited name
   of any export kind. `lx_get_global` and `lx_set_global` check the name,
   mutability on writes and width. The empty WASI table only has metadata.
3. Supply `lx_call` with a buffer of at least `max(params, results)` words.
   Arguments start at slot zero. On success the results replace them.
   A callback receives the instance, this vector and an import index.
   It must honor the signature and the instance's memory bounds. Return
   zero on success or a nonzero status to unwind the call.
4. Call `lx_destroy` when done. Each instance owns its mapping and globals.

The [frame code](../x86/DirectX86/Frame.lean) passes the instance in
`RDI`, the vector address in `RSI` and the status in `EAX`. Generated
functions preserve the callee-saved registers and align the stack for
calls. The default budget is 1 MiB. The caller must provide enough native
stack for the budget, host calls and system overhead. Traps unwind charged
frames. Earlier side effects remain visible. The host reserves the memory
limit as an anonymous mapping and exposes only the current pages. The
[access checks](../x86/DirectX86/Memory.lean) use 64-bit effective ends
before any load or store. Memory growth returns the previous page count
or the i32 failure value. The call wrapper saves and restores MXCSR.

## Supported Wasm and verification scope

The input contract is a valid module in the [LeanExe encoding
profile](../LeanExe/Encoding/README.md). This includes i32, i64, f32 and
f64, all 61 scalar numeric operations, globals, locals, multi-result
functions, direct calls and recursion, imports, structured control, traps,
one optional 32-bit memory, active data and the empty WASI function table.
Blocks, loops and conditionals take zero parameters and return at most one
value. The default nesting limit is 4,096. SIMD, indirect calls, start
sections and arbitrary third-party Wasm extensions fall outside the input
profile. Use trusted inputs and host code. The compiler checks reachable
stack uses and labels and can skip instructions after a transfer of control.
It does not replace Wasm validation or provide a security sandbox.

[The module pass](../x86/DirectX86/Module.lean) emits all functions and
resolves relative branches and calls. [The linker](../x86/DirectX86/DecodeNative.lean)
checks its fixup targets against instruction starts after patching.
[Object.compileObject_decoded](../x86/DirectX86/ObjectProof.lean) proves
that successful compilation uses the decoded module and that the whole
text passed to the ELF writer partitions into instructions accepted by
Rattle's strict decoder. This is a decoding guarantee. Semantic proofs
cover the selected register bodies and fixed-input examples below.
The remaining lowering rules, object layout, system linker, general
function frames, callbacks and Linux host are tested on native hardware.

## Checks

Run `make x86-check` for the complete x86 suite. It needs Node.js for
the WASI and object-byte checks. The individual targets are also available.

| Target | Coverage |
| --- | --- |
| `x86-rattle`, `x86-object` | Checked Lean build, decoder and assembler tests, proof audit |
| `x86-scalars` | 13,565 native outcomes against Talos, including traps, rounding, infinities, signed zeros and NaNs |
| `x86-state` | Control flow, imports, exports, recursion, stack exhaustion, memory, globals, isolation and malformed inputs |
| `x86-modules` | 2,033 comparisons with Lean across eight modules, 9,216 with Node’s Wasm engine across six of them, and array tests in a ninth module |
| `x86-wasi-check` | Six LeanExe commands plus bounds, signature, descriptor and path checks |
| `x86-functions` | 538 calls to four standalone register functions and a proof audit |
| `x86-examples` | Fixed-input ELF execution, file theorems and proof audits |

## Specializing word functions

The two additional drivers below expose the smaller translations whose
execution is proved. The module compiler also [selects these register
bodies](../x86/DirectX86/SelectBody.lean) for eligible functions, after
checking their structured instructions. It limits source size and inlining
to bound duplication. Other functions use the general translation.

### A function with runtime arguments

After `make x86-functions`, generate the sum-of-squares function separately.

```sh
lake -d x86 env lean -j1 --run x86/Function.lean build/x86/sumSq.wasm sumSq build/x86/example.bin
objdump -D -b binary -m i386:x86-64 build/x86/example.bin
```

The [command](../x86/Function.lean) writes raw instructions ending in
`ret`. Use the [assembly wrapper](../x86/functions.S) to include the bytes
in an executable section with a function symbol. The caller supplies
64-bit arguments in `RDI`, `RSI` and `RDX` in order. The result is in `RAX`.
The generated code uses `RCX` and `R8` as temporaries and the stack for
intermediate values. It requires enough writable stack space.

### A standalone Linux program

After `make x86-examples`, run the [ELF command](../x86/Emit.lean) with an input
path, an export name, an output path and one unsigned decimal word per
parameter.

```sh
lake -d x86 env lean -j1 --run x86/Emit.lean build/x86/poly.wasm poly build/x86/example.elf 1 2 3
./build/x86/example.elf
```

This prints `4`, the value of `1 * 2 + 3 * 3 - 7`. With the three arguments
set to zero the result is the word 18446744073709551609, printed as `-7`.

### Wasm accepted by the two specialization drivers

Both commands use LeanExe's Wasm decoder and select a function by export
name. The module must have no function imports. The selected function
must take only i64 parameters and return one i64. Translation checks the
function and any inlined callees. It skips unrelated functions and does
not run module initialization. This is not a general Wasm validator.

* [Arithmetic](../x86/DirectX86/Lower.lean) accepts parameter reads, i64
  constants, addition, subtraction and multiplication. The head of the
  operand stack supplies the right operand of subtraction.
* [Direct calls](../x86/DirectX86/Inline.lean) can occur in an arithmetic
  body. Each callee must itself be call-free arithmetic. The pass substitutes
  the argument expressions, which can duplicate work. It rejects recursion,
  missing callees and stack underflow.
* [Decisions](../x86/DirectX86/Decision.lean) recognize the nested unsigned
  comparisons and scratch locals that LeanExe emits when choosing among
  word parameters. [The borrow-bit test](../x86/DirectX86/Select.lean)
  handles values on opposite sides of 2⁶³. A test and conditional jump
  select a register value after both alternatives have been evaluated.
  This relies on each alternative being pure and total.

The module compiler handles combinations of calls, branches, loops and
memory through its general pass when neither specializer applies.

## Examples and proof boundaries

| Lean function | What the example exercises | Shared cases | Static proof |
| --- | --- | ---: | --- |
| [Poly.poly](../Verified/Examples/Poly.lean) | Wrapping arithmetic | 184 | [PolyProof](../x86/DirectX86/PolyProof.lean) |
| [Calls.sq](../Verified/Examples/Calls.lean) | Reuse of a parameter | 15 | [Square](../x86/DirectX86/Square.lean) |
| [Calls.sumSq](../Verified/Examples/Calls.lean) | Two calls with a live stack value | 171 | [SumSq](../x86/DirectX86/SumSq.lean) |
| [Select.clamp](../Verified/Examples/Select.lean) | Two nested unsigned comparisons | 168 | [Clamp](../x86/DirectX86/Clamp.lean) |

Both native tests use the [shared cases](../Verified/Examples/WordCases.lean).
The ELF tests also cover the signed minimum and keep the zero-input Poly
executable for the file check. They require an exact decimal line, no
stderr and zero exit status.

Each proof reuses the generated `compiled.f.pure` theorem about the original
Lean function. The [composition lemma](../x86/DirectX86/Composition.lean)
chooses a common fuel for that theorem and a successful simulation in Talos.
The same run must return the same word. Arithmetic needs positive fuel,
[direct calls](../x86/DirectX86/InlineRun.lean) need at least two units,
and [decisions](../x86/DirectX86/BranchProof.lean) need one more unit than
their depth. All three simulations preserve the store.

### Runtime functions

The four [runtime theorems](../x86/DirectX86/RuntimeExamples.lean) each
give one emitted function for all values of its arguments.
[Runtime.fromWasm_correct](../x86/DirectX86/RuntimeCorrect.lean) relates
the decoded export, body bytes, Talos result and Rattle continuation proof.
[The instruction proof](../x86/DirectX86/RuntimeProof.lean) establishes
the result in `RAX`, restoration of the stack and preservation of all
general-purpose registers except `RAX`, `RCX` and `R8`. It assumes the code
and stack layout of Rattle’s `Ends` and a verified continuation.
[The encoding proof](../x86/DirectX86/RuntimeCode.lean) covers the bytes
through `0xc3`. [The return rule](../x86/DirectX86/Return.lean) proves
that a near return reads the caller’s address at the top of the modeled
stack and resumes a verified continuation in the same file. The caller
must provide that address, the required stack space and Rattle’s ordinary
user-mode settings. The rule does not verify an arbitrary C caller.

`Native.selected_correct` in that file connects each selected module body
to the standalone bytes preceding the final `ret` and to the Talos result.
The four runtime theorems prove selection on the corresponding source
modules. [The byte comparison](../x86/check-bodies.mjs) also checks the
actual object text against the four standalone bodies. The module uses its
own result-copying epilogue after that shared instruction sequence.

### Static executables

The static examples each prove `total` and `correct`. For every tuple of
arguments, emission succeeds and the resulting process prints the source
word. The [size proof](../x86/DirectX86/Size.lean) bounds each instruction
by 15 bytes even when the immediate values are symbolic.
[The command theorem](../x86/DirectX86/DriverProof.lean) covers any
successful translation of Wasm bytes. For Poly at zero,
[the file theorem](../x86/DirectX86/PolyFile.lean) connects the actual
`build/x86/poly.wasm` and `build/x86/poly.elf` to the translation and
the output `-7` followed by a newline. The target rechecks both files on
every run. Reading the files at elaboration is a trust boundary.

Rattle's [Ready and PrintsWhenRun](https://github.com/jsmorph/rattle/blob/5d183d901ed6d3ff197fd88c2165311472d484e1/x86-model/x86-demo/X86Demo/Compiler.lean)
require valid host settings and launch parameters, permission for `write`
and `exit_group`, an open descriptor 1, reliable writes and a world that
takes no other actions. In the model, every fair run from a permitted
start prints exactly the specified bytes and exits with status zero.
Applicability to real hardware and Linux depends on the models' accuracy.

The [fork](https://github.com/jsmorph/rattle/tree/leanexe) carries a
[Lean 4.36 compatibility change](https://github.com/jsmorph/rattle/commit/aef4853cb4d0c8f4a665911cc50f1ba336f5dff6)
and the [proved conditional selection](https://github.com/jsmorph/rattle/commit/5d183d901ed6d3ff197fd88c2165311472d484e1).
