# Direct x86-64 code from LeanExe

The optional x86 backend translates an exported WebAssembly function into
x86-64 instructions using [Rattle](https://github.com/anthropics/rattle).
It has two ways to run the result.

* A **callable function** takes up to three word arguments in registers.
  The same machine code handles every input. The native test links the
  emitted bytes into a C program.
* A **static Linux ELF** takes its arguments at generation time. It computes
  the result on the processor, prints one signed decimal line and exits with
  status zero. Interpret that integer modulo 2⁶⁴ to recover the Wasm word.

## Try it

Run from the repository root on Linux x86-64. The [optional Lake
workspace](../x86/lakefile.toml) uses the repository's Lean toolchain and
fetches a pinned Rattle fork. The default LeanExe workspace does not need it.

```sh
make x86-functions
make x86-examples
```

The first target requires a C compiler with a GNU-compatible assembler.
It writes four Wasm files, translates each once, and makes 538 calls from
[the C harness](../x86/functions.c). The second target runs the static
executables, compares the two emission paths and checks the file theorems.
Both targets audit the axioms of their respective proofs and dependencies.
Run them sequentially to limit memory use. For narrower checks, use
`make x86-lower` for the basic translator and `make x86-rattle` for the
generic proofs for both backends and their axiom audit.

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

After either target, run the [ELF command](../x86/Emit.lean) with an input
path, an export name, an output path and one unsigned decimal word per
parameter.

```sh
lake -d x86 env lean -j1 --run x86/Emit.lean build/x86/poly.wasm poly build/x86/example.elf 1 2 3
./build/x86/example.elf
```

This prints `4`, the value of `1 * 2 + 3 * 3 - 7`. With the three arguments
set to zero the result is the word 18446744073709551609, printed as `-7`.

## Supported Wasm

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

The decision and arithmetic passes are separate. Combining calls and
branches in one body, loops, indirect calls, general locals, linear memory,
effects, traps and floating point remain outside this subset.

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
and stack layout of Rattle's `Ends` and a verified continuation.
[The encoding proof](../x86/DirectX86/RuntimeCode.lean) covers every
instruction including the final `0xc3` byte. Execution of `ret`, the system
linker and the calling C program are covered by native tests only.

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
The next steps are to prove return to a caller on a caller-provided stack,
combine control flow with arithmetic and calls, and add memory operations
with explicit bounds and failure behavior.
