# Direct x86-64 Linux executables

The optional x86 backend compiles one Wasm function into a static Linux
ELF. Choose the arguments when generating the file. The ELF executes the
arithmetic on the processor, prints the result as a signed decimal integer
followed by a newline and exits with status zero. Interpret the integer
modulo 2⁶⁴ to recover the Wasm word. For example, the word 18446744073709551609
prints as `-7`.

## Try it

Run from the repository root with the Lean version in `lean-toolchain`.
The optional [Lake workspace](../x86/lakefile.toml) shares LeanExe's
dependencies. Its first build also fetches Rattle. The default LeanExe
workspace and the CompCert targets do not require Rattle.

```sh
make x86-lower
make x86-rattle
```

The first target checks the translator and its rejection cases. The second
builds Rattle's x86 and Linux proofs, checks the composition with Talos,
and audits the axioms of the backend and their dependencies.

To translate an existing LeanExe Wasm file, supply the export name, the
output path and one unsigned decimal word per parameter. For example, given
`build/verified/poly.wasm` from the usual `make emit-poly` target, run

```sh
lake -d x86 env lean -j1 --run x86/Emit.lean build/verified/poly.wasm poly build/poly.elf 1 2 3
./build/poly.elf
```

On Linux x86-64 this prints `4`, the value of `1 * 2 + 3 * 3 - 7`.
The [command](../x86/Emit.lean) uses LeanExe's Wasm decoder. It checks the
selected function and does not validate unrelated functions or run module
initialization. It accepts a module without function imports, an all-i64
parameter list, one i64 result, and a straight-line body of parameter
reads, i64 constants, addition, subtraction and multiplication. An invalid
stack, a read of a non-parameter local or an unsupported instruction fails
translation.

## What the proofs cover

[Lowering](../x86/DirectX86/Lower.lean) constructs an expression in the
parameter indices. The [simulation](../x86/DirectX86/Simulation.lean)
tracks each operand on the Wasm stack. For any positive fuel, host
environment and store, the accepted function returns the expression's word
in Talos and leaves the store unchanged. The caller supplies the last
argument at the top of the stack.

[Emission](../x86/DirectX86/Emit.lean) substitutes the argument words and
uses Rattle's compiler, assembler and ELF writer. The [size proof](../x86/DirectX86/Size.lean)
bounds each encoded instruction by 15 bytes, so a sufficient size check can
use the instruction count even for symbolic inputs. For bytes from the
[Wasm command](../x86/DirectX86/Driver.lean), `fromWasm_emit` recovers the
decoder result, export index and successful emission required by
[`emit_correct`](../x86/DirectX86/Linux.lean).

The process theorem uses Rattle's
[`Ready` and `PrintsWhenRun`](https://github.com/jsmorph/rattle/blob/5d183d901ed6d3ff197fd88c2165311472d484e1/x86-model/x86-demo/X86Demo/Compiler.lean).
It requires valid host settings and launch parameters, permission for
`write` and `exit_group`, an open descriptor 1, reliable writes and a world
that takes no other actions. In the model the file can load, and every fair
run from a permitted start writes exactly the specified bytes to stdout and
exits with status zero. Applicability to a physical processor and a running
Linux kernel depends on the accuracy of those models.

The fork includes a [one-parameter rename](https://github.com/jsmorph/rattle/commit/aef4853cb4d0c8f4a665911cc50f1ba336f5dff6)
on the `leanexe` branch of the fork of
[Anthropic's Rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model).
Lean 4.36 reserves the old parameter name `given` in that position.
The pinned [selection proof](https://github.com/jsmorph/rattle/commit/5d183d901ed6d3ff197fd88c2165311472d484e1)
uses a test and a conditional jump to select a register value. Both candidates
are evaluated, so the rule is restricted to total expressions without effects.
[Unsigned comparison](../x86/DirectX86/Select.lean) uses the borrow bit
to handle operands on opposite sides of 2⁶³.

## Iteration plan

1. Check Rattle on LeanExe's toolchain in the optional workspace.
2. Prove the straight-line translator and run [Poly](../Verified/Examples/Poly.lean)
   on the [shared input triples](../Verified/Examples/WordCases.lean).
3. Tie the process theorem to an ELF read from disk. Audit the proofs and
   compare the direct and decoded Wasm paths.
4. Extend the simulation to one function with a branch. Calls, linear
   memory, failure paths and floating point still require separate proofs.
