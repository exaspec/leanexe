# Counted register loops on AArch64 and x86-64

The [source loop](../../tests/TestSupport/RegisterLoop/Source.lean) applies `x ↦ a*x + c` exactly `n` times.  The seed, count, multiplier, and increment are independent 64-bit unsigned arguments.  Arithmetic wraps modulo `2^64`.  Two register implementations and the ordinary [AArch64](../../LeanExe/A64/Gen.lean) and [x86-64](../direct-x86.md) generators have proofs against that definition.  The optional test leaves both generators unchanged.

On Linux, `make perf-registers` checks the files for the host architecture, replays the proofs, audits their axioms, and compares all four implementations with Lean on 55 inputs.  The references use [C](../../tests/performance/registers/reference.c) and [Rust](../../tests/performance/registers/reference.rs) at optimization level 3.  The target requires both compilers and, on x86-64, the [separate Rattle build](../direct-x86.md#try-it).  After `make build`, one timing run on logical CPU 2 and a summary of the published runs use these commands.

```sh
make perf-registers-bench BENCH_CORE=2
uv run tests/performance/paired.py docs/performance/registers.json.gz --csv build/registers.csv
```

## Execution time

The table gives median microseconds per call at 1,048,576 updates.  The [timing loop](../../tests/performance/registers/run.c) passes each result to the next call.  All paths include the indirect call.  The ordinary compiled paths also include the AArch64 adapter or x86-64 `lx_call`.  The register implementations accept the platform calling convention directly.

| CPU | Compiled | Registers | C | Rust | Compiled / registers |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ryzen 3 PRO 7330U | 3,639.66 | 967.57 | 966.14 | 969.09 | 3.76 |
| Cortex-A725 | 3,441.41 | 851.61 | 850.90 | 849.36 | 4.04 |
| Cortex-X925 | 2,573.28 | 906.49 | 908.41 | 906.43 | 2.84 |

[The results](registers.csv) include the zero-trip case and six positive counts.  Each of the 20 rounds ran the compiled loop, register loop, two references, and a second copy of the register test in fresh processes pinned to the same CPU.  Each process checked a warm-up call before timing and the final word afterwards.  Each implementation occupied every position twice in each half.  The largest absolute median paired difference between duplicate runs was 2.25% at one update on the A725.  At 1,048,576 updates it was below 0.04% on all three CPUs.  In both halves, all 21 median reductions relative to ordinary compilation exceeded 64%.  At zero updates, the measured call overheads on Ryzen were 13.84 ns for the compiled path and 1.38 ns for the register path.

The register loops have no frame, spill, or allocation.  The x86-64 return reads the caller's return address.  For the longest case, median peak process memory on Ryzen was 1,496 KiB for ordinary compilation and 1,526 KiB for registers.  On both Arm cores the medians were 1,448 KiB for both paths.  Process memory includes the host and loader.  [The individual measurements](registers.json.gz) record process times, inputs, build flags, and hashes of the executable and checked files at [the measured revision](https://github.com/exaspec/leanexe/tree/9b119547b698bc7b538e7fbcd5b955aa090db6b8).

The timed inputs use the library's linear congruential generator coefficients.  The [batch theorem](../../tests/TestSupport/RegisterLoop/Batch.lean) equates the chain to a single iteration count.  When that count fits in a word, [the jump theorem](../../Library/Random/Lcg/Jump.lean) gives an independent answer in 64 passes.  For a long sequence with only the last word of interest, [jumping ahead](jump.md) avoids the linear cost of the loop.  The timing comparison here holds the iterative algorithm fixed.

## Proofs and file checks

The [ordinary compilation](../../tests/TestSupport/RegisterLoop/Compiled.lean) proves the Wasm call for all arguments.  Both register proofs use [the equality between the source loop and repeated application of the affine map](../../tests/TestSupport/RegisterLoop/Source.lean).  Their step counts refer to instruction execution in the models.  They give no cycle bounds.

On AArch64, [the five instructions](../../tests/TestSupport/RegisterLoop/A64.lean) test X1, multiply and add in X0, decrement X1, branch, and return to X30.  After `3n + 2` steps X1 is zero.  Except for X0, X1, and the program counter the state is unchanged.  [The ordinary function proof](../../tests/TestSupport/RegisterLoop/ArmCompiled.lean) places 65 instructions at any admissible address.  It requires the stack and store relations, room for the code, and 384 bytes of stack budget.  The [adapter](../../tests/performance/registers/loop.S) also saves X18 and X30 in 16 bytes.  The [file theorem](../../tests/TestSupport/RegisterLoop/ArmFile.lean) applies both execution proofs to the bytes at `register_loop` and `compiled_text` in the executable.

On x86-64, [the 22 bytes](../../x86/DirectX86/RegisterLoop.lean) take the four arguments in RDI, RSI, RDX, and RCX.  Given the executable mapping, an aligned, readable return slot, and the address bounds in `Executes`, the proof gives a return in `4n + 4` modeled steps.  RAX holds the result, RSI is zero, and RSP advances by eight.  The direction flag, other general-purpose registers, and memory retain their initial values.  [The ordinary function](../../x86/DirectX86/RegisterBaseline.lean) needs 208 bytes of guest stack.  The proof includes status 4 for a smaller budget.  [The linked file proofs](../../x86/DirectX86/RegisterLoopFile.lean) relate the Wasm file to its ELF object, check `lx_code` and `lx_info` in the executable, and apply the register proof to the bytes at `register_loop`.

The [shared ELF64 reader](../../LeanExe/Elf64.lean) checks the machine, executable type, global function symbol, complete name, and exact length.  The full byte range must lie in the file-backed part of a readable, executable load segment.  The [statement audit](../../tests/performance/registers/Audit.lean) checks the symbol and execution theorems.  It reads the executable and raw instructions again and compares them with the file literals.  On x86-64 it also checks that the compilation theorem names the measured Wasm bytes and object.  The [host](../../tests/performance/registers/run.c) compares the loaded register loop and, on AArch64, the ordinary function with the raw files before warm-up.

After building the imports, each run checked the file proof, replayed it with the Lean kernel, and audited its axioms, statements, and input bytes.  The table gives seconds for those checks.  The two GB10 runs produced identical executable and proof files.

| Host | Proof | Replay | Axioms | Statements and bytes |
| --- | ---: | ---: | ---: | ---: |
| Ryzen | 59.13 | 69.56 | 10.88 | 3.79 |
| GB10, A725 test | 5.15 | 13.65 | 7.23 | 2.79 |
| GB10, X925 test | 5.37 | 13.54 | 6.93 | 2.83 |

The axiom walks found only `propext`, `Classical.choice`, and `Quot.sound`.  The proofs assume installation of the instruction bytes and the stated entry conditions.  The host, adapters, timers, and C and Rust comparisons lie outside those proofs.
