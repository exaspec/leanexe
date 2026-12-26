# Plan for optional native optimization with NoCompiler

The proposed `leanexe-nc` package would optimize machine code after LeanExe generates it from WebAssembly.  It would depend on pinned revisions of LeanExe and the [Lean 4.36 fork of NoCompiler](https://github.com/jsmorph/NoCompiler/tree/lean-4.36/lean).  The separate package would contain LeanExe’s native rewrites, proof generator, and tests.

LeanExe would keep its current dependencies, build, checks, output files, and [Wasm optimization levels](../LeanExe/Optimization/README.md).  A user could import the package from a separate Lake project or install the command alone.

The two common targets are AArch64 and Thumb-2.  The first release would cover AArch64.  Thumb-2 would require separate proofs for the [Cortex-M7 back end](m7-bare-metal.md).  LeanExe also generates [x86-64 code](direct-x86.md), and [NoCompiler](https://github.com/jsmorph/NoCompiler/blob/1fb7045fc7733a042c546afa09681edcad41db5c/docs/reference/support-matrix.md) also checks RV64.

## Using the package

The first release would take a LeanExe module in memory or its canonical Wasm file.  The proposed command below builds an [AArch64 Image](a64-bare-metal.md) that advances Xorshift 1,000 steps from seed 7.

```sh
leanexe-nc optimize xorshift.wasm --export advance --arg 1000 --arg 7 \
  --target a64-image --out build/xorshift-nc
```

One invocation would generate the original image, propose rewrites, check the proofs, and write the accepted image, replayable Lean sources, and a report to a new directory.  The Lean API would take the same inputs as the [image generator](../LeanExe/A64/BootImage.lean).  The command and the API would use the same optimizer.  The package would generate the proofs for its standard passes.

For a Wasm file the proof would start from the decoded module and its exact bytes.  A Lean caller supplying a compilation theorem could also recover the result in terms of the source definition.  The report would name the input, the checked theorem and its assumptions, each changed function, each unchanged function and why it remained unchanged, body and file sizes, and proof costs.

## First two passes

| Pass | Rule | Required facts |
|---|---|---|
| Register reuse | Omit a stack load if the destination already holds the word.  Use a register move if another register holds it. | A preceding store or load establishes the value.  Track overwrites of registers and slots, prove the address mapped and aligned, and discard facts at an unknown store, call, or control-flow join. |
| Short constants | Replace a four-instruction load of a 16-bit unsigned constant with one `MOVZ`. | Check the destination, shift, and all three zero high halfwords.  Prove the new continuation address and every affected branch target. |

The first implementation would restrict both passes to straight-line integer functions with stack-relative loads and stores.  It would preserve stack checks, stores, and trap destinations.  The [AArch64 proof notes](../VKB/entries/a64-constants-and-loads/README.md) identify the LeanExe lemmas for both rules.

The first version would let a user select either pass or both.  A later version could accept a user-supplied candidate for a named function.  Every candidate would face the same checks.

## AArch64 experiment

LeanExe `c1e150e18` generated 205 distinct AArch64 bodies for 376 straight-line integer functions in 160 O2 modules.  The functions used only stack-relative memory accesses and made no calls.  A separate script generated the rewrites.  [NoCompiler `4078eed`](https://github.com/nocompiler-dev/NoCompiler/tree/4078eed16e2512f731f5d5048e35a677c9aaf28e) checked each pair of byte sequences.

The original bodies occupied 49,720 bytes.  The time columns give the median reduction per call over the 205 bodies, with each version timed at the same three addresses.  The ranges cover two runs.

| Pass | Body bytes | Size reduction | Cortex-X925 | Cortex-A725 |
|---|---:|---:|---:|---:|
| Register reuse | 47,708 | 4.05% | 3.37% | 3.43% |
| Short constants | 40,684 | 18.17% | −0.01% | 0.01% |
| Both | 38,672 | 22.22% | 6.18–6.26% | 9.82–10.11% |

Shorter constants increased time by about 6% on two X925 functions.  Across the two cores, time per step fell 50.8–54.4% in the Xorshift loop and 22.5–24.1% in the LCG loop.  Register reuse accounted for most of both gains.

Of 7,865 functions in the 319 modules, `genFunction` generated 7,586 and rejected 279 that exceeded register limits.  Among the 376 selected functions, 319 matched `genProgram` and 57 exceeded the entry wrapper’s eight-argument limit.  The test called those 57 with LeanExe’s internal calling convention.

Counting duplicate bodies, the two passes removed 4,195 of the 21,029 selected instructions, or 0.22% of all 1,902,734 generated instructions.  The experiment kept code addresses fixed with padding.  A smaller file requires a proof for a new layout.

With [NoCompiler on Lean 4.36](https://github.com/jsmorph/NoCompiler/tree/1fb7045fc7733a042c546afa09681edcad41db5c/lean), the kernel checked all 205 combined replacements and 132 additional comparisons for each pass alone.  The checker rejected all 820 deliberate changes to results, registers, memory, or the stack check.  Joint proofs with LeanExe `6b351f01c` obtained the original instructions for Poly, Xorshift, and LCG from `genProgram`.  The loop proofs retained each caller and replaced its step function.  The proofs establish partial equivalence in NoCompiler’s model.  An optimized image still needs LeanExe’s simulation and file proofs.

With the fork as a dependency of a separate Lake project, Lean rechecked all 248 files and reproduced the 1,988 axiom reports from [the initial Lean 4.36 run](https://github.com/jsmorph/NoCompiler/tree/c9d3c9e240b0127cc130ce099934961fa0bb6963/lean) byte for byte.  The joint proofs reproduced another 53 reports.  The 2,041 reports listed no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

The replay took 89 minutes 15 seconds with one worker.  The 64 jobs for the combined replacements used 18.35 CPU minutes and at most 5.76 GiB of resident memory per job.  The largest job across all groups used 6.28 GiB.

Native tests on 4,096 inputs per body detected 419 of the 820 edits by comparing results and the stack overflow flag.  Including all 27 recorded registers raised the count to 615.  The other 205 edits wrote to a stack slot below the restored stack pointer.  The checker compared all memory and rejected each edit.

## Proofs and failure handling

1. Reproduce the original output with the [AArch64 generator](../LeanExe/A64/Gen.lean).  Derive function boundaries, calls, and trap destinations from its layout.  Check both sets of bytes at their final addresses and prove equality outside the changed regions.
2. Use [NoCompiler’s relational checker](https://github.com/nocompiler-dev/NoCompiler/blob/4078eed16e2512f731f5d5048e35a677c9aaf28e/docs/specification/equivalence.md) on each pair.  Compare exit address and status, all general registers, SP, and all memory.  Prove that any omitted flags and vector state cannot affect the caller.  Generate intermediate invariants for long functions and loops.  Check each proof in the kernel and audit its axioms.
3. Prove each rewrite in LeanExe’s machine model and compose it with the unchanged code.  The comparison of two completed runs leaves termination and freedom from faults to prove.  The two models also have different entry conditions.  For the first two rules, direct proofs in LeanExe can use the known frame layout and the facts established by the [program simulation](../LeanExe/A64/Proof/Program.lean).  This avoids assuming that NoCompiler’s machine model agrees with LeanExe’s.
4. Reestablish the [image theorem](a64-bare-metal.md#the-final-theorem) for the exact output file, with the original premises, permitted traps, output bytes, and exit status.  Audit the transitive axioms of that theorem.  A function comparison alone would qualify only for a diagnostic report.

A proof of loop termination can use NoCompiler’s [`RelSim.condTotalRefine`](https://github.com/jsmorph/NoCompiler/blob/415ae69c477fa2efd23381890c2ea685280f08fd/lean/NoCompiler/Core/RelComposition.lean#L71-L74).  It requires a simulation from related entry states and a deterministic replacement.  If every original run finishes, every replacement run then finishes with a matching result.  Lean 4.36 checked the [AArch64 CRC loop proof](https://github.com/jsmorph/NoCompiler/blob/415ae69c477fa2efd23381890c2ea685280f08fd/benchmarks/optimization/unzip/lean/Unzip/Equiv.lean#L582-L587) of this property with the three standard axioms.

NoCompiler’s [AArch64 model](https://github.com/jsmorph/NoCompiler/blob/1fb7045fc7733a042c546afa09681edcad41db5c/docs/implementation/isa.md#21-the-vendored-model) includes floating-point changes to three of DeepMind’s files.  The fork checks the files against both pinned revisions.  The first two passes use integer instructions.

The AArch64 comparisons use [`check_sound`](https://github.com/jsmorph/NoCompiler/blob/1fb7045fc7733a042c546afa09681edcad41db5c/lean/NoCompiler/ISA/AArch64/Rel/Main.lean).  A separate audit of 32,837 theorem declarations in the imported library found 89 that depend on native `bv_decide` axioms.  One is the [proof of AArch64 call relocation](https://github.com/jsmorph/NoCompiler/blob/1fb7045fc7733a042c546afa09681edcad41db5c/lean/NoCompiler/Deployment/Link/AArch64Call.lean).  The package would use LeanExe’s layout and image proofs and allow only the three standard axioms at every step.

An unsupported function would keep its original bytes and appear in the report.  A failed proof, timeout, byte mismatch, or unexpected axiom would stop publication of the optimized image.  The package would return a failure status and retain the inputs and diagnostics for replay.

## Milestones

| Work | Acceptance test |
|---|---|
| Dependency updates | Build the pinned fork, run its tests and audits, and repeat the comparisons and joint proofs.  Check the transitive axioms of each theorem used by the package. |
| First complete image | Optimize `Xorshift.step` inside `advance`.  Check the call, loop, return, and stack overflow path, prove the final file theorem, and run the image under QEMU.  Repeat with LCG without adding a program-specific rule. |
| Repeatable evaluation | Survey every registered module and account for generation failures.  Replay the 205 comparisons and 820 deliberate errors.  Measure proof time and memory, execution time on both cores at matched code addresses, instructions, padding, and file bytes.  Test new modules held out from rule development. |
| Compact output | Recompute function sizes, calls, branches, and trap addresses.  Check all affected code and the final file.  Report the change in bytes after alignment. |
| Further targets | Evaluate [Linux executables](a64-bare-metal.md#the-linux-target) and [Cortex-M7 images](m7-bare-metal.md) separately, with their existing process and board theorems. |

The decision to maintain the package would follow the two complete images.  The comparison would include the cost of checking the same rewrites with LeanExe alone, the errors caught by the independent check, and the work each new rule requires.
