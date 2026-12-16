# LeanExe development plan

Updated 16 December 2026 · [Branch review2](https://github.com/exaspec/leanexe/tree/review2)

## Results on review2

The branch starts at [`00dccfa`](https://github.com/exaspec/leanexe/tree/00dccfafce09843126f990971f08e3f9bc159433).
The following table records the Linux x86-64 checks through 15 December with Lean 4.36.0
and Wasmtime 44.0.0.  Checked boxes track implementation.  The merge checklist remains open.

| Area | Evidence | Remaining work |
|---|---|---|
| Native runner | Thirteen runner tests, three placement tests, six image tests, two status tests and the coverage test passed. The aligned test ran 3,096 Euler calls in both clean and populated directories. `poly` refused with exit 4 both times and the stale binary and exports disappeared. | Repeat both full native suites on clean and populated directories. |
| Export coverage | The focused run of 52 calls covered all 20 linear algebra and tree exports. The audit now pins 137 names and requires allocation checks on every call to both Burgers exports and the forecast gate. A second focused run exercised every export of the Bessel, scaled Bessel, trig and log modules. | Inventory the full shared corpus, including helper exports of the remaining modules. |
| Checked imports | Both `make axioms` and `make file-floats` stopped after a fast build. The checked rebuild restored the focused checks. Symlinks to fast imports are rejected too. The expanded walk reached 132,921 constants. The release driver checks artifact and input digests and requires a separate full kernel replay. | Complete the full build, axiom walk, replay and release record. |
| Float bits | Wasmtime matched all 75 raw results. V8 13.6.233.17-node.66 differed on 24 NaNs and failed strict mode. All 75 normalized V8 words matched. | Keep the [engine restriction](design.md). Output normalization leaves internal uses of noncanonical NaNs open. |
| Numerical tests | `make accuracy-HypotAccuracy` matched all 123,014 integer references. `make accuracy-BesselAccuracy` confirmed the six original overflows. The opt-in [scaled export](../Library/Numerics/Float64/Bessel/ScaledMaster.lean) recovered all six in Lean, Wasm and native C. | Extend the new pointwise proofs to a uniform bound for recovered outputs and the remaining general-order region. |
| Burgers | The new [master theorem](../Library/Numerics/Burgers/BudgetMaster.lean), file proof, 127 Wasm cases with allocation checks, 75 rational reference checks and frozen benchmark passed. Three new proof modules passed separate kernel replay. | Neither [tightening experiment](../Library/Numerics/Burgers/README.md#comparison-on-the-frozen-inputs) raised the held-out count above two of four. Keep the budgeted baseline. The real estimates now have proofs. The numerical implementation still needs an end-to-end theorem. |

The bound of 0.116299 on the published 64 × 32 grid and the sampled error estimate of
0.000005291 answer different questions. The first bounds the error under the solution
hypotheses. The second measures the difference from a finer numerical reference. Time
shifting reduced the experimental number on this case to 0.005720, while the remaining
admitted held-out miss still measured 0.017383 against tolerance 0.01.

### Pre-merge tests on 16 December UTC

On Linux AArch64 with Lean 4.36.0, the full build of `bec99b5c3` failed at two bounds
on `log 2`.  After the change to the tangent proof's imports, the [erfc reduction](../Library/Numerics/Float64/Erfc/ErfcExp1Red.lean)
needed a direct import of `Mathlib.Analysis.Complex.ExponentialBounds`.  The checked
rebuild of that module passed.  The runner tests now include a fast build root linked to
an external cache and an inherited `CHECK=layout` assignment.

Four [Burgers inputs](../Library/Numerics/Burgers/README.md#comparison-on-the-frozen-inputs)
exceeded their limits in the original Wasm.  All six admitted cases now fit their reservations.
The second held-out case used 917,770 reads.  Each test with a 1,000-element array in place
of two elements dropped from 1,004 reads to zero.  Both exports returned the same five
words before and after the change on all seven frozen inputs and five boundary cases.
The 127 generated case lines matched byte for byte.  All 127 Wasmtime calls passed their
allocation checks, and all 75 rational reference cases passed.

### Focused executable checks on 14 December

The first focused run used five Wasm files. Each case compared a result or an expected
trap. Allocation checks are a subset of the calls. The native column counts calls through
CompCert on x86-64 after comparing the translation with the Clight program parsed by
`clightgen`. Both paths passed all 4,418 calls with 2,902 allocation checks. All five native modules also passed on a second run in populated directories.

| Module | Wasmtime calls | Exports exercised | Wasm allocation checks | Native calls | File theorem |
|---|---:|---:|---:|---:|---|
| `floats` | 1,141 | 18 | 0 | 1,141 | Passed |
| `floats32` | 2,777 | 36 | 2,775 | 2,777 | Passed |
| `bessel` | 306 | 6 | 0 | 306 | Encoding and decoding on 14 December, full check on 15 December |
| `besselscaled` | 67 | 1 | 0 | 67 | Passed |
| `burgers` | 127 | 2 | 127 | 127 | Passed |

The [focused float generator](../Verified/Examples/FloatCases.lean) reproduced all 3,918
original lines byte for byte. The Wasmtime runner precompiles each module in a private
directory for one invocation. Each case still starts a fresh process and store. The
trap check requires exit 2 and the expected trap message.

The six-module `make float64-check WORKERS=3` run passed. The largest
distances from the references were zero steps for `hypot` and `cbrt`, and
one step for `sincos`, `logistic` and `log1pexp`. The largest observed
`logsumexp` error was 0.676 of its bound, rounded up. The exact rounding,
exponent and remainder tests agreed bit for bit.

### Bessel accuracy and additional Wasm coverage

[Three call theorems](../tests/verified/BesselReal.lean) now bound the error
against the real functions under the usual store and space hypotheses. The
bounds below are multiples of `2⁻⁵³` times the magnitude of the real value.

| Argument | Export | Bound |
|---|---|---:|
| Order 10 at 10 | `jn` | 6 |
| Order 10 at 10 | `yn`, `ynScaled` | 2 |
| Orders ±171 at the predecessor of `0x1.f324ae2682cfdp+0` | `ynScaled` | 17 |
| Orders ±171 at that input | `ynScaled` | 3 |
| Orders ±171 at its successor | `ynScaled` | 23 |

The [enclosure proof](../VKB/entries/bessel-order-certificates/README.md)
uses exact rationals for the defining series and the recurrence. The series,
recurrence and accuracy modules each passed axiom checks and separate kernel
replay. The six recovered answers and three order-ten answers require no
assumption about the precision of the offline reference computation.

The second Wasmtime run covered all 60 exports of the following four modules.
The two Bessel rows include the original cases above. The new 110 calls
directly exercise all 34 helpers. Of those, 52 are also applicable to
`trig` and six to `log`. I used the argument lists and calls from the shared
generator for the three public trig and log functions in a focused run.
No call in this table checked allocations.

| Module | Calls | Exports |
|---|---:|---:|
| `bessel` | 416 | 40 |
| `besselscaled` | 67 | 1 |
| `trig` | 1,592 | 15 |
| `log` | 236 | 4 |

On 15 December `make file-bessel cases-bessel` passed the
[full file check](../Library/Numerics/Float64/Bessel/BesselFile.lean) using
`BesselBytes.bessel_module_accuracy` and all 416 Wasm calls. The file decodes
to the module covered by the [six accuracy theorems](../Library/Numerics/Float64/Bessel/BesselBytes.lean).
These guarantees retain their input and store conditions. The kernel replay
of `BesselBytes` passed separately. The SHA-256 below was unchanged.

`make accuracy-BesselAccuracy file-besselscaled cases-besselscaled` also
passed. It reproduced all six original overflows and all six finite scaled
answers. The pointwise guarantees above leave a general bound on other
recovered inputs open.

<details>
<summary>SHA-256 digests of the Wasm files in these two runs</summary>

```text
2b1cf8b777f889cca4041fc1ce9725df2adda12eeaa192f5441a751b39b2204b  floats.wasm
dd4ce894e6c83fb9802f8bf332d7726b38ac0a2c1a26220dd1ca910eb792cf9a  floats32.wasm
77bcad31aa7fe344903c103912afac4779b88b48e1a848ab4d7e95da2db04d57  bessel.wasm
7937b7d5033e0806b293a58499b47809c140948b03b8c4b58e0b4a55dd2814a5  besselscaled.wasm
c9af3873f1b0b2ff040cbc3c826bb3e7d6703afdffb294e3e39d8245df8c8db7  burgers.wasm
9009d8f5a1abf127339013784abc1225b1be6a5cafb5be56d959fb94899bd8ca  log.wasm
4e1471e81cf5c6d731beec23a6d666f3f42c0532e3c4b64ed8ae0b304dd2247b  trig.wasm
```

</details>

### CompCert and Clight

I built [CompCert tag v3.18](https://github.com/AbsInt/CompCert/tree/14d616046360a0b2611ebdfc2f98368af402e1f7)
with Coq 8.20.1 and OCaml 5.3.0 for x86-64 and little-endian AArch64. The tag's
changelog says 3.18 while its `VERSION` file, `ccomp` and `clightgen` report 3.17.
The AArch64 build used `-no-runtime-lib` for cross-checking on the x86-64 host.

For **each target**, `make rocq` passed the assumptions comparison and
`make clight-rocq` checked 921 programs with the CompCert interpreter and 37
batches with the Rocq evaluator. No program exhausted its fuel. The two target
models gave different results on 10 of 21 NaN programs and one of 300 random
programs. All 300 trace and 300 input programs agreed between these two models.

The original Clight N comparison accepted the GCD instance with an x86-64
tree even though [N](../clightn/N.nsx) uses AArch64 floating-point semantics.
Comparing the constants and sorts of the 23 assumed equations cannot detect
different NaN choices. The [driver](../clightn/check.py) now checks the compiler
target, byte order and Rocq load path before deleting earlier results.
[Five regression cases](../clightn/target_test.py) cover invalid configurations
and an unknown instance.

With the matching AArch64 tree, **all eleven Clight N instances passed**.
For each instance the two readers agreed on 29 relations, 210 constructors
and 109 statements. Lean proves all 109. Rocq proves 108 and takes the
remaining program statement as a premise of the corresponding assembly theorem.
The bridge still assumes the 23 floating-point equations.

The mutation tests reported exactly **107 planted differences in 48 groups**.
Four groups covered the shared semantics. Each program added four groups,
one each for changes to the Lean and Rocq renderings and their proofs.
The tests caught both a substituted `sorry` in Lean and an `Admitted` proof
in Rocq for every program.

I resumed the comparison in stages after an interruption, retaining the
generated programs and Rocq output and rechecking the saved Lean results.
The [Euler solver proof](../clightn/lean/EulerSteps.lean) now builds once
per run. Its `solve_four` theorem used only `propext`, `Classical.choice`
and `Quot.sound`. The [program proof](../clightn/lean/Euler.lean) exhausted
memory alongside a Rocq mutation test and passed in isolation. Repeat
`make clightn` from a clean tree for a single uninterrupted release run.

### Other checks on 14 December

- The focused axiom walk started from 45,456 project declarations and reached 105,208 constants. It found only `propext`, `Classical.choice` and `Quot.sound`. Empty inputs and an extra test axiom failed separately. The scaled Bessel and budgeted Burgers call theorems also passed isolated kernel replay.
- **Float output.** `make float-words` matched all 48 raw inputs on both engines. [The proof](../LeanExe/ProofKit/NaNWords.lean) covers the integer predicate and selection on all float encodings. The microbenchmark includes the adapter call. It provides no cost estimate for changing the compiler.
- **Bessel.** [Kernel checks](../tests/verified/BesselBoundary.lean) prove finiteness and a maximum distance of 23 representable steps from six reference words. The integer series reproduced those words. The largest measured error was 22.936 modulus units. The [guard](../Library/Numerics/Float64/Bessel/ScaledGuarantee.lean) proves that any change preserves the sign of an infinity and produces a value in the largest finite exponent range. Splitting the generator preserved the 306 original Bessel lines and the remaining 1,538 lines byte for byte.
- **Burgers.** [Time translation](../Library/Numerics/Burgers/TimeShift.lean), [spatial error transfer](../Library/Numerics/Burgers/ShiftEnergy.lean) and [integration of cell bounds](../Library/Numerics/Burgers/CellEnergy.lean) passed separate kernel replays. The join charge enters before growth and the displacement charge after growth. All claims about a solution remain conditional on the solution hypotheses.
- The RV32 kernel check exceeded 4 GiB on `step_at`. The [two-bind proof](../VKB/entries/abstract-option-binds/README.md) checked under 1 GiB and passed replay. The pump window now imports only the loop definition. Its mathematical proof imports the exact model directly.
- **Build scope.** The [tangent proof](../Library/Numerics/Float64/Tan/TanComp.lean) used the only full Mathlib import in the project. Replacing it with real arithmetic and four tactic imports passed checked compilation and replay. A source import scan estimated a reduction from 8,713 to 3,668 Mathlib modules. Actual build time remains unmeasured.
- **Performance.** `make native-placements` runs paired sweeps on AArch64 and refuses the x86-64 host used here. No new timing claim or change to the alignment default follows from testing the comparison code.

The LineRatingForecast gate passed `make lineratingforecast` on the emitted
forecast and line-rating modules. This covered all four gate statuses, the
exact bound of `2^53`, a larger bound, nonfinite data and inconsistent intervals.

### Checked rebuild on 15 December

The expanded focused axiom walk covered 69,762 project declarations and reached
132,921 constants, including the dependencies of `Verified.Master`, both RV32
board modules, the Burgers budget proofs and the Bessel accuracy theorems.
Only `propext`, `Classical.choice` and
`Quot.sound` were reachable. CodeLib's separate `arithmetic_examples` reports
a `native_decide` axiom in the dependency build log. The walk found no path
to that axiom from these project declarations.

The trig, log, Burgers and forecast file proofs passed. All 416 Bessel calls,
127 Burgers calls and 19 forecast calls passed. Every Burgers and forecast
call checked allocations. The 75 rational-reference cases and the frozen
Burgers benchmark reproduced the previous outcomes.

### ESP32-C3 image checks

On 15 December the [interpreter option](rv32-bare-metal.md#running-the-boards-tests)
ran the same [writer](../tests/TestSupport/RV32/WindowsMain.lean) on all five
images. The kernel checked every byte in the three files below. The ordinary
and line-bound pump images received checksums only. Each mutation flips the
low bit of the final byte of a temporary copy and verifies its new checksum
before running Lean.

| Image | Bytes | Original | Rehashed copy |
|---|---:|---|---|
| Echo | 3,504 | `echo_file` | Rejected by `directFileOk` |
| Integer sum | 110,648 | Full `int_file` and `int_board` | Rejected by `tailPartOk` in `IntFile.lean` |
| Sliding window | 133,936 | Full `win_file` and `pumpwin_board` | Rejected by `tailPartOk` in `PumpWinFile.lean` |

The positive proofs completed across separate invocations after interruptions.
The [mutation driver](../tests/baremetal/esp32-file-negative.py) then checked
all three altered copies in one uninterrupted run at [`87a4a7c`](https://github.com/exaspec/leanexe/commit/87a4a7c6867e2f173e67999d7beef1b15ec5e0a4).
It wrote `build/baremetal/rv32-esp32c3/mutations.json` with SHA-256
`8745c6ce5f08ebc77d97c20b2ad63cadf55b891dda9a22824aabbe2741ebed6a`.
I independently recomputed the six digests and checked the offsets, masks,
proof files and failed decisions against the report and run log.

<details>
<summary>SHA-256 before and after flipping the low bit of the last byte</summary>

The offsets below start at zero. Each altered copy passed its new checksum.

```text
693b42f8f6bacff55e3cce461ddb4059d5ef6821a3a9f8058f2030fe114e0731  echo-esp32c3.bin
fd7f603e4d98071da8eddec0d0b1fbfb57110f70b1f4f103d00d8ae939033e91  echo-esp32c3.bin at 3503
9d36c150e941f14b71d9b01ded76a7149f5f1605483c7d9c6d79e2978b349beb  int-sram-esp32c3.bin
97204cf01e6759c059cb02579f852327399d805c9ad32bec69a492e390c7ee61  int-sram-esp32c3.bin at 110647
bb50bf5e9c375b49f0aef604550076d7eaefd16c5b7261bcf4958c0ed22c43d5  pumpwin-esp32c3.bin
76ae5b7d941d7a950cbf5990612df8a0e9910bb0411153900463f817ef89414b  pumpwin-esp32c3.bin at 133935
```

</details>

The original integer proof exceeded this host’s 9.7 GiB of memory on a single
function. The [new proof](../VKB/entries/rv32-step-slices/README.md) checks the
frame and body size once and compares successive pieces. The joining lemma
passed the axiom audit and an independent replay. Checking the integer file
and board theorem took about six minutes. The image bytes are unchanged.

The complete [sliding-window proof](../tests/TestSupport/RV32/PumpWinFile.lean)
passed in one run. It applies the board theorem to this file under the model's
flash, code placement and reset assumptions, for any prefix of fewer than
2⁶⁴ windows. All five reported theorems used only the three permitted axioms.
Independent kernel replay of `TestSupport.RV32.PumpWinBoard` also passed.

Two attempts ran out of memory with four pieces in the 12,104-instruction
step. One failed on an altered image and the other on the original. Splitting
the later groups of callees did not help. The checked proof now uses 3,072,
2,816, 2,304, 2,048 and 1,864 instructions in order. The last comparison covers
the entire remaining sequence. The generated image hash stayed the same.

On existing images, `make esp32-tail-negative` checks the final 240 bytes
of the SRAM files. The [suffix proof](../tests/baremetal/Esp32Tail.lean)
assumes the length equation for its equivalence to `tailPartOk`.
`make esp32-file-negative` runs the full checks and tests the altered copies.
No physical board was used.

### Focused verification during development

Run the following after a checked build of the selected modules.

```sh
make axioms-modules AUDIT_MODULES="Verified.Examples.FloatCases Library.Numerics.Float64.Bessel.ScaledMaster Library.Numerics.Float64.Bessel.Compiled Library.Numerics.Float64.Tan.TanComp Library.Numerics.Burgers.ShiftEnergy Library.Numerics.Burgers.CellEnergy Library.Numerics.Burgers.BudgetMaster Library.Numerics.Burgers.BudgetFamily LeanExe.ProofKit.NaNWords TestSupport.RV32.IntSum TestSupport.RV32.PumpWin TestSupport.RV32.SramParts TestSupport.RV32.IntBoard"
make clight-rocq CLIGHT_ARCH=x86_64
```

The first target follows all declarations from these modules and their project imports.
An empty list or an external root fails. The release command `make axioms` still imports
all six roots. The second target requires a built `clight-diff` and a CompCert tree
matching the selected architecture. The default remains `aarch64` for cross builds.
The Lean Clight model distinguishes NaN propagation on x86-64 and AArch64.
The real aligned runner check is `make native-aligned-smoke`. It uses the
same CompCert tools as `make native-aligned-verified` and keeps its temporary
files separate from the full suite.

### Proof and test notes

The original tally omitted one evaluation of `v_x` in the spatial derivative.  The
checker evaluated 19 series per cell and reserved 18.  For the second held-out case,
1,032,458 reads exceeded both the reservation of 975,114 and the limit of one million.
The checker now shares the cell enclosure of `v_x` across the two residual derivatives
and the slope.  This leaves 17 series per cell and preserves the published budgets.
The [word arithmetic example](../VKB/entries/word-cost-bounds/README.md) distinguishes
the proved arithmetic from the tally of calls.  The [benchmark](../tests/burgers/benchmark.py)
checks coefficient loads in the emitted module.

The reflector rejected calling the table wrapper from the budget guard. Passing the same
tables to `burgersCheckWith` solved that problem. The exported functions are at indices 80
and 81 in this module. The old name and arguments are unchanged. A client that hard-codes the
old index 76 must switch to name lookup.

The pinned checker exited with signal 11 during a combined replay. Both individual runs and
the isolated replay driver succeeded. To repeat the focused replay after building these modules,
run the following command from the repository root.

```sh
make replay-modules REPLAY_MODULES="Library.Numerics.Burgers.Budget Library.Numerics.Burgers.BudgetFamily Library.Numerics.Burgers.BudgetMaster"
```

`tools/affected` reports 38 changed modules. The Lake configuration change
affects all 4,556 modules and 244 registered programs. I stopped the full
build with 4.6 GB free on a 20 GB volume. The first 918 project modules had
used about 2.5 GB excluding executables. The focused 15 December rebuild
left 5.7 GiB free with 952 project modules built. The full `make axioms`
stopped at the missing `LeanExe.olean` root. The full `make vkb` needed
the unbuilt `LeanExe.A64.Proof.ProgramRuns` module. Eight entries
whose dependencies were available passed the knowledge-base checker,
including the RV32 step and image-tail entries.

A release still needs the full build, axiom audit, replay, knowledge base,
case and file checks. Repeat `make esp32-file-negative` in a single
invocation on the release revision. The AArch64 measurements require an
AArch64 host. No board tests, release record, pull request or merge were
performed.

## Delivery order

| Milestone | Start when | Exit condition |
|---|---|---|
| 1. Reliable verification | Immediately | Stale binaries, missing cases and unchecked imports cannot produce a passing verification report. |
| 2. Runtime and numerical accuracy | Start independent investigations now. Use milestone 1 for release evidence. | Supported engines have explicit, tested float behavior. Numerical tests enforce the published guarantees. |
| 3. Budgeted certificates | Record baseline cases now. Build on the checked runner from milestone 1. | The Burgers pilot respects a work limit and reports how many held-out cases meet tolerance at that budget. |

Group changes by subsection for review. Split proof investigations from implementation when the approach is still open. Once milestone 1 lands, the runtime fixes and the checker can ship independently.

## 1. Make verification results dependable

### 1.1 Fix native test results first

Start in [the native driver](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/tests/native/verified.sh#L12-L21), [case runner](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/tests/verified/cases.py#L23-L52) and [shell comparison](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/tests/verified/calls.sh#L7-L11). The review reproduced false passes with a stub translator. Commit those fixtures alongside the fix.

- [x] Build in a fresh directory per invocation. Publish the executable and export list together only after successful translation and linking.
- [x] Record each module’s outcome. Distinguish unsupported translation (exit 3) from absent alignment evidence (exit 4). Allow exceptions only when the suite declares them explicitly.
- [x] Count cases after export filtering. Fail a requested test with no executable cases, or route it to its documented separate suite. Check the host exit code before comparing output.

| Regression fixture | Required result |
|---|---|
| Exit 3 or 4 with an empty directory | Report the reason. An unexpected refusal fails. |
| Same refusal with an old executable present | The old executable is never invoked. |
| Host prints the expected answer and exits 1 | Fail. |
| Current executable returns a wrong answer | Fail and show the input, expected result and actual result. |
| Current executable returns the right answer | Pass and report a positive execution count. |

**Acceptance.** Run both `make native-verified` and `make native-aligned-verified` twice, once clean and once with prior outputs present. The executed and explicitly skipped sets must agree across runs of the same target.

### 1.2 Check coverage by module and export

- [ ] Compare actual executions against the public application exports in each emitted module. Record separate suites and exclusions with reasons. Fail on any unexplained loss of coverage. Report result checks and allocation checks separately.
- [x] Close the nine gaps in [the shared case mapping](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/tests/verified/library-cases.txt#L19-L30). Reuse [existing binary32 cases](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Verified/Examples/Cases.lean#L586-L596). Add permanent cases for the remaining functions using nonsquare matrices and asymmetric trees.

| Module | Exports to add | Coverage goal |
|---|---|---:|
| `liblinalg64` | `matVec`, `matMul`, `matMulT`, `add` | 7/7 |
| `liblinalg32` | `axpyArray32`, `matVec32` | 5/5 |
| `libtrees` | `sum`, `height`, `insert` | 8/8 |

**Acceptance.** Exercise all 20 exports through their own Wasm files. Temporarily remove one mapping and verify that `make cases` names the missing pair and fails. Inventory the remaining modules before enforcing repository-wide coverage.

### 1.3 Make checked builds identifiable

- [x] Guard standalone axiom and file checks against imports from [the cached fast configuration](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/docs/verified-manual.md#L1075-L1081). Preserve fast builds for development.
- [ ] Record the revision, toolchain, build mode, file digest, theorem and executed tests for each released artifact. Schedule a full `leanchecker` replay on the pinned toolchain and report it separately from the axiom walk.

**Acceptance.** Immediately after a fast build, `make axioms` and `make file-floats` must each select checked dependencies or stop with recovery instructions. After `make build` both must succeed.

## 2. Close runtime and accuracy gaps

### 2.1 Define portable floating-point behavior

The review found nine mismatches in 23 minimal V8 probes of [the conversion instructions](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Verified/Compile.lean#L123-L151). The first task is to establish the result on real emitted files.

- [x] After the checked float build, run `make file-floats cases-floats file-floats32 cases-floats32` and `make float-bits` on `build/verified`. Compare the same inputs on V8 and the [configured Wasmtime host](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/hosts/wasmtime-host.c#L393-L405).
- [x] Add arithmetic-generated NaNs, both signs of zero, subnormals, infinities, memory round trips and returned values. Keep integer inputs that encode NaNs.
- [ ] Document which engines support bit-exact behavior today. For portable output, prove that NaN normalization covers every observable bit pattern and benchmark the extra instructions.

**Acceptance.** Require zero bit mismatches on the expanded suite for each engine advertised as bit-exact. Keep the engine restriction visible until that condition holds. Record the engine version and artifact digest with each run.

### 2.2 Strengthen numerical tests and Bessel guarantees

- [x] Make both `hypot` accuracy drivers enforce [finiteness, positivity and exact special cases](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Library/Numerics/Float64/Hypot/Spec.lean#L28-L46). Inject infinity for a largest-finite reference and zero for a smallest-positive reference. Both must fail even though each differs by one representable step.
- [x] Reproduce [the order-171 Bessel case](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Library/Numerics/Float64/Bessel/README.md#L279) on Lean and Wasm at `x = 0x1.f324ae2682cfdp+0`. Add adjacent input words and negative-order variants. Prototype scaling before the overflowing product, then prove the revised error and finiteness bounds for these six inputs.
- [ ] Prove a general bound for other inputs admitted by the recovery guard.
- [x] Track the [general-order accuracy gap](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Library/Numerics/Float64/Bessel/Master.lean#L122-L135) separately. Use order 10 at `x = 10` as a concrete target for expanding the theorem’s domain.

**Acceptance.** Run `make accuracy-HypotAccuracy float64-check` and `make accuracy-BesselAccuracy file-bessel cases-bessel`. For the order-171 fix, require a finite answer within the strengthened bound on both paths. The current theorem permits infinity here.

## 3. Deliver a Burgers checker with a work budget

### 3.1 Freeze the benchmark before changing the algorithm

- [x] Start with [the published Galerkin cases](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Library/Numerics/Burgers/README.md#L84-L88). Freeze inputs, tolerances, work limits and a separate held-out set spanning viscosity, mode count and time horizon.
- [x] Record counts for certified within tolerance, bound above tolerance, inconclusive, invalid and over budget. Also record bound width, work consumed and elapsed time on a named machine. Report the baseline `0.116` bound and the `5.3 × 10⁻⁶` reference estimate separately.

### 3.2 Bound work and make outcomes explicit

- [x] Preserve the existing export. Add a budgeted entry point with a distinct over-budget result and overflow-safe accounting for validation, grid dimensions, modes and polynomial terms. Define the work unit and prove an upper bound. Measure elapsed time separately.
- [x] Reject excess work before entering [the nested scans](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Library/Numerics/Burgers/Program.lean#L132-L167). Test just below, at and above the budget, including the valid `65,536 × 65,536` grid. Prove that stopping after an irreversible failure preserves the original outcome.
- [x] Generate typed results for [Burgers](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Library/Numerics/Burgers/Spec.lean#L72-L88) and [LineRatingForecast](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Demos/LineRatingForecast/Spec.lean#L60-L78). Test all four legacy codes. Codes 2 and 3 swap meanings between these exports. An upper bound above tolerance leaves the actual error undecided.

**Acceptance.** Over-budget requests never enter the expensive scan. Within budget, the new entry point agrees with the original checker before any tightening changes. Run `make burgers lineratingforecast` and check the new export’s file theorem.

### 3.3 Tighten the certificate

- [ ] Compare shifted local time polynomials with verified joins and integration of squared spatial cell bounds, one change at a time. Preserve the [uniform-in-time error guarantee](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Library/Numerics/Burgers/Master.lean#L27-L43) for every classical solution.
- [x] Prove a sufficient condition for a finite certificate on a nontrivial input family. Keep solution existence explicit as a separate premise.

**Adoption decision.** At the frozen budget and tolerances, require more held-out cases certified within tolerance, no loss of previously certified cases and no work-limit violations. If the experiment misses that target, retain the budgeted baseline and publish the comparison.

## Independent follow-ups

- [x] **ESP32-C3 images.** Check the echo, integer sum and sliding-window files after generation. The [three rehashed mutations](#esp32-c3-image-checks) each failed at the expected kernel decision. Physical board runs remain separate.
- [ ] **Native performance.** Repeat [the AArch64 placement benchmarks](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/README.md#L193-L205). If the reported gains persist, extend whole-program proofs to aligned translation before changing defaults. Revisit [nested argument copies](https://github.com/exaspec/leanexe/issues/76) when a measured workload justifies it.

## Merge checklist

Follow [the repository’s verification workflow](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/AGENTS.md#L5-L15) from its root.

- [ ] Run `tools/affected`, build the listed targets with `lake -R build` and run the affected file, case and image checks. Use `make cases` when the shared generator changes.
- [ ] Run `make build`, `make axioms` and `make layout doc-links`. Review diagnostics and the allowed axioms for every changed proof.
- [ ] Run `make check` for each milestone. Attach the revision, environment, results, skips and outstanding assumptions to the release record.
