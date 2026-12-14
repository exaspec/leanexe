# LeanExe development plan

13 December 2026 · [Branch review2](https://github.com/exaspec/leanexe/tree/review2)

## Results on review2

The branch starts at [`00dccfa`](https://github.com/exaspec/leanexe/tree/00dccfafce09843126f990971f08e3f9bc159433).
The checks below ran on Linux x86-64 with Lean 4.36.0 and Wasmtime 44.0.0. Checked boxes track
implementation. The merge checklist remains open.

| Area | Evidence | Remaining work |
|---|---|---|
| Native runner | Five runner tests and two status tests passed. An actual aligned translation of `poly` refused with exit 4 in both fresh and stale directories. The stale binary and export list disappeared. | The regression tests use stand-ins for translation and linking. Repeat both full native suites with CompCert 3.18. |
| Export coverage | 52 focused Wasmtime calls passed across 20 of 20 application exports of the two linear algebra modules and the tree module. Two calls included allocation checks. Removing each of `matVec32`, `matMulT` and `height` from the focused report in turn failed the audit by name. | Run the full shared corpus and review the inventory for the other modules. |
| Checked imports | After a real fast build in a separate checkout, both `make axioms` and `make file-floats` stopped. A checked rebuild restored the guard and a focused axiom test. | Run the full axiom walk, replay and release record. |
| Float bits | The two file proofs passed. Wasmtime matched all 75 raw bit checks on the emitted files. V8 13.6.233.17-node.66 disagreed on 24 NaN encodings. Strict mode failed on all 24. | The [engine restriction](design.md) remains. Portable normalization and its proof are open. |
| Numerical tests | `make accuracy-HypotAccuracy` matched 123,014 integer references. `make float64-check`, `make accuracy-BesselAccuracy` and `make lineratingforecast` passed. The emitted Bessel module matched Lean on 306 focused cases. | Agreement includes six spurious infinities around order ±171. The scaled final step was finite on all six, with worst error 22.936 modulus units. It remains a test-only prototype. Order 10 at 10 now has regression inputs but no expanded theorem. |
| Burgers | The new [master theorem](../Library/Numerics/Burgers/BudgetMaster.lean), file proof, 127 Wasm cases with allocation checks, 75 rational reference checks and frozen benchmark passed. Three new proof modules passed separate kernel replay. | Neither [tightening experiment](../Library/Numerics/Burgers/README.md#comparison-on-the-frozen-inputs) raised the held-out count above two of four. Keep the budgeted baseline. The experimental joins and squared-cell aggregation have no proof. |

The bound of 0.116299 on the published 64 × 32 grid and the sampled error estimate of
0.000005291 answer different questions. The first bounds the error under the solution
hypotheses. The second measures the difference from a finer numerical reference. Time
shifting reduced the experimental number on this case to 0.005720, while the remaining
admitted held-out miss still measured 0.017383 against tolerance 0.01.

### Focused verification during development

Run the following after a checked build of the selected modules.

```sh
make axioms-modules AUDIT_MODULES="Library.Numerics.Burgers.ShiftEnergy Library.Numerics.Burgers.CellEnergy Library.Numerics.Float64.Bessel.Scaled LeanExe.ProofKit.NaNWords LeanExe.RV32.Proof.Step"
make clight-rocq CLIGHT_ARCH=x86_64
```

The first target follows all declarations from these modules and their project imports.
An empty list or an external root fails. The release command `make axioms` still imports
all six roots. The second target requires a built `clight-diff` and a CompCert tree
matching the selected architecture. The default remains `aarch64` for cross builds.
The Lean Clight model distinguishes NaN propagation on x86-64 and AArch64.

### Proof and test notes

The first word-cost calculation counted six series in the time derivative. Expanding the
two product terms gave seven. Counting the shorter derivative rows then reduced the
reservation for the second held-out case from 1,032,458 to 975,114. That admitted the
case at its frozen limit of one million. The [word arithmetic example](../VKB/entries/word-cost-bounds/README.md)
explains the proof and what still depends on source inspection. The charge covers coefficient
accesses. It does not limit elapsed time or host memory.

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

The full `tools/affected` report includes 4,541 modules and 243 registered files after the
Lake executable change. Only focused checked builds were run here. A release still needs the
full build, all case and file checks, and the ESP32 image checks. The AArch64 measurements
require an AArch64 host. No board tests, release record, pull request or merge were performed.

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

- [ ] After `make build`, run `make file-floats cases-floats file-floats32 cases-floats32`, then `make float-bits` on `build/verified`. Compare the same inputs on V8 and the [configured Wasmtime host](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/hosts/wasmtime-host.c#L393-L405).
- [x] Add arithmetic-generated NaNs, both signs of zero, subnormals, infinities, memory round trips and returned values. Keep integer inputs that encode NaNs.
- [ ] Document which engines support bit-exact behavior today. For portable output, prove that NaN normalization covers every observable bit pattern and benchmark the extra instructions.

**Acceptance.** Require zero bit mismatches on the expanded suite for each engine advertised as bit-exact. Keep the engine restriction visible until that condition holds. Record the engine version and artifact digest with each run.

### 2.2 Strengthen numerical tests and Bessel guarantees

- [x] Make both `hypot` accuracy drivers enforce [finiteness, positivity and exact special cases](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Library/Numerics/Float64/Hypot/Spec.lean#L28-L46). Inject infinity for a largest-finite reference and zero for a smallest-positive reference. Both must fail even though each differs by one representable step.
- [ ] Reproduce [the order-171 Bessel case](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Library/Numerics/Float64/Bessel/README.md#L279) on Lean and Wasm at `x = 0x1.f324ae2682cfdp+0`. Add adjacent input words and negative-order variants. Prototype scaling before the overflowing product, then prove the revised error and finiteness bounds.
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

- [ ] **ESP32-C3 releases.** Add an `esp32-file-theorems` target after [image generation](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/Makefile#L767-L786) for echo, integer sum and sliding-window images. Flip a byte and recompute its checksum. The theorem check must still fail. Keep physical board results separate.
- [ ] **Native performance.** Repeat [the AArch64 placement benchmarks](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/README.md#L193-L205). If the reported gains persist, extend whole-program proofs to aligned translation before changing defaults. Revisit [nested argument copies](https://github.com/exaspec/leanexe/issues/76) when a measured workload justifies it.

## Merge checklist

Follow [the repository’s verification workflow](https://github.com/exaspec/leanexe/blob/00dccfafce09843126f990971f08e3f9bc159433/AGENTS.md#L5-L15) from its root.

- [ ] Run `tools/affected`, build the listed targets with `lake -R build` and run the affected file, case and image checks. Use `make cases` when the shared generator changes.
- [ ] Run `make build`, `make axioms` and `make layout doc-links`. Review diagnostics and the allowed axioms for every changed proof.
- [ ] Run `make check` for each milestone. Attach the revision, environment, results, skips and outstanding assumptions to the release record.
