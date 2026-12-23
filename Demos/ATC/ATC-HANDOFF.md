# LeanExe ATC development handoff

**December 23 update.**  The [full check of the ground operations programs](review.md#verification-of-the-ground-operations-programs) passed with a correction to CompCert’s AArch64 stack allocation.  Both kernels accepted the [principal and file proofs](README.md#recheck-the-proofs).  The compiler at tag `v3.18` produced a position relief executable that failed with `SIGBUS`.  The [compiler comparison](review.md#aarch64-stack-alignment) identifies the upstream revision that passed the registered ATC cases.

**December 22 update.**  The [ground operations programs](Ground.md) include taxi routes, runway reservations, departures, arrivals, airport conditions, and emergency traffic.  The [current proof check](README.md#recheck-the-proofs) uses `Demos.ATC.Axioms` so that it can export results from all these modules.  The command under “Evidence at the checked revision” uses `Demos.ATC.Cases` for the December 19 source.

**December 21 update.**  The [source revision for the three WebAssembly files](https://github.com/exaspec/leanexe/tree/adba70eb442a98ec012de9d9eaf53646e421f44b/Demos/ATC) covers crossing and wake queries, single-plan transitions, and [shared authority over a physical runway](README.md#shared-authority).  The [WebAssembly guide](Interface.md) gives the arguments and reproduction commands.  The [full check and kernel replay](review.md#verification-of-the-three-webassembly-files) passed.  The [route query](README.md#routes-and-crossing-order) and [journal recovery](README.md#recovery-from-a-trusted-journal) run outside the compiled modules.  The December 19 handoff records the starting point.

**December 19, 2026** · [exaspec/leanexe](https://github.com/exaspec/leanexe) · [branch `atc`](https://github.com/exaspec/leanexe/tree/atc/Demos/ATC) · [checked source at `5477999`](https://github.com/exaspec/leanexe/tree/5477999a1d63acc24b28ad59b9acaa0b752d8bac/Demos/ATC)

**The next deliverable is a verified, runnable WebAssembly artifact for the crossing decision.** The Lean specification, executable Lean checker and source proofs exist. At this snapshot there is no ATC `verified_compile` declaration, emitted Wasm module, file theorem or Wasmtime case registration. A broad build timed out while compiling dependencies. No diagnostic established that the ATC functions fail to compile.

This is a research simulation. The results do not grant operational authority, establish full FAA compliance, certify an installation or prove collision freedom.

## Brief to paste into the next session

> Continue work in `exaspec/leanexe` on the existing `atc` branch. Read `AGENTS.md` at the root and `ATC-HANDOFF.md`, `requirements.md` and `review.md` under `Demos/ATC`. Preserve later work. Give short progress updates, commit coherent milestones and push to `atc` frequently. Reproduce the checked ATC examples. Then actually compile `Words.crossingMet` with LeanExe, prove the exported call implements the history policy under explicit representation assumptions, emit the file, verify its bytes and run the Wasmtime cases. Extend that work to wake timing. Keep the independent FAA specification valuable in its own right. Prove general properties across airports and histories. Use JFK as a test case. Distinguish FAA requirements, local procedures, modeling assumptions and conservative policy choices. After the artifact work, design shared runway authority before adding concurrent operations. Report exact commands, proof evidence and remaining limits.

If reading a detached copy, [open the demo directory](https://github.com/exaspec/leanexe/tree/atc/Demos/ATC) for the relative links. Sections 1–3 cover build and verification. Sections 4–6 cover semantics, regulatory scope and the development plan.

## 1. Recover the right revision

| Item | Value |
|---|---|
| Branch point on `main` | `2e40ee3926e3398f14e257e7bb950ce5708b1278` |
| Last checked implementation and audit before this document | `5477999a1d63acc24b28ad59b9acaa0b752d8bac` |
| Lean and Lake | Lean 4.36.0, as pinned in [lean-toolchain](../../lean-toolchain). Use the matching Lake. |
| Proof dependencies | [lake-manifest.json](../../lake-manifest.json) and [lakefile.lean](../../lakefile.lean). Both Talos packages use `468f66de75d4386ebe08808af2cb6970257ec6f2`. |
| Artifact tools at this revision | [wasm-tools 1.251.0](../../.wasm-tools-version) and the [Makefile](../../Makefile) Wasmtime 44.0.0 C API host |

For a fresh checkout use the existing branch.

```sh
git clone --branch atc https://github.com/exaspec/leanexe.git
cd leanexe
git status --short --branch
git log -10 --oneline
git merge-base --is-ancestor 5477999a1d63acc24b28ad59b9acaa0b752d8bac HEAD
```

In an existing checkout inspect local changes first, fetch the branch and switch when safe. Compare local and remote tips. The snapshot hash is a reference point. Preserve later work and use ordinary fast-forward pushes to `origin atc`. Leave `main` unchanged.

Read [AGENTS.md](../../AGENTS.md) before editing. Keep [review.md](review.md) current with failed approaches, evidence and assumptions. Search the [VKB](../../VKB/README.md) before proof work. Relevant entries cover [history safety](../../VKB/entries/history-safety-theorems/README.md), [non-vacuity](../../VKB/entries/non-vacuous-statements/README.md), [word refinement](../../VKB/entries/word-machine-refinement/README.md), [specification call theorems](../../VKB/entries/spec-call-theorem/README.md) and [file theorems](../../VKB/entries/file-theorems/README.md).

## 2. Reproduce the working baseline

From the repository root, use a complete Linux Lean installation through Elan, Git, GNU Make, Bash and Node. The host and regression drivers also need a C compiler, curl, unzip, `uv` and the pinned `wasm-tools`. Run Python tools with `uv run`. Preserve the pinned manifest and checked caches. For a cold checkout consider `lake exe cache get` for the pinned Mathlib dependencies if available and disk permits. Record cache failures separately.

```sh
lean --version
lake --version
df -h .
lake -R build Demos.ATC.Axioms Demos.ATC.Replay
lake env lean --run Demos/ATC/Replay.lean
tests/axioms.sh Demos/ATC/Axioms.lean
make layout doc-links
git diff --check
```

**Use a kernel-checked build for every proof claim.** The repository's fast setting skips kernel checks and Lake can retain that setting. Re-elaborate with `lake -R build` without the fast flag or use `make build`. An axiom report cannot detect skipped kernel checks. Review diagnostics and rerun the audit after a successful build if an earlier step failed.

### Evidence at the checked revision

| Check | Result |
|---|---|
| Focused Lake build | `Demos.ATC.Axioms` and `Demos.ATC.Replay` completed, 27 jobs. |
| Executable tests | 40 `#guard` checks in [Cases.lean](Cases.lean) and `scenario_answers` proved with `decide +kernel`. The replay ran. |
| Axiom checks | 39 explicitly named theorems audited individually. [Axioms.lean](Axioms.lean) scanned 66 theorem declarations in the imported namespace, including generated ones. Only `propext`, `Classical.choice` and `Quot.sound` appeared. |
| Proof replay | Individual modules passed kernel replay. A fresh replay of `Demos.ATC.Replay` passed. Lean's kernel and `lean4lean` accepted the export of the principal results, covering 4,454 declarations including dependencies. |
| Repository checks | Source layout, link validation, eight documentation tests and whitespace checks passed at this revision. |

These counts have different scopes. The exported dependencies include supporting Lean declarations. For the separate check, select the 15 results listed by [Axioms.lean](Axioms.lean). The output here is a Lean proof export, separate from any WebAssembly binary.

```sh
mkdir -p build/atc
lake env leanexport Demos.ATC.Cases -- \
  $(awk '$1 == "#print" && $2 == "axioms" {print $3}' Demos/ATC/Axioms.lean) \
  > build/atc/proofs.jsonl
lake env leanchecker --from-export build/atc/proofs.jsonl
lake env lean4lean --import build/atc/proofs.jsonl
```

### Previous host and failures

The temporary workspace started with about 4.1 GiB free and 9.7 GiB of RAM. A reduced Lean distribution occupied about 2.6 GiB. It omitted static archives needed by some native builds. Use a full pinned toolchain and persistent storage with room for source dependencies, object files and hosts. No minimum hardware requirement was measured.

| Symptom | Interpretation and recovery |
|---|---|
| `timeout -k 8 115 lake -R -K leanThreads=1 build Demos Demos.ATC.Replay` returned 124 | The 115-second limit expired in Mathlib. The last logged module was `Mathlib.Util.CountHeartbeats`. About 572 MiB remained. There was no out-of-space diagnostic. Isolate the compiler target below, warm dependencies and allow time for a checked build. |
| `leanchecker Demos.ATC` exited 139 | The aggregate invocation crashed. Replaying one module at a time worked. `lake env leanchecker --fresh Demos.ATC.Replay` is the focused form of the successful fresh replay. |
| Direct `lean4lean` module read reported an incompatible header | The JSONL export path above worked with the bundled checker. |
| Documentation tests could not create temporary files | The host lacked a writable default temporary directory. Setting `TMPDIR` to an existing writable directory resolved all eight tests. |

The full `make build`, `make check`, repository-wide axiom walk and ATC Wasm validation remain outstanding. The source-only checks use a much smaller import graph than the compiler.

## 3. Build the first verified artifact

This section describes proposed work. The GCD example already exists. The ATC compiler module, registry rows, emitted file and new Make targets below do not exist at the snapshot.

### A. Check the toolchain

Start with the [repository's GCD example](../../README.md#commands). This exercises the verified compiler, emission, validation and host on an existing program. It also builds many dependencies needed for the ATC compiler module. Use the repository guidance on diagnostic timeouts and retain the first failing module and error.

```sh
make build/tools/leanexe-wasmtime-host
lake -R build Library.Numerics.Arithmetic.Gcd.Compiled
mkdir -p build/verified
lake env lean --run tools/Emit.lean \
  Library.Numerics.Arithmetic.Gcd.Compiled Library.Numerics.Arithmetic.Gcd.compiled.module \
  build/verified/gcd.wasm
wasm-tools validate build/verified/gcd.wasm
build/tools/leanexe-wasmtime-host call build/verified/gcd.wasm gcd i64 i64:48 i64:18
```

The expected result is `6`. If host setup fails, continue independent Lean compilation and proof work. For compiler issues, isolate the affected dependency and consult the [verified compiler manual](../../docs/verified-manual.md) and [trusted base](../../docs/trusted-base.md).

### B. Compile one Boolean decision first

Start with [Words.lean](Words.lean) in namespace `Demos.ATC.Words`. Leave the event log, arbitrary natural-number identifiers and rational trajectories in the reference layer. Only the first-order executable definitions need reflection. This is an **untested starting point** for a new `Demos/ATC/Verified.lean`.

```lean
module

public import Demos.ATC.Words
public import Verified.Reflect.Command

@[expose] public section

namespace Demos.ATC.Verified

open Demos.ATC.Words

verified_compile compiled := [crossingMet]

end Demos.ATC.Verified
```

Build `lake -R build Demos.ATC.Verified` after creating it. Inspect the generated declarations, parameter representation, actual exports and indices. Do not copy an index from another demo. Use the scalar pattern in [Gcd/Compiled.lean](../../Library/Numerics/Arithmetic/Gcd/Compiled.lean) and Boolean examples in [Frontend.lean](../../Verified/Examples/Frontend.lean). In a namespace ending in `Verified`, use `_root_.Verified` when referring to the compiler's namespace.

**Crossing interface.** The nine Boolean arguments to `crossingMet` in Lean order are

```text
valid  gap  same  conditional  approved  passed  due  issued  reserved
```

The only positive vector is `1 0 1 0 1 1 0 0 0`. The first argument is the validated airport/plan predicate. The third says the proposed movement equals the planned crossing, including issuer. The remaining inputs come from the proposal and represented state. The raw flag function cannot establish their authenticity. Canonical LeanExe Booleans use one i64 word each. Either constrain callers to the represented domain or add a validated word decoder and prove its handling of malformed tags. Keep host argument order distinct from the reversed operand list seen in some Wasm semantics statements.

**Target theorem.** Given a represented state, documented identity comparisons, correctly represented arguments and required machine premises, the exported call terminates without a trap and returns the positive Boolean exactly when `Policy.Allows a p h (.cross c cond)` holds. Compose the call result with `Words.crossingMet_iff`. Use `replay_represents` and `run_sound` for reachable states. A false Boolean combines rejection and insufficient evidence. Preserve the richer `Decision` wherever a reason is needed.

Check the generated `.pure` theorem if available. Otherwise inspect `.implements` and `.trapFree`, and use [Verified/Call.lean](../../Verified/Call.lean) with explicit store, representation and resource premises. For the initial store, named export and module bytes, see [Energy/Theorems.lean](../Energy/Theorems.lean). Audit the new theorems. The current ATC audit sees only its imports. Keep the lightweight source build available by importing the compiled theorems through [Demos/Verified.lean](../Verified.lean) and providing a separate compiled audit when needed.

### C. Verify the file and compare executions

Before registration, a focused emission using the proposed names would be

```sh
mkdir -p build/verified
lake env lean --run tools/Emit.lean \
  Demos.ATC.Verified Demos.ATC.Verified.compiled.module build/verified/atc.wasm
wasm-tools validate build/verified/atc.wasm
```

[Emit.lean](../../tools/Emit.lean) performs a round trip. Add a separate proof about the bytes read from the emitted file following [Energy/File.lean](../Energy/File.lean). Keep the file-reading module out of the normal pre-emission import path. Recheck it every time the module changes.

| Integration point | Proposed change, assuming the names above |
|---|---|
| [modules.txt](../../tests/verified/modules.txt) | Add `Demos.ATC.Verified:Demos.ATC.Verified.compiled.module:atc`. |
| [numerics.txt](../../tests/verified/numerics.txt) | Add `atc:Demos.ATC.Verified:Demos/ATC/File.lean`. This file also covers nonnumerical modules. |
| New `Demos/ATC/File.lean` | Use the file theorem machinery with `compiled.bytes` and the relative path `../../build/verified/atc.wasm`. Check the emitted module and export theorem together. |
| Wasmtime corpus | Follow [Energy/Cases.lean](../../tests/TestSupport/Energy/Cases.lean) for native expected answers and the case-line format. Include all 512 canonical crossing flag combinations. |
| Case driver | Wire cases into [Verified/Examples/Cases.lean](../../Verified/Examples/Cases.lean), or register a dedicated executable in [lakefile.lean](../../lakefile.lean) and [case-generators.txt](../../tests/verified/case-generators.txt). A dedicated executable simplifies focused checks. |
| Build and audit | Build the chosen generator and host. Once registered, run `make file-atc cases-atc`, inspect the actual cases and verify that the corpus is nonempty. Update the demo index only for artifact forms actually established. |

### D. Add the wake query

`Words.wakeMet` takes five Booleans (`sameRunway`, `distinctOps`, `distinctAircraft`, `full`, `timeMethod`), two `WakeClass` values (leader first), then four `UInt64` bounds (`startLo`, `startHi`, `nowLo`, `nowHi`). Inspect the reflector's support for enumeration equality. The source has no LeanExe `Flat` instance for `WakeClass`. See [Energy/Flat.lean](../Energy/Flat.lean) and [Energy/Verified.lean](../Energy/Verified.lean). If needed, implement a checked word-level class decoder, prove its mapping both ways and prevent malformed classes from producing a positive answer.

Include `wakeSeconds` before its caller in the compilation unless inlined by a supported mechanism. Combine `Words.wakeMet_iff` with `Wake.assess_iff` and `Wake.interval_iff`. Test all 81 ordered pairs, the exact 120 and 180 second thresholds, one second on either side, uncertain timestamps, reversed endpoints, maximum word and unsupported procedures. Re-run file checks and review export indices when adding functions.

### Acceptance criteria for this milestone

- [ ] Checked compilation and call theorem for each selected export. All representation, memory and depth assumptions are explicit.
- [ ] The on-disk bytes decode to the proved module. The host calls the intended exports. Positive and negative cases agree with the source.
- [ ] No `sorry`, new proof axioms or unchecked fast imports. The axiom audit covers the compiled results as well as the source.
- [ ] The report distinguishes the two compiled predicates from the uncompiled stream, identity adapter, richer verdicts and rational passage model.
- [ ] Run `tools/affected` against the actual base. Follow [the repository checks](../../AGENTS.md) for the returned targets, including `make cases` if the shared executable changed. Before integration, run the checked build, repository axiom walk, layout and documentation checks. Record any outstanding full-suite work.
- [ ] Push each completed milestone to `atc`. Report the commit, exact commands, proof statements and limitations. Keep generated binaries under the existing build conventions.

## 4. Understand the source model before changing it

The specification is a deliverable independent of the implementation. Keep the rule predicates readable by a reviewer who has never seen the eight state flags. Use named airports and incident traces for regression tests. Quantify theorems over the relevant airport configuration, participants, evidence, commands and history.

| File | Contract to preserve |
|---|---|
| [Model.lean](Model.lean) | Different ID types separate airports, strips, intersections, aircraft, controller positions and departure operations. Both runway directions refer to one physical resource. `Plan.Valid` checks a point and controller assignment against an external table and enforces the two-position profile. |
| [Spec.lean](Spec.lean) | `Fresh` uses a witness and the absence of superseding events. `FAA` contains selected clause interpretations. `Policy.Allows` combines them with stricter restrictions over a complete history. |
| [Program.lean](Program.lean) | `check` evaluates a proposal. `step` records observations and commits accepted actions immediately. It leaves state unchanged on rejected or undetermined proposals. Only `Decision.accept` is positive. |
| [Refinement.lean](Refinement.lean) | `Represents` gives each flag an independent history meaning. `initial_represents` and `update_represents` establish the invariant. `authorize_iff` gives soundness and completeness relative to the modeled policy. |
| [Safety.lean](Safety.lean) | `run_sound` relates an oldest-first input stream to the newest-first specification journal. `Safe` means every recorded action was authorized when issued and no outstanding crossing coexists with a departure reservation. This is a precise, limited safety property. |
| [Passage.lean](Passage.lean) and [Evidence.lean](Evidence.lean) | The optional adapter converts bounded motion evidence into a passage event. `passage_iff` characterizes its test. `crossing_evidence` traces an accepted proposal in that adapter to a matching sample. |
| [Wake.lean](Wake.lean) | An independent departure-pair query. `interval_iff` covers the category lookup. `assess_iff` quantifies over clock windows. `hold_exact` proves the least guaranteed deadline for an applicable pair. |
| [Cases.lean](Cases.lean) and [Replay.lean](Replay.lean) | Concrete regression cases and a human-readable demonstration. The airport and clock data are fixtures. |

### Invariants that matter in the field

- **Identity.** A plan ties an issuing position and crossing aircraft to a runway, point and designated departure operation. Fresh operation keys distinguish repeated use of the same aircraft. `departure_identity` rules out substitution by a different operation or point when the required event is absent.
- **Outstanding authority.** The runway can look empty after a clearance has been issued. A committed crossing blocks a departure reservation until a later matching clear observation and completion report. `completion_order` rules out release by stale evidence. Withdrawal of coordination cannot retract instructions already issued.
- **Readbacks.** A matching later readback discharges the modeled obligation. An earlier acknowledgment or a different aircraft or runway cannot discharge a new hold. `readback_obligations` blocks endorsement while the duty is pending. The host must actually request the missing readback.
- **Missing evidence.** A gap blocks all future proposals in that episode. A wrong passage alone yields `missingPassage` and the verdict `undetermined` in the example. A refusal under this profile does not imply an FAA violation.
- **Non-vacuity.** `crossing_possible` supplies an accepting trace for every valid plan. Keep such witnesses as the profile grows.

The trusted host must maintain one serialized, authoritative stream per physical runway, fix the plan and airport snapshot, resolve identities and messages, and supply all relevant observations. It must flag ambiguity, out-of-band instructions, changed control assignments, contradictions or lost coverage. A gap requires reconciliation before a new episode. There is no proof that independent instances sharing a runway compose, that a pilot complies, that a sensor is accurate or that a pending duty eventually gets performed.

## 5. Rule provenance and the physics boundary

The pinned interpretation is **FAA Order JO 7110.65BB Change 3**, effective July 9, 2026. The [FAA publication schedule](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap1_section_1.html) lists JO 7110.65CC for December 24, 2026. The FAA HTML URLs can change in place. Before extending the profile, obtain the dated edition, compare the relevant paragraphs and effective notices, and review applicable facility directives, letters of agreement and waivers. Keep the BB results reproducible. Record a new interpretation explicitly if a later edition changes the rules.

Use [requirements.md](requirements.md) as the clause-by-clause contract. At each revision record the source and effective date, who must act, what triggers the rule, when it must hold, permitted alternatives, exceptions, required evidence, stronger policy choices, theorem names and uncovered cases. Ask an aviation subject-matter expert to review the transcription. Proof checking alone cannot establish that the English was interpreted correctly.

| FAA source | What the demo models and where policy adds restrictions |
|---|---|
| [3-1-3(a–c)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_1.html) | Coordination, runway and point identification, and completion notification. The demo adds an explicit operation binding and applies the reporting handshake to its split-position profile. |
| [3-7-1(a), 3-7-2(a,c,g,h)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_7.html) | One explicit crossing, no traffic-conditioned pilot instruction, and the departure movement condition. The FAA condition concerns crossing the holding position markings. The demo waits for passage before endorsement and does not use the visual-turn alternative. Earlier runway crossings are assumed complete. |
| [2-4-3](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap2_section_4.html) | Selected hold-short readback duties. Correct identification and interpretation of what was said are adapter responsibilities. |
| [3-9-6(e–g)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_9.html) | Selected time intervals for full-length, same-direction departures on the same runway. Keep the recommendation about clearance timing distinct from the mandatory separation provisions. |

**Passage.** The optional model uses exact rational feet and seconds along an increasing runway coordinate. It certifies passage only when

```text
measured station − position error + minimum elapsed time × speed floor
  − maximum aft extent > upper bound on crossing station
```

The speed floor must hold over every elapsed subinterval. One instantaneous speed reading is insufficient. The equality case is inconclusive. A boundary track attains the bound, ruling out an empty-set proof. A valid inconclusive sample adds no fact. An invalid sample or a direct passage assertion through this adapter creates a gap. The bare stream checker can take trusted passage observations separately. The calculation is a simulation model, with no new regulatory minimum or authorization to substitute surveillance for required visual observation.

**Wake timing.** The lead's roll start is the clock origin. Classes A–I here describe wake categories. The separate same-runway separation categories I, II and III have different meanings.

| Leader | Follower | Time used in this profile |
|---|---|---|
| A | B through I | 180 s |
| B or D | B through I | 120 s |
| C | E through I | 120 s |
| E | I | 120 s |

All other pairs return `refer`. This also applies to unsupported procedures or invalid input windows. The conservative check compares the latest possible roll start plus the interval against the earliest possible current time. With start [99, 101] and an applicable 180 seconds, [280, 282] gives `holdUntil 281` and [281, 282] gives `intervalMet`. Word arithmetic checks order before subtraction, preventing wraparound. The caller must supply all relevant leaders. A surface reservation and a wake result remain independent, and neither permits takeoff by itself.

## 6. Regression story and longer-term direction

The [NTSB report DCA24FA164](https://data.ntsb.gov/carol-repgen/api/Aviation/ReportMain/GenerateNewestReport/194114/pdf) describes an April 17, 2024 JFK incursion. Two controllers understood the intended departure differently. See pages 1–2 and 5–6 for the sequence. The demonstration isolates DAL29 crossing 4L at H behind SWR17K and the earlier DAL550. It assumes a resolved plan and uses a hypothetical corrected sequence. It does not recreate the full incident or judge historical compliance using a later order.

| Proposal in replay order | Expected detailed result |
|---|---|
| Cross after DAL550 passes H | `missingPassage` |
| Cross after assumed SWR17K passage at H | `accept` |
| Reserve next departure while crossing is outstanding | `crossingOutstanding` |
| Reserve after observing DAL29 clear, before reporting | `crossingOutstanding` |
| Report completion | `accept` |
| Reserve next departure | `accept` |

### After the first artifact

1. **Verify the state transition and its input representation.** Bind event IDs, controller assignments, sequence and episode identity to the state. Prove decoding, invalid-input behavior, step refinement and arbitrary-stream composition. Demonstrate that a restart or delayed message cannot resurrect a stale authorization.
2. **Share authority across an entire physical runway.** Use one state with multiple aircraft, intersections and outstanding instructions. Define which movements conflict and prove that each accepted action preserves all obligations. Test simultaneous proposals, independent controller positions, reciprocal designators, abandoned departures and stale completion messages.
3. **Expand surface operations.** Introduce an airport graph, validated routes, hold points, crossing sequences, intersecting runways, vehicles and approved local exceptions. Keep JFK data separate from generic proofs. Validate a second synthetic airport early to expose accidental JFK assumptions.
4. **Integrate arrivals and departures.** Treat issuing a clearance, beginning roll, crossing a threshold and occupying a runway as distinct events. Add the applicable separation methods, wake alternatives and anticipation conditions one reviewed clause at a time.
5. **Extend to approach control and handoffs.** Use speed, latency and uncertainty to establish bounds over entire time intervals. Preserve the actual applicable FAA minima and identify discretionary judgments. For each extension prove general safety properties, a reachable positive case and examples at the limits.

The long-term aim is a reusable formal specification and checked decision procedure across airports. An optimizer may propose actions independently. Its sophistication must never substitute for evidence that the applicable rules hold.
