# Proof and review notes

## History refinement

The VKB entries on [operation streams](../../VKB/entries/operation-stream-refinement/README.md)
and [non-vacuous statements](../../VKB/entries/non-vacuous-statements/README.md)
suggested proving both directions of acceptance and separating replay from the
constant-size state. I used a witness anywhere in the history with an explicit
condition on the intervening events. This makes freshness auditable without
reference to the state machine. `fresh_cons` reduces each such query by one event.

The first simplification of the state transition looped when boolean negation and
symmetric equality rewrites were included. Simplifying constructors first and
letting `grind` handle the remaining propositional goals works with only the
pinned Lean toolchain and LeanExe.Base. `accept_ite` exposes the accepting branches
of nested decisions without relying on tactics outside those imports.

`authorize_iff` compares replay with the independent policy, including refusal on
a gap and refusal of the turn-only case. This is an equivalence over histories.
It does not justify treating an arbitrary supplied history as a legal run.

## Arbitrary input streams

The inductive argument uses a separate, noncomputable journal. It records an
action according to the history predicate while the executable calls the flag
checker. Splitting on the executable decision and using both directions of
`check_iff` avoids rewriting the decision procedure under a dependent conditional.
`run_sound` compares their results for every finite input list. The conflict
theorem inspects the actual flags. `completion_order` extracts an issue followed
by a clear observation from the historical witnesses. In particular, the
presence of both events in either order would have been too weak.

A clean episode with the designated passage and authorization is a symbolic
accepting witness for every valid plan. The layer cannot prove that a host will
supply that evidence or that an observed aircraft obeys an issued clearance.

## Passage evidence

The numerical proof needed a monotonicity step for the product of observation age
and speed before linear arithmetic could finish. The lower bound is sharp under
the independent bounds in the model. A constant-speed track attains it, so an
empty trajectory set cannot explain a successful certificate. The adapter proof
first pulls an observed fact back through the journal, then through the list of
readings. This excludes bypassing the calculation with a raw passage event.

## Wake timing

I checked the four clauses against an implementation organized by pattern
matching. Exhaustion of the two nine-constructor types establishes the result
for arbitrary candidate durations. The timing proof then quantifies over two
clock intervals. The latest admissible roll start and the earliest admissible
current time witness the necessity of the comparison. This also explains why
the start of a clearance or a nominal clock value would give a weaker test.

## Fixed-size checks

The [word budget entry](../../VKB/entries/word-cost-bounds/README.md) suggested
checking order before arithmetic. I used subtraction to compare the elapsed
time with the minimum so the maximum timestamp does not need an extra word.
The zero-duration fallback for an unsupported pair requires its own guard.
The positive flag and the exact reference agree including that case.
`UInt64.toNat_inj` handles the zero word directly. Asking arithmetic
automation to derive a word equality from the cast alone did not close it.

## Export and stream proofs

The independent crossing review identified two distinct host claims.  Lookup by name selects the entry and its type, while the call theorem applies at the entry index.  The [module proof](Export.lean) checks both, including readiness at the initial store.  The [file theorem](File.lean) names the same compiled module in the encoder, decoder, validity, and semantic claims.

The [representation of structures and enumerations](../../VKB/entries/flat-instances/README.md) lets the compiler use the original typed wake function.  Both directions of the category encoding hold on the specified range.  Bounding each category word before decoding prevents an invalid word from reaching the last branch of the decoder as category I.  The wake proof quantifies over rational times in the supplied windows and leaves rounding to the caller.

The transition carries the eight state flags in one word.  The single-step proof checks the detailed response before the [stream proof](Stream.lean) uses induction on the messages.  The [compiled stream theorem](StepExport.lean) makes the state passed between consecutive calls explicit.  Reordering, dropping, or repeating a message changes the stream to which the theorem applies.

## Authority across episodes

The final owner of a runway alone cannot distinguish a valid transfer from an overwrite.  The [history proof](AuthorityProof.lean) rules out a second grant before a matching release of the first.  `intervening_release` applies even when both grants name the same owner.

The [host proof](SharedHost.lean) relates every entry of both tables to the state after the same requests.  `Storage.Represents.preserve` handles the selected episode and runway using the result of one call and proves that every other entry still agrees.  In the [sequence proof](SharedExport.lean), induction starts from any pair of tables satisfying this relation.  It covers interleaved requests and includes refusals.  The [file theorem](SharedFile.lean) covers every finite sequence from empty tables with the prescribed bindings.

The [recovery procedure](Recovery.lean) checks generation, destination, sequence, and length before restoring state.  Replacing one request with another at the same position can preserve all four checks.  Recovery assumes that the caller preserves the original requests and their interpretation, including the airport configuration and the binding of episodes to plans.

## Route order

A route can visit the same crossing twice.  The [route proof](Routing.lean) splits the sequence at a specified occurrence in the list of crossing requirements.  Each side of the split has its own route derivation.  An empty route requires a known vertex, which includes a sink that has no outgoing segment.

By the [trip theorem](Itinerary.lean), `mayCross` accepts a visit exactly when the trip is valid, the visit is the first without a completion report, and the shared policy permits the proposal.  `eligible_step` locates its crossing segment and shows that each earlier visit has a report under a different episode key.  The caller supplies the marked holds, the edges, and the aircraft’s current visit.  The caller also applies the route and journal checks outside the compiled modules.

## Axiom audit

The original count below omitted imported theorems.  In a Lean module an imported theorem can appear as an axiom constant even though `Lean.collectAxioms` returns the dependencies of its proof.  The [corrected audit](Axioms.lean) checks every visible ATC declaration and requires `run_sound` to occur in the scan.  It rejected an imported theorem whose forbidden dependency lay outside the namespace.  The separate repository walk checks the compiled modules and their dependencies.  The file checks read the emitted bytes during elaboration.

## Export of the ground operations proofs

The original export command imports the crossing cases.  Later results such as [the representation theorem for reopening observations](ReopeningInput.lean) require other imports.  Under Lean 4.36.0 the old command reported a missing constant, returned status zero, and wrote only a header when I requested that theorem alone.  The [driver](../../tests/atc/proofs.sh) imports the entire audit, sets `LEAN_ABORT_ON_PANIC=1`, and checks each exported statement against the build.  The [statement check](../../tests/atc/Export.lean) rejected both the header and a proof of `True` under the expected name.  Both kernels accepted the latter proof on its own.

The export uncovered a separate [recursion limit](../../VKB/entries/kernel-evaluation-costs/README.md) in `lean4lean` when it checked the generated proof for the [rescue deadline](Rescue.lean).  I replaced the inferred decision procedure with `Nat.decLt _ _` on the same natural numbers.  [The boundary test](RescueCases.lean) accepts restoration at 48 hours and reports a missed deadline one second later.  Both checkers accepted the complete export with the revised proof.

For the [terminal separation file](TerminalFile.lean), Lean’s kernel accepted the export and `lean4lean` reported `(kernel) deterministic timeout` at `Demos.ATC.Terminal.compiled.radar.denote_eq`.  I exported that theorem alone from [the compiled program](TerminalVerified.lean).  The statement matched the build.  On the same export, `lean4lean` failed at `lazyDelta=1071` and passed at `lazyDelta=1072`.  The [version bundled with Lean 4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt#L1047-L1054) uses [1,000 by default](https://github.com/Kha/lean4lean/blob/lean4-bundle-4.35/Lean4Lean/FuelConfig.lean).  The [driver](../../tests/atc/proofs.sh) sets this bound to 2,000 for [comparisons that unfold definitions](https://github.com/Kha/lean4lean/blob/lean4-bundle-4.35/Lean4Lean/TypeChecker.lean#L756-L798).

## Verification of the three WebAssembly files

At [the checked revision](https://github.com/exaspec/leanexe/tree/adba70eb442a98ec012de9d9eaf53646e421f44b/Demos/ATC), I ran `LEAN_NUM_THREADS=1 make verification-record WORKERS=6` with Lean 4.36.0 on AArch64.  The full test suite, the import check, and kernel replay of the built project modules passed.  The [separate export check](README.md#recheck-the-proofs) with `leanchecker` and `lean4lean` passed for the source results named in [the audit](Axioms.lean).

The [file targets](Interface.md#build-and-replay) checked the proofs against the emitted bytes.  These checks ran after emission, outside the module replay.  The axiom reports for [the decision file](File.lean), [the single-plan file](StepFile.lean), and [the shared file](SharedFile.lean) listed `propext`, `Classical.choice`, and `Quot.sound`.

Wasmtime and the native AArch64 executables agreed with Lean on every [registered ATC case](../../tests/TestSupport/ATC).  The cases exercise all four application exports.  The separate [aligned build](../../tests/native/verified.sh) skipped the three ATC modules because they lack alignment proofs.

## Original source checks

On Lean 4.36.0 the build-time namespace audit covered 66 theorems, including
generated declarations. The 39 explicitly named theorems also passed individual
axiom reports. The default kernel and lean4lean accepted the export of the
principal results, containing 4,454 declarations. A fresh kernel replay of
Demos.ATC.Replay passed. The multi-module leanchecker invocation on the namespace
crashed here, while replaying the modules one by one succeeded. The bundled
lean4lean could not read the toolchain's module header directly. Reading the
export avoids both issues. The [demo guide](README.md) includes the commands.
