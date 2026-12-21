# WebAssembly calls for runway crossings and departures

The [decision module](File.lean) answers two independent questions about supplied evidence.  The [transition module](StepFile.lean) checks identities, processes one input, and returns a new state and a detailed reply.  The [shared module](SharedFile.lean) also checks the owner of the physical runway.  All three use unsigned 64-bit words and preserve the WebAssembly store.  The caller keeps the state between calls.

## Build and replay

The commands run from the repository root with the [LeanExe dependencies](../../README.md).  The first command builds the compiler and the modules for all three file proofs.  The second emits the files under `build/verified`, runs `wasm-tools validate`, and checks the proofs against the bytes read from disk.

```sh
lake -R -K leanThreads=1 build Demos.ATC.Axioms Demos.ATC.Export Demos.ATC.StepExport Demos.ATC.SharedExport \
    LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atc file-atcStep file-atcShared
make axioms-modules AUDIT_MODULES='Demos.ATC.Axioms Demos.ATC.Export Demos.ATC.StepExport Demos.ATC.SharedExport'
```

After `make build`, `make cases-atc cases-atcStep cases-atcShared` compares Wasmtime with Lean.  The [decision cases](../../tests/TestSupport/ATC/Cases.lean) cover all Boolean vectors and category pairs, malformed inputs, and clock boundaries.  The [transition cases](../../tests/TestSupport/ATC/Steps.lean) include the JFK example and each proposal from all eight-bit states.  The [shared cases](../../tests/TestSupport/ATC/Shared.lean) also test interleaved episodes, stale releases, and malformed storage.

## Independent queries in `atc.wasm`

| Export | Arguments in host order | Result |
|---|---|---|
| `crossing` | Valid plan, gap, same crossing, conditional instruction, approved, passed, readback due, issued, reserved | 1 for `1 0 1 0 1 1 0 0 0` and 0 otherwise. |
| `wake` | Same runway, distinct operations, distinct aircraft, full-length departures in the same direction, time method, leader class, follower class, start lower, start upper, current lower, current upper | 1 if all five flags equal 1 and the [wake interval](Wake.lean) holds throughout both windows.  Otherwise 0. |

The categories A through I have codes 0 through 8.  The four clock bounds count whole seconds from a common epoch and must be nondecreasing.  The caller rounds lower bounds down and upper bounds up.  A zero result includes invalid windows, unsupported pairs, and insufficient time.  The caller determines which departures require a check.

The [word proofs](Words.lean) relate the first result to the history policy and the second to the timing criterion.  The [call proofs](Export.lean) cover arbitrary input words, including invalid flags and category codes.  A caller that fabricates the evidence can obtain an answer that disagrees with the history.

## State transitions in `atcStep.wasm`

The export `transition` takes 25 words.  Arguments 1 and 2 are the airport identifier and the membership flag for the plan’s exact point and controller assignment in the active table.  The caller supplies 1 for membership and 0 for absence.  The module checks the airport match, controller distinction, departure runway, and aircraft distinction.

| Positions | Contents |
|---|---|
| 3–12 | Plan identity fields |
| 13 | Prior state |
| 14 | Message tag |
| 15 | Conditional instruction flag for tag 8 |
| 16–25 | Message identity fields |

Both identity blocks use the same order.  The first six fields are the crossing airport, physical strip, point, crossing aircraft, issuing position, and local control position.  The last four are the departure airport, physical strip, departing aircraft, and operation.  Every field represents a key in its own domain.  The [comparison proofs](Message.lean) preserve all 64 bits.

| Tag | Input | Relevant message fields |
|---:|---|---|
| 0 | Gap | None |
| 1 | Verbal coordination | Complete plan |
| 2 | Withdrawal | None |
| 3 | Passage | Departure and observed point, including both runway identities |
| 4 | Observed turn | Departure.  The passage-only profile records no passage for a turn. |
| 5, 6 | Hold short, readback | Crossing aircraft and runway |
| 7 | Clear | Crossing aircraft, runway, point, and issuer |
| 8 | Propose crossing | Same fields as clear, plus the condition flag |
| 9 | Report completion | None |
| 10 | Reserve departure | Departure |

Unknown tags and condition values above 1 on tag 8 record a gap.  A gap blocks further commitments within the episode, including a completion report.  The [gap proof](Safety.lean) shows why even a later observation of clearance leaves an earlier outstanding crossing in force.

The two results in host order are the next state and the reply.  The initial state is zero.  Bits 0 through 7 encode approval, passage, readback due, issuance, clearance observed, completion reported, departure reserved, and a gap.  Any higher input bit sets the gap flag.  A returned state belongs to the same airport snapshot, plan, and ordered stream that produced it.

| Code | Reply | Code | Reply |
|---:|---|---:|---|
| 0 | Observation | 8 | Readback due |
| 1 | Accepted and committed | 9 | Already issued |
| 2 | Outside profile | 10 | Departure reserved |
| 3 | Evidence gap | 11 | No crossing |
| 4 | Wrong movement | 12 | Completion unconfirmed |
| 5 | Conditional instruction | 13 | Already reported |
| 6 | Approval missing | 14 | Crossing outstanding |
| 7 | Passage missing | | |

The [stream theorem](Stream.lean) relates every reply and the final state to the [typed checker](Program.lean).  The [compiled theorem](StepExport.lean) proves the corresponding sequence of calls in Talos with unit host state and the equivalence between acceptance of the next proposal and the [policy](Spec.lean).  These results assume a trusted host that keeps a single ordered stream, detects loss of coverage, resolves identities, and preserves the returned state.  The transition takes no episode number or sequence number.  Restarting it at zero discards outstanding obligations.

## Shared authority in `atcShared.wasm`

The export `shared` takes the 25 arguments of `transition`, an episode key, and the four owner words in the order shown.  The six results are the next state, the reply, and the four replacement owner words.  The host keeps one state per episode and one owner per physical runway, including both directions.  An empty history starts with zero states and free runways.

| Owner | Tag | Episode | Aircraft | Operation |
|---|---:|---|---|---|
| Free | 0 | 0 | 0 | 0 |
| Crossing | 1 | Issuing episode | 0 | 0 |
| Departure | 2 | Reserving episode | Departing aircraft | Departure operation |

The [host model](SharedHost.lean) selects a runway by airport and physical strip.  For tag 8 with condition 0 or 1, it uses the proposed crossing.  For tags 10 and 11, it uses the departure in the message.  All other inputs use the plan's runway.  Each call reads both records and commits both replacements before another call can read either.

Tag 9 releases the calling episode's crossing upon acceptance of its completion report.  Tag 11 records a trusted departure release and requires a matching owner, episode, aircraft, and operation on the selected runway.  It returns 1 on success and preserves the episode's reservation history.  Reusing the runway for another departure requires a fresh episode.

A state above 255 or a noncanonical owner produces 16 and returns the original records.  The host must resolve the storage error before proceeding.  For valid records, the local checks take precedence over a conflict.  A local refusal retains its code and a conflict returns 15.  Both preserve the original records.

The [sequence proof](SharedExport.lean) relates every reply to the [accepted history](AuthorityProof.lean) and the final tables to the typed execution for any finite sequence of interleaved calls.  The [owner proof](SharedHost.lean) identifies the outstanding grant on each occupied strip and requires its release before another grant, even to the same owner.  Each episode key must identify one immutable plan, with correct airport and assignment data throughout the sequence.  A syntactically valid replacement of a stored record can violate these premises.  The caller remains responsible for sequencing, durable storage, and recovery.
