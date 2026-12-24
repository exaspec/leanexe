# ATC • Coordinated runway crossings

This Lean demonstration asks whether a controller can endorse a crossing behind
a particular departure. A stationary aircraft can already hold authority to enter
a runway. The checker therefore tracks instructions and obligations as well as
passage observations. A second query checks time-based wake intervals.

This is a research simulation. It covers selected clauses of FAA Order JO
7110.65BB Change 3 under the [operating contract](requirements.md). It does
not issue operational clearances, establish overall FAA compliance, or prove
collision freedom.

For the checked revision, build troubleshooting and the next WebAssembly milestone,
see the [development handoff](ATC-HANDOFF.md).

## Compiled programs

The [ground operations programs](Ground.md) cover control transfers and readbacks, taxi routes, departures, arrivals, and runway use by vehicles.  The [shared ledger](Ground.md#shared-runway-ledger) records grants and releases across movements.  The [native comparison](Ground.md#native-comparison) checks the result words of a recorded call against Lean.

[WebAssembly calls for runway crossings and departures](Interface.md) gives the arguments, results, and build commands.  The export `transition` checks one message and returns the new state and the detailed reply.  The export `shared` checks the local decision and the runway owner in one call.  The exports `crossing` and `wake` answer individual queries from supplied evidence.

## Run the example

From the repository root with the pinned toolchain and Lake dependencies installed, run

```sh
lake -R build Demos.ATC.Axioms Demos.ATC.Replay
lake env lean --run Demos/ATC/Replay.lean
```

The build checks the general theorems, the expected sequence of replies with
`decide +kernel`, and regression cases with `#guard`. The replay uses the Lean
program. The verification boundary here is Lean source.

## Why departure identity matters

In the NTSB's [JFK report DCA24FA164](https://data.ntsb.gov/carol-repgen/api/Aviation/ReportMain/GenerateNewestReport/194114/pdf)
(pp. 1–2 and 5–6), two controllers had different understandings of which
departure should precede the crossings. The example isolates DAL29 crossing
runway 4L at taxiway H, the earlier DAL550 and the intended SWR17K. It models
a single, explicit coordination binding. It is neither a reconstruction of all
traffic nor an assessment of the procedures in effect in April 2024.

| Input | Reply | Reason |
|---|---|---|
| Propose crossing after DAL550 passes | Undetermined | SWR17K passage at H remains unconfirmed. |
| Suppose SWR17K then passes H and propose crossing again | Accept | The bound operation and point now match. |
| Reserve the next departure | Reject | The crossing is outstanding even if the pavement is empty. |
| Observe DAL29 clear and request the slot again | Reject | The completion report is still due. |
| Commit the completion report | Accept | A matching clear observation followed issuance. |
| Reserve the next departure | Accept | The crossing no longer holds the resource. |

The events beginning with SWR17K passing H are hypothetical. The wake example
uses synthetic classes and times. If roll started in [99, 101] seconds and
the applicable interval is 180 seconds, a current time of [280, 282] is
inconclusive for release. The conservative deadline is 281 seconds.

## Proof map

| Module | What to inspect |
|---|---|
| [Model](Model.lean) | Airport and physical runway identities, position assignments, operation keys, facts and actions. |
| [Spec](Spec.lean) | FAA predicates and the stronger demo policy over histories, independent of the checker. |
| [Program](Program.lean) | `step` processes one input under a fixed plan. Use `initial` once per reconciled episode. |
| [Refinement](Refinement.lean) | `update_represents` gives each of eight flags its history meaning. `authorize_iff` proves both directions of acceptance. |
| [Safety](Safety.lean) | `run_sound`, `crossing_authorized`, `no_conflicting_authorizations`, `departure_identity`, `completion_order`, `readback_obligations` and `crossing_possible`. |
| [Shared runway](Authority.lean) and [history proof](AuthorityProof.lean) | `next_iff` checks a proposal against the local and shared histories.  `intervening_release` requires release of the first owner between two grants on one strip. |
| [Route validator](Routing.lean) and [examples](RoutingCases.lean) | `validate_iff` relates the returned requirements to a path in a labelled graph.  `route_append_iff` preserves order and repeated visits. |
| [Crossing sequence](Itinerary.lean) | `mayCross_iff` checks the next visit against the shared history.  `eligible_step` locates the step and the reports for earlier visits. |
| [Episode and runway tables](SharedHost.lean) and [shared calls](SharedExport.lean) | `series` proves that interleaved WebAssembly calls from empty tables agree with the shared history at each step. |
| [Passage](Passage.lean) and [Evidence](Evidence.lean) | `passage_iff` characterizes robust passage. `crossing_evidence` traces a positive decision in the optional simulation adapter to a matching sample. |
| [Wake](Wake.lean) | `interval_iff`, `assess_iff` and `hold_exact` relate the table and timing checks to the four modeled clauses. |
| [Words](Words.lean) | `crossingMet_iff` and `wakeMet_iff` relate the fixed-size checks to the policy and the exact clock model. |
| [Cases](Cases.lean) and [Replay](Replay.lean) | Concrete fixtures and the runnable demonstration. |

Keep the airport and plan fixed for a stream. `run` consumes oldest-first inputs.
The independent `journal` stores the newest event first. A pending readback
appears in `State.readbackDue`. `Decision.verdict` groups detailed reasons into
accept, reject and undetermined. Missing evidence can never authorize an action.

## Independent episodes

Airport geometry and authoritative assignment data are external. There is no
network-wide scheduler yet. Multiple simultaneous episodes on the same runway
would require a shared authority model before their guarantees could compose.
See [proof notes](review.md) for the choices behind the statements.

## Shared authority

`Authority.execute` processes serialized requests for a fixed airport and one immutable plan per episode key.  Every position and both runway directions refer to the same physical strip.  A grant requires a free strip and permission under the episode's policy.  A conflict leaves the local state and all owners unchanged.  The host must supply fresh episode keys and resolve physical runway identities.

An accepted completion report releases the crossing.  An observation that the aircraft is clear leaves the report outstanding.  A trusted departure release names the episode, aircraft, operation, and runway.  The ending of the reservation is an input fact.  The checker retains the local reservation history so a later operation needs a fresh episode.

`Authority.ledger` retains accepted requests in reverse order.  Its definition tests the local history and looks for an earlier grant with no matching release.  A later grant cannot erase the witness.  `Authority.execute_sound` proves agreement with the ledger over every finite input list, and `Authority.local_safe` projects the result to one episode.

## Routes and crossing order

`Routing.validate` checks a proposed path in a directed graph supplied by the caller.  Vertices are the endpoints of its segments.  A path with no steps can start and end at a sink, but both endpoints must name the same known vertex.  Each crossing segment must start at a marked hold for its physical strip, and its assignment must be active at the crossing point.  A plain segment and a crossing segment can have the same endpoints.  The caller must identify which segment the aircraft will follow.

`Trip.check` matches the ordered requirements with distinct episodes for one aircraft.  An episode fixes the point, controller assignment, and preceding departure.  Opposite designators refer to the same physical runway.  A repeat visit to the same point needs its own episode.

`Routing.mayCross` tests the unconditional proposal for the first visit without an accepted completion report.  It requires the shared authority to allow the proposal.  The host must identify the current hold, use fresh keys across trips, and check each proposal against the current tables.  The query describes the next decision at the supplied history.  Neither route validation nor this query changes the tables.  The graph and trip checks run in Lean, outside the WebAssembly modules.

## Recovery from a trusted journal

[Delivery and replay](Recovery.lean) binds a cursor to an airport configuration and generation.  The host supplies the intended episode independently of the request, records each processed request including refusals, and preserves an independent count of those records.  The model assumes the host authenticates the records and updates the log and count together.  It uses unbounded sequence numbers beginning at one.

`Recovery.restore_iff` characterizes the journals accepted for restart.  A journal must match the trusted count and generation and name the intended episode on every record, with no skipped, repeated, or reordered number.  The `restart` theorem identifies the result of every subsequent ordered stream with continuous execution.  Replacing a record with different contents under the same identity and number is outside this check.

The live model has two explicit retry rules.  `stop` blocks the stream on a repeated packet.  `acknowledgeLast` accepts an exact repeat of the last typed packet as a duplicate without repeating its action.  Neither rule processes another packet after a sequence gap, an older packet, a change of generation, or an episode mismatch.  `Recovery.stream_sound` relates each processed request to the shared authority ledger for any input sequence.

## Recheck the proofs

The [proof driver](../../tests/atc/proofs.sh) exports the principal results in [the axiom audit](Axioms.lean) and their transitive dependencies.  It writes the list of requested theorems and the proof export to a fresh directory under `build/atc/`.  The commands run from the repository root after the checked build.

```sh
tests/atc/proofs.sh
```

A program name from the [file registry](../../tests/verified/numerics.txt) selects its file proof.  For example, the [runway ledger theorem](LedgerFile.lean) relates the bytes of `atcLedger.wasm` to the interface, the behavior of each call, and sequences of calls over a complete enumeration of visits.  The [outage proof](OutageFile.lean) also relates service changes to the rescue program.  After Lake builds the imports, Make emits and checks the files.  The final command exports the named theorems for both files together.

```sh
lake -R -K leanThreads=1 build Demos.ATC.LedgerExport Demos.ATC.OutageExport \
  LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcLedger file-atcOutage
tests/atc/proofs.sh atcLedger atcOutage
```

The `--all-files` option selects each ATC program in the [module registry](../../tests/verified/modules.txt).  It requires the emitted files from `make check`.  For AArch64 Linux, the [compiler comparison](review.md#aarch64-stack-alignment) gives the CompCert revision and settings that passed the full check.  Both kernels check all the selected statements and their dependencies in one export.

```sh
tests/atc/proofs.sh --all-files
```

For each selected source file, the driver checks the axiom reports and takes the names from its explicit `#print axioms` lines.  The [statement check](../../tests/atc/Export.lean) requires an exported theorem with the same universe parameters and a definitionally equal type for each name.  It assumes the definitions in the export came from that build.  The driver runs `leanchecker` and `lean4lean` on the same export.  The second checker reads the export without decoding Lean’s module files.

Both checkers verify mathematical derivations.  Human review addresses the interpretation of the source rules and the assumptions about observations and control.  The caller supplies the evidence identified in the [ground operations models](Ground.md).
