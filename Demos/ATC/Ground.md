# Ground operations programs

The caller supplies reviewed events in causal order and saves the results between calls.  Each argument and result occupies one unsigned 64-bit word.  The programs preserve the WebAssembly store.  The [runway programs](Interface.md) describe the existing crossing and departure decisions.

## Control and readbacks

The [transfer model](Transfer.lean) separates control from the position with which an aircraft has completed radio contact.  The [hold model](Readback.lean) keeps a record per instruction across changes of controller.  The [call proofs](ControlExport.lean) give the result on every word tuple and the relationship to the two histories.  The [file proof](ControlFile.lean) covers `atcControl.wasm`.

```sh
lake -R -K leanThreads=1 build Demos.ATC.ControlExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcControl
```

After `make build`, `make cases-atcControl` runs the [transfer and readback tests](../../tests/TestSupport/ATC/Control.lean) in Wasmtime.  The tests include a frequency change before control passes, a transfer before entry, a missing position report, and a readback for an earlier hold.  An aircraft with the same controller for several functions uses the same position key for those functions.

### Control calls

`handoff(owner, radio, action, source, target, facts)` returns the next owner, next radio contact, and a code.  The caller keeps one pair of position keys per aircraft.  Code 1 records a contact or a successful check.  Code 0 rejects the proposal.  Code 2 identifies an unknown action or a fact word above 16383.  Both 0 and 2 preserve the two positions.

| Action | Test and effect |
|---|---|
| 0 | Record completed radio contact with the target.  Control stays with the owner. |
| 1 | The source holds control.  Both positions satisfy the transfer tests below.  Control passes to the target. |
| 2 | At entry into the target’s area, prior radio contact with the target or the applicable exception is on record. |
| 3 | The source holds control.  Other conditions for a particular instruction require separate checks. |

The transfer profile uses [JO 7110.65BB, 2-1-15 and 2-1-17(a)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap2_section_1.html) and [3-1-4](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_1.html).  The caller sums the masks for established facts that apply to this aircraft and pair of positions.  A clear bit means the fact is false in that interpretation.  Where the record permits several interpretations, each needs a separate evaluation.

| Masks | Evidence and test |
|---|---|
| 1, 2, 4 | The prescribed or coordinated transfer condition holds (1), or the radar handoff (2) and frequency change to the target are complete and a directive or agreement defines and authorizes that transfer (4). |
| 8 | The transferring controller eliminated potential conflicts with aircraft for which that controller has separation responsibility. |
| 16, 32 | The aircraft is in the receiving area (16), or specific coordination, an agreement, or a directive allows early assumption of control (32). |
| 64, 128 | Taxi for departure to a runway other than the designated active runway (64) requires notification of Local (128). |
| 256, 512 | Taxi for an intersection departure (256) requires notification of Local by voice or strip (512). |
| 1024, 2048, 4096 | Visibility of the runway from the tower (1024) and of the aircraft on the airport surface detection display (2048) suffice.  Otherwise the releasing controller must advise the receiving controller of the location before release (4096). |
| 8192 | Coordination, an agreement, or a directive permits an exception to prior transfer of communications.  This affects action 2. |

`criteria(radio, target, facts)` returns six independent findings for the first six rows of the table, in order.  A value of 1 means met and 2 means failed.  An invalid fact word returns six zeros.  The transfer decision also checks the source against the owner.

The caller establishes the time, actor, addressee, and content of each notice.  The position keys refer to responsible controllers under the supplied assignments.  The scope excludes frequency selection, the text of instructions, the suitability of a local directive, and separation calculations.

### Hold calls

`readback(key, state, visit, op, bits)` returns the next state and code 1 for a well-formed event.  A fresh key binds each hold instruction to its subject, visit, and limit.  The caller sets `visit` to the addressed instruction key.  An event addressed elsewhere leaves the state unchanged.  A malformed state, operation, or bit word preserves the state and returns code 2.

| Operation | Evidence |
|---|---|
| 0 | Issuance of the hold |
| 1 | Response.  Bit 0 records a correct repetition of the hold including its limit, and bit 1 a matching call sign or registration. |
| 2 | The opportunity for a response passed without a readback. |
| 3 | The controller requested a readback. |
| 4 | Other event, including withdrawal of coordination |

The bit word is zero except for a response, where it lies between 0 and 3.  State 0 means the hold has yet to issue.  States 1 and 2 require a readback.  In state 2 the controller owes a request or correction.  State 3 records a correct identified reply after issuance.  A request alone leaves the crew’s response due.  A controller who issues a new hold uses a fresh key.

The tests concern [2-4-3](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap2_section_4.html) and the runway readback request in [3-7-2(h)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_7.html).  The evidence provider determines when an opportunity to respond has passed and checks the accuracy of the words and identity.  These calls supply no authority to enter a runway.

## Evidence and deadlines

The [evidence proof](Findings.lean) uses a finite collection of possible histories common to all applicable rules.  The caller supplies a complete outcome for each rule in each history.  Endorsement requires a nonempty collection and satisfaction of every required rule in every history.  The [call proofs](FindingsExport.lean) describe the full sequences of calls and the [file proof](FindingsFile.lean) identifies the bytes of `atcFindings.wasm`.  The caller establishes which histories fit the evidence and which rules apply.

```sh
lake -R -K leanThreads=1 build Demos.ATC.FindingsExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcFindings
```

The [tests](../../tests/TestSupport/ATC/Findings.lean) exercise the status tables, malformed arguments, and the inclusive deadline.  After `make build`, `make cases-atcFindings` compares native Lean with Wasmtime.  Code 0 signals malformed input in all three functions.

| Call | Result |
|---|---|
| `combine(prior, observation)` | For one rule, start with 5 and pass one outcome per history.  Codes 1, 2, and 3 mean met, failed, and pending.  Agreement preserves the common outcome.  Disagreement gives 4 (unknown).  An empty collection leaves 5 (inconsistent). |
| `requireRow(prior, required, finding)` | For one proposal, start with 1 for a nonempty collection of histories and 2 for an empty one.  Pass the findings from last row to first.  A required row (1) with any finding except 1 changes the result to 2, withheld.  An optional row (0) preserves the result. |
| `deadline(now, due, present, reported)` | A report (1) by the inclusive deadline and available by the query time gives 1.  An outstanding duty gives 3 through the deadline and 2 after it.  A late report preserves the failure.  For an absent report both final arguments are zero. |

The deadline test assumes a complete record for the history under consideration.  The caller supplies times on a common clock and in the same units.  A truncated record can require several possible histories, including one in which a report occurred.

## Timed positions

The [position test](Footprint.lean) projects an aircraft or vehicle onto an axis that increases toward the desired side of a boundary.  A departure passing a crossing point uses the direction of travel.  A test for holding short uses the opposite direction, so the part nearest the runway has the smallest projected coordinate.

| Call | Result |
|---|---|
| `sampleAge(mLo, mHi, rLo, rHi, now, lifetime)` | The measurement and receipt windows share a clock.  A measurement precedes or coincides with receipt.  For every feasible pair, receipt by `now` and age at most `lifetime` gives 1 and the greatest age.  The other codes are 2 for all received and stale, 3 for all future receipts, 4 for uncertainty, and 5 for incompatible windows.  Only code 1 supplies an age. |
| `footprint(lo, hi, lineLo, lineHi, reachLo, reachHi, age, speed)` | The three closed intervals bound the measured station, the boundary, and the distance from the station to the trailing extremity.  Displacement in either direction is at most elapsed time times speed.  Each input must fit in 32 unsigned bits.  Codes are 0 for excessive input, 5 for an empty interval, 1 for every possible position strictly beyond the line, 2 for none, and 4 for both possibilities. |

The [clock proof](SampleAge.lean) uses integer ticks and includes equality at the lifetime limit.  The [combined proof](TimedFootprint.lean) uses rational positions and the exact ages of feasible measurements.  When the first call returns 1, the greatest age occurs at a feasible measurement and receipt pair.  Both extreme displacements can occur at that age, so the second call gives an exact answer under the independent bounds.  The [export proof](FootprintExport.lean) follows both calls, including the age passed between them.

The host supplies a common time origin, consistent units, outward rounding, identification, and bounds that cover the movement.  The host also checks restrictions on further movement beyond the applicable holding position.  A point track by itself establishes none of those facts.

```sh
lake -R -K leanThreads=1 build Demos.ATC.FootprintExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcFootprint
make cases-atcFootprint
```

## Taxi routes and revisions

The [route monitor](TaxiCheck.lean) compares reviewed movements with an authorized, validated route from the current vertex.  A crossing visit has an aircraft, revision number, and ordinal within that revision.  A new route preserves an outstanding report, and only a report with the matching key discharges it.  Reaching the last vertex can leave the last report due.

The [history proof](TaxiProof.lean) identifies the first deviation or break in coverage at every prefix using the [independent specification](Taxi.lean).  An observed move to the wrong vertex differs from a record that starts at an unexpected vertex.  The former establishes a deviation and the latter indicates missing movement.  Either result persists for the rest of the stream.

The caller identifies the aircraft, binds each revision number to one route, and supplies complete sightings between explicit gap records.  Missing a loop back to the same vertex can defeat a contiguity check.  The [cases](TaxiCases.lean) exercise that limit, closed segments, repeated visits, changes of route, and the [separate rule for issuing crossing clearances](TaxiRule.lean).  Eligibility to include several crossings in one clearance supplies no evidence of a runway grant on entry.

The [call proofs](TaxiExport.lean) cover both exports of [the file](TaxiFile.lean).  The [reference host](TaxiHost.lean) binds revision numbers to routes, runs the directed route validator, and looks up the next step before each record.  The host must supply the same information to the [word interface](TaxiWords.lean), including the identity of the grant in effect at the observation.  A crossing record represents a completed traversal.

```sh
lake -R -K leanThreads=1 build Demos.ATC.TaxiExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcTaxi
```

| Export | Arguments in field order | Results |
|---|---|---|
| `taxi` | State, lookup, record | Updated state followed by 0 for a valid record, 1 for a malformed record counted as a gap, 2 for invalid storage or lookup, or 3 for an exhausted counter.  Codes 2 and 3 preserve the input state. |
| `issue` | One named crossing with the [clearance, route, and site facts](TaxiIssue.lean) | Zero if the crossing passes the issuance tests.  Codes 1 through 9 identify the first failed test in the order given with `issue`. |

The initial state has the origin in the third word and zeroes elsewhere.  State word ten holds the first deviation (1 through 8) or break in coverage (9 through 13), and word eleven gives its zero-based record index.  While tracking, both words are zero.  The [issuance proof](TaxiIssue.lean) assumes the host checks each listed crossing, in consecutive order from the first visit.  The theorem `linked` relates successful checks to the grants and completion times on the current leg, including a leg still in progress.  The host must compare the number of named crossings with the fourth state word.  The [coverage proof](TaxiCoverage.lean) shows that these two checks together require an earlier clearance at the correct point for every completed crossing.

## Issued instructions

The [evidence history](IssuedSpec.lean) records a transmitted instruction even when the checker withheld endorsement.  Either issuance or observed entry opens a duty for one visit.  The [monitor](Issued.lean) treats a subsequent issue or entry as a new opening and discards prior release evidence.  The host removes duplicate packets, assigns a distinct key to each visit, and supplies the order of events and the recipients of reports.

The [proof of agreement](IssuedProof.lean) covers both release sequences.  An observation that the aircraft is clear of the runway followed by the matching completion report resolves the duty.  If nobody observed entry, the alternative requires four events in order.  The controller cancels the instruction, the crew acknowledges cancellation, an observer verifies a stop short, and the controller reports that stop to the other controller.

The [joint decision](IssuedAuthority.lean) checks the existing grant book and every unresolved visit on the requested physical runway.  An entry in the evidence history neither grants nor releases an owner in that book.  The [uncertainty proof](IssuedUncertain.lean) requires a nonempty list of possible histories and agreement on permission across all of them.  The [cases](IssuedCases.lean) include a gap at issuance, a cancellation interrupted by entry, and overlapping instructions.

The [stop report operation](StopRelease.lean) applies to an endorsed crossing.  The host supplies the open status immediately before and after the stop report, the episode key, and the owner of the physical strip.  `retire_iff` proves that the operation releases the slot exactly when the key owns it, the visit has an open duty, nobody observed entry, and the cancellation, acknowledgment, and verified stop occurred in order after the latest opening.  The episode retains the issuance record.  A new attempt needs a fresh key.

`next_grant` characterizes the authority's answer after the operation.  The local check must pass, and the slot must have been free or released by the report.  The check for other unresolved movements on the strip still applies.

### Issued movement calls

The [word encoding](IssuedWords.lean) uses an unsigned 64-bit word per visit, initially zero.  Bits 0 through 7 record opening, entry, clearance of the runway, completion report, cancellation, acknowledgment, verified stop, and stop report.  The validity test rejects a word outside the byte or a combination of flags that no history can produce.

| Export | Inputs in order | Result |
|---|---|---|
| `observe` | State, fact | New state and status.  Status 0 means applied, 1 means invalid fact, and 2 means invalid state.  An error preserves the input state. |
| `unresolved` | State | 1 for an open visit, 0 otherwise, or 2 for an invalid state. |
| `strip` | Accumulator, requested airport and strip, visit airport and strip, state | Start at 0.  After all visits, 2 identifies invalid storage, 1 an open visit on the requested strip, and 0 a free strip. |
| `closeStop` | Episode, open indicators before and after a stop report, four shared slot words | 1 releases the matching grant.  Any other result preserves the slot. |

Fact numbers 0 through 10 follow the order in [the event type](IssuedSpec.lean).  The host calls `observe` for every observation, including an entry with no recorded issuance.  For a grant it folds `strip` over every visit in each possible history and requires the authority's approval and a zero result in every history.  The [host proof](IssuedHost.lean) relates the fold to the history, including the case of several possible histories.

The host saves a grant only if both checks pass.  `guarded_grant` preserves the authority's specific refusal when both checks fail.  `shared_book` relates the stored words to the saved requests.  `fold_perm` permits iteration in storage order.  A malformed word anywhere in a table invalidates the strip test, including a word for another airport.

The [stop decision](IssuedStop.lean) uses the outputs of `unresolved` on both sides of the same stop report.  The [export proofs](IssuedExport.lean) cover all four calls, their signatures, and the issued-movement series of observations, queries, and grant checks.  The [file proof](IssuedFile.lean) connects the module to `atcIssued.wasm`.  The caller applies the authority's slot update and the stop decision to the right strip.  The series proof uses the original book operations.  `onStop` and `next_grant` cover the separate stop update and its effect on the next request.

## Departure roll spacing

The [spacing predicates](SpacingSpec.lean) describe the instant a following aircraft begins its takeoff roll.  The [decision proofs](SpacingProof.lean) cover each alternative in the selected predicates.  The [call proofs](SpacingExport.lean) and [file proof](SpacingFile.lean) give the results for all input words.  The caller checks applicable conditions such as traffic information and wake turbulence separately.

```sh
lake -R -K leanThreads=1 build Demos.ATC.SpacingExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcSpacing
```

| Export | Arguments, in order | Result |
|---|---|---|
| `srs` | Leading and following same-runway categories I, II, or III as 1, 2, or 3 | Minimum distance in feet under §3-9-6(a)(1–4) |
| `same` | Categories (leading 0 for an arrival), lower distance bound in feet, airborne, beyond runway end, turned to avert conflict, landmarks available, following helicopter or powered-lift, authorized visual separation in effect, arrival clear | 1 met, 2 failed |
| `converge` | Distance from each departure end in thousandths of a nautical mile, use of aids in a facility directive | 1 apply §3-9-8, 2 apply §3-9-9(a) |
| `paths` | Method (1 for intersecting, or the result of `converge`), prior arrival, departed, past intersection, turning to avert conflict, clear, roll complete, hold acknowledgment, exit acknowledgment, turning off before intersection, applicable LAHSO acknowledgment, will hold short, crossed departure runway | 1 met, 2 failed |

A zero result means malformed input.  Each flag is 0 or 1.  The host establishes identities, category assignments, applicability, observation time, and the qualifications of each alternative.  On a converging pair the host supplies the applicable intersection and the aircraft's relationship to it under the selected method.  For uncertain evidence it evaluates the calls for each possible set of facts before combining the findings.

## Runway conflict

The [conflict rules](ConflictSpec.lean) decide whether two movements on one runway, or on two runways whose centerlines cross, stay apart under bounds the host supplies, and combine the findings for a roster.  The [proofs](ConflictProof.lean) show that the verdict is quiet exactly when the roster is complete and every reading of every pair keeps the movements apart, and that it is an alert exactly when some pair conflicts under every reading, and then names that pair.  The [call proofs](ConflictExport.lean) and [file proof](ConflictFile.lean) cover all argument words.

```sh
lake -R -K leanThreads=1 build Demos.ATC.ConflictExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcConflict
```

Distances are in thousandths of a foot, speeds in feet per second, and times in thousandths of a second.  The host supplies every bound and establishes that it holds for the actual movements.

| Call | Inputs in order | Result |
|---|---|---|
| `approach` | Least and greatest distance to the line, least and greatest speed, least and greatest time at which the other mover is clear | 1 separated, 2 conflict, 4 undecided, 5 empty bounds, 0 out of range |
| `elapsed` | As in the wake rules, with an interval of 0: the window in which the other mover is clear, then the window of the event that must not precede it | 1 separated, 2 conflict, 4 undecided, 5 empty window |
| `either` | Finish window of the first movement, start window of the second, finish window of the second, start window of the first | 1 one order holds in every timing, 2 both orders fail in every timing, 4 undecided, 5 empty window |
| `reading` | Finding so far (0 for none), finding of another reading | 3 if either is unknown, 4 if they differ, otherwise the shared finding |
| `start` | 1 if the roster is complete | Starting verdict and pair |
| `gather` | Verdict and pair so far, finding and identifier of one more pair | The more urgent of the two, with its pair |

## Wake separation

The [wake rules](VortexSpec.lean) use [departure procedures](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_9.html) and [arrival procedures](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_10.html) from JO 7110.65BB Change 3.  The [proofs](VortexProof.lean) reuse the category relation in [Wake](Wake.lean).  The [call proofs](VortexExport.lean) and [file proof](VortexFile.lean) cover all argument words.

```sh
lake -R -K leanThreads=1 build Demos.ATC.VortexExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcVortex
```

The caller selects every candidate clause for the operations, directions, and runway configuration.  Clause numbers 1 through 7 denote §3-9-6(f, g, h, i, j, k, m) in order.  Numbers 8 through 10 denote §3-9-7(a)(1–3).  Numbers 11, 12, and 13 denote §§3-9-8(b)(4), 3-9-9(c), and 3-10-4(c).  Categories A through I use words 0 through 8.  Each flag is 0 or 1.

| Call | Inputs in order | Result |
|---|---|---|
| `geometry` | Clause, runway gap in feet (0 for the same runway), absolute parallel threshold offset in feet, paths cross as specified by the clause | 1 applies, 2 outside geometry |
| `seconds` | Clause, leading category, following category | 1 for no interval for this pair, otherwise seconds before any exception |
| `elapsed` | Earliest and latest reference time, earliest and latest following time, required duration in the same units | 1 met for all possible rational times, 2 failed for all, 4 both outcomes possible, 5 empty time range |
| `exception` | Clause, exception number, leading category, following category, distance between departure points in feet, pilot requested deviation, controller suggested deviation, U.S. Army restriction, same direction, qualifying successive operation, pilot maintains visual spacing, action to reduce separation | 1 eligible, 2 ineligible |

Zero denotes a malformed clause, category, exception number, or flag.  Exception 1 denotes pilot initiation under §3-9-6(m) or §3-9-7(b)(1).  Numbers 2 and 3 denote §3-9-7(b)(2) and (3).  The caller checks the advisory, immediate-takeoff restriction, course authorization, and any residual §3-9-6 requirements separately.  A request for takeoff alone supplies no request to deviate.

The host supplies the appropriate clock observations for each clause.  In particular, §3-9-7 measures from takeoff of the preceding aircraft to the start of the following roll.  A determination about radar separation, the aircraft's path, or a pilot's intent requires other evidence.

## Line up and wait

The [departure](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_9.html) and [arrival](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_10.html) checks share the full core alert test.  The original `Lineup.coexist` covers the normal and rain weather thresholds in the December 21 baseline.  [Surveillance modes](#surveillance-modes-and-alerts) distinguishes cooperative-only operation in either order of issuance.  The caller identifies the applicable instructions, the nearest requesting arrival, the effective runway configuration, and the time of each observation.  The weather test takes ceiling in feet and visibility in thousandths of a mile.  The closest-traffic test uses thousandths of a flying mile.  The 90-second test supplies guidance.

The [assessment theorem](Assessment.lean) relates a list of total yes-or-no checks to the decision over a common set of possible inputs.  The set must be nonempty, and every required check must succeed on every input.  The caller still has to supply all applicable rules and a faithful representation of the evidence.

The [predicates](LineupSpec.lean) and [word proofs](LineupProof.lean) use the argument order in the [call proofs](LineupExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](LineupFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.LineupExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcLineup
```

## Landing clearance and threshold

The [arrival procedures](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_10.html) distinguish a decision about issuing a landing clearance from the requirement at the threshold or another aircraft's flight path.  The caller supplies the traffic identities, phase, expected separation, and observed separation.  An expectation applies only in the clearance test.  For a preceding arrival, the distance alternative under §3-10-3(a)(1) requires daylight and excludes a Category III aircraft in either position.

The same-runway test reuses the [minimum distance proof](Spacing.lean).  The distance in feet is a lower bound from the landing threshold.  The visual alternative assumes an authorized visual separation procedure in effect for the succeeding helicopter or powered-lift aircraft.  The caller establishes the conditions for an altitude-restricted low approach, a land-and-hold-short procedure, wake separation, traffic notices, and runway availability separately.

The [predicates](LandingSpec.lean) and [word proofs](LandingProof.lean) use the argument order in the [call proofs](LandingExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](LandingFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.LandingExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcLanding
```

## Arrival crossings

The [history specification](Arrival.lean) gives four alternatives under [§3-7-2(g)(2) and (3)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_7.html).  The host assigns one key to a crossing participant, visit, crossing point, runway, and arrival.  It supplies complete chronological observations, repeats arrival observations for each applicable key, and checks authority for any land-and-hold-short procedure.  It presents unresolved orders as separate histories.  For an exact tie the deadline goes first.  Neither a stop transmission nor touchdown proves the crossing complete.

The [word checker](ArrivalCheck.lean) starts each key at state 0.  `observe(key, state, subject, tag)` returns the next state and a reply.  Reply 1 records the event, 2 ignores another key, 3 marks a malformed history, and 4 identifies a late antecedent.  Reply 0 rejects a bad state or tag.  Tags 1 through 3 denote marking entry, crossing completion, and threshold passage.  Tags 4 through 8 denote passage of the point, completed landing roll, exit acknowledgment, hold acknowledgment, and observed exit.  Tags 9 through 11 denote land-and-hold-short acknowledgment, a crossing beyond that point, and notice to the participant.  Tags 12 through 17 denote a clearance, readback, motion, touchdown, stop transmission, and instruction.

`assess(state)` returns the stage, the four findings in paragraph order, and their disjunction.  Stage 1 precedes entry, 2 follows entry, and 3 follows completion.  A finding of 1 means met, 2 failed, and 3 pending.  Stage 4 marks a malformed history and returns zero for every finding.  An invalid state gives six zeros.

The [call proofs](ArrivalExport.lean) cover raw words and sequences of calls from the initial state.  `Series` relates the reply and findings at each prefix to the observations.  `Endings` relates the result after the last call to the independent history calculation.  The [file proof](ArrivalFile.lean) ties both statements to the exported bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.ArrivalExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcArrival
```

## Land and hold short operations

[JO 7110.118C](https://www.faa.gov/documentLibrary/media/Order/Order_JO_7110.118C_Land_and_Hold_Short_Operations_LAHSO_FINAL.pdf) supplies the configuration, aircraft, lighting, and operating requirements.  [JO 7110.65BB §§3-10-4(b) and 3-10-5(b)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_10.html) supply duties at clearance.  Calls test individual criteria for a civil operation.  The caller identifies every applicable criterion, the authorized configuration, agreements, aircraft group, weather reports, and source of each acknowledgment.

The [length calculation](Lahso.lean) limits the measured distance by any published landing distance available.  Elevations start at sea level.  The proof checks the closed calculation against every group and elevation column in [Table 1](https://www.faa.gov/documentLibrary/media/Order/Order_JO_7110.118C_Land_and_Hold_Short_Operations_LAHSO_FINAL.pdf#page=8) for groups 1 through 9.  Group 2 requires 3,500 feet from 7,000 feet up.  Group 0 indicates an aircraft without a group.  For Group 10 the caller supplies a specific requirement above 8,000 feet.  A separate call checks the letter of authorization for requirements above 8,000 feet.

The weather call takes a reported ceiling in feet above ground and visibility in thousandths of a mile.  The caller supplies alternate minima only for an approved rejected landing procedure.  A positive glidepath finding assumes an operating system of the required type.  The lighting call for an announcement uses 0 for no announcement, 1 for a generic one, and 2 for specified points.  The caller tests each point and establishes whether a failed sign qualifies for continued operation pending repair.  The crossing test concerns the participant beyond the hold point.  It supplements the [arrival timing test](#arrival-crossings).

The [predicates](LahsoSpec.lean) and [word proofs](LahsoProof.lean) use the argument order in the [call proofs](LahsoExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](LahsoFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.LahsoExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcLahso
```

## Pads and sea lanes

[Helicopter and powered-lift operations](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_11.html) distinguish surface taxi, hover taxi, and air taxi.  The caller identifies the requested or necessary operation, confirms any supplementary instructions, and supplies the applicable cautions.  The word test for clearance covers a movement area away from the active runway or a diverse direction on that runway.  The request for a specific point and direction concerns pilot agreement to a downwind operation.  The host applies ordinary runway rules to a runway-aligned operation.  It supplies positive evidence of the distance for simultaneous operations in addition to checking markings or the instruction to maintain distance.

For an [established, controlled sea lane](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_12.html), the preceding aircraft determines which test to call.  When the preceding aircraft departs, the minimum with one Category II and one Category III aircraft is 6,000 feet under the Category III provision.  Before a following departure the distance is between aircraft.  For a following arrival the distance is from the landing threshold.  The caller supplies day or night, landmark availability, direction of an avoiding turn, and reliable bounds in feet.  Traffic using another lane needs a separate assessment.

The [predicates](SpecialSpec.lean) and [word proofs](SpecialProof.lean) use the argument order in the [call proofs](SpecialExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](SpecialFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.SpecialExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcSpecial
```

## Departure history

The [history predicates](DepartSpec.lean) distinguish transmission, authority, motion, and occupancy for one departure attempt.  The caller binds the operation identifier once to the airport, physical runway, and aircraft.  A rejected takeoff ends the attempt and leaves the runway occupied until exit.  Under the project rule, an observed line-up instruction after takeoff clearance creates a conflict that blocks a roll even if the controller repeats the clearance.  A cancellation withdraws that clearance.  A fresh clearance requires its own assessment.

The caller supplies separation at the instant of a roll and may supply assurance of separation for issuance under [FAA departure procedures](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_9.html).  Cancellation requires an outstanding clearance, a reason communicated to the pilot, and independent evidence that the controller judged cancellation necessary.  A conflicting instruction supplies no such judgment.  After the roll starts, the caller must also establish a safety purpose.  The caller checks line-up eligibility, shared runway access, and separation measurements separately.

The [word interface](DepartWords.lean) takes the four visit identifiers, the previous state (initially zero), the four record identifiers, mode, act, and judgment mask.  It returns the next state, a code, and grades for freshness, separation, outstanding clearance, reason, necessity, safety, entry authority, roll authority, and absence of conflict.  Grade 0 excludes a test, 1 records success, and 2 records failure.  Codes 1 and 2 assess a proposal without changing state.  Codes 3 and 4 record an observation even when a test fails.  Codes 0, 5, and 6 preserve state for malformed inputs, another visit, and inconsistent identifiers.  The [call proofs](DepartExport.lean) relate successive calls to the history at each step.  The [file proof](DepartFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.DepartExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcDepart
```

## Light signals and runway selection

The caller supplies the intended meaning, audience, and signal from [Table 3-2-1](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_2.html).  The table enumerates steady green, flashing green, steady red, flashing red, flashing white, and alternating red and green in that order.  The warning test checks a separate duty.  The gesture test checks the request for a receiver-only aircraft.  Evidence of the response, any later signal, and authorization for the movement require separate records.

Under [§3-1](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_1.html) the caller identifies the source that established position before issuing instructions and qualifies any surveillance evidence.  A position test does not establish that either controller performed the required scan.  The two scan calls use the local and ground roles respectively.

The [runway tests](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_5.html) use tenths of a knot and supplied judgments about alignment, operational advantage, competing priorities, and any applicable agreement.  The wind speed threshold is 50 in these units.  The caller applies the preference, short runway, and tailwind tests when those conditions arise.

The [predicates](SignalsSpec.lean) and [word proofs](SignalsProof.lean) use the argument order in the [call proofs](SignalsExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](SignalsFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.SignalsExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcSignals
```

## Exclusive taxiway segment

The [segment model](LaneSpec.lean) assumes a complete queue in priority order.  The project assigns the free segment to the first eligible request.  The [word interface](LaneWords.lean) starts closed with state `1 0 0 0` for the closure flag, holder, entry end, and incursion flag.  Each proposal calls `currentBlocker`, then `pickStep` once per request, starting with choice `0 0`.  Each call takes the previous choice.  The caller passes the final choice to `grant`.  Only grant code 0 authorizes entry.

The [call proofs](LaneExport.lean) require the caller to preserve the returned state, supply current facts, identify every movement with a distinct positive word, and report every unauthorized entry.  The caller applies closures, reopenings, verified exits, sightings, and verified clear observations through `event`.  A release requires the holder’s identifier and the far end.  A closure or a clear observation leaves the holder in place.  The [file proof](LaneFile.lean) covers the four exports.

The [progress proof](LaneProgress.lean) assumes the request stays eligible, the segment stays open without incursions, and new requests join behind it.  Served requests leave the queue.  Each holder eventually exits and the caller eventually makes a proposal when the segment is free with an eligible request.  [Examples](LaneCases.lean) include passage, blocked exits, and starvation when a caller keeps placing requests ahead.

```sh
lake -R -K leanThreads=1 build Demos.ATC.LaneExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcLane
```

## Protection of an approach

The [ground movement rules](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_7.html) distinguish access to the localizer and glideslope critical areas.  The caller supplies the official weather, the marker or substitute fix, and the status of the arriving aircraft.  The additional localizer test applies independently of the preceding movement exception.

The [civil localizer proof](ProtectionProof.lean) specializes `generalApplies` and `atLimit` to zero.  [AIM 1-1-9(k)(2)](https://www.faa.gov/air_traffic/publications/atpubs/aim_html/chap1_section_1.html) and the [U.S. AIP, ENR 4.1](https://www.faa.gov/air_traffic/publications/atpubs/aip_html/part2_enr_section_4.1.html) specify a visual range below 2,000 feet for the additional restriction.  Both list preceding landings, departures, and missed approaches as the localizer exceptions at the outer marker.  The controller order gives sight or circling exceptions for the glideslope in 3-7-5(a)(2).  For glideslope access the check follows the disjunction in that paragraph.

Ceilings and runway visual range use feet.  Visibility uses thousandths of a statute mile.  Approach distance uses thousandths of a nautical mile.  The obstacle clearance test takes vehicle height in tenths of a foot.  Each call checks one aircraft or vehicle at the supplied position.  The caller identifies protected areas, the relevant geometry, and any maintenance exemption.  Traffic information about an obstruction leaves the obligation to clear it in effect.

The [predicates](ProtectionSpec.lean) and [word proofs](ProtectionProof.lean) use the argument order in the [call proofs](ProtectionExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](ProtectionFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.ProtectionExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcProtection
```

## Runway conditions and braking action

The [airport condition rules](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_3.html) distinguish the operator’s report from the controller’s broadcast and the pilot’s braking report.  The caller supplies the ordered runway thirds as received, their proposed transmission, the channel, and whether the controller reversed the order.  [AIM §4-3-9](https://www.faa.gov/air_traffic/publications/aim_html/chap4_section_3.html) gives codes 1 through 6.  The test excludes dissemination of three dry codes.  The direction flag records intent even if the outside thirds have equal values.

Braking terms use values 1 through 6 from good through nil.  Zero denotes an uncategorized or absent report as specified for each function.  The advisory test takes an explicit interpretation of the compound terms in §3-3-5(a).  When the interpretation is unresolved, the caller checks both values and withholds an affirmative result on disagreement.  Separate tests cover the report to pilots and notification to the operator.

The [predicates](FieldSpec.lean) and [word proofs](FieldProof.lean) use the argument order in the [call proofs](FieldExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](FieldFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.FieldExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcField
```

## Arresting systems and localizer alarms

The [airport condition rules](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_3.html) distinguish a request to raise an arresting system from permission to leave it up.  The caller confirms who operates the system, the requested end, and any military exception or local procedure.  The alarm test concerns an engagement of a raised system.  The practice exception depends on prior notifications and the absence of an emergency.

For the far field monitor the caller supplies times for the delayed alarm, passage of the middle marker, passage of the inner marker, and any clearance of the alarm.  The substitutions are the half-mile point and the CAT II missed approach point respectively.  Each time uses one ordered clock.  A clearance at middle marker passage fails the requirement for prior clearance.  The caller establishes the timeliness of an advisory and evaluates the test after the relevant facts are available.

The [predicates](EquipmentSpec.lean) and [word proofs](EquipmentProof.lean) use the argument order in the [call proofs](EquipmentExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](EquipmentFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.EquipmentExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcEquipment
```

## Wind shear and microburst alerts

The [wind shear procedures](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_1.html) apply to reports and detections of low level wind shear or microbursts.  For each instant the caller supplies the most recent indication and the query time on one clock in seconds.  The bulletin test covers the half-open interval beginning with the indication and ending 1,200 seconds later.  It checks the ATIS statement or, where ATIS is absent, broadcast to all arrivals and departures.  A separate test checks direct alerting for each aircraft while the alert applies.  The caller identifies current broadcasts, crew reports, applicable systems, and the information displayed and issued.

The escape tests concern the aircraft that reported the maneuver, nearby traffic without its own report, and a claim that responsibility for approved separation has resumed.  The caller identifies a contrary instruction and whether an advisory is appropriate.  The departure and arrival alternatives apply after initiation and require a crew report of completion.  Responsibility and physical separation are distinct findings.

The [predicates](WindSpec.lean) and [word proofs](WindProof.lean) use the argument order in the [call proofs](WindExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](WindFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.WindExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcWind
```

## Surveillance modes and alerts

[FAA Notice JO 7110.807](https://www.faa.gov/documentLibrary/media/Notice/2026-09-17_Notice_JO_7110.807_Airport_Surface_Detection_Equipment_ASDE_System_Operating_Procedures_FINAL_SIGNED_v2.pdf), effective October 18, 2026, amends §§3-1-9, 3-6-1, 3-9-4, 3-10-5, and 5-14-5.  The overlap test uses 0 for unavailable or limited alerting, 1 for full core in normal or rain configuration, and 2 for full core in cooperative-only mode.  Both orders of the instructions use the same test.  The visibility unit is one thousandth of a mile.  The caller supplies the applicable configuration and full core status.  When a configuration is unknown, the caller checks every possible code.  A supporting radar outage or cooperative-only operation requires enabling the ADS-B indicator at the tower positions responsible for approaches.  Fused display mode determines visibility of the indicator.

The [surveillance procedures](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_6.html) distinguish identifying a track, verifying a false target, temporarily dropping it, and making the daily entry.  The caller binds evidence to the same track, runway, position, and time.  The physical situation and the trustworthiness of a source require independent evidence.  For each alert the caller checks the immediate assessment and every applicable response.  A response to a paired alert leaves a separate arrival warning in force.

The [predicates](DisplaySpec.lean) and [word proofs](DisplayProof.lean) use the argument order in the [call proofs](DisplayExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](DisplayFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.DisplayExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcDisplay
```

## Airport lighting duties

Under [FAA §3-4](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_4.html), the caller supplies the lighting system, relevant runway, applicable movement, and all required reports.  The default edge-light interval starts before runway entry for a departure, before final approach for an IFR arrival, or before entry into the applicable surface area for a VFR arrival.  It ends when the departure leaves that area or the arrival taxies off.  A separate closure test checks a proposed switch-on.  A directive, controller judgment, or pilot request cannot by itself establish that a portion of a closed runway is unaffected.

The [unreported aircraft provision](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap10_section_4.html) uses minutes on a common clock whose origin precedes the required start.  Each required terminal system needs its own evidence of continuous operation.  The caller supplies the estimated arrival, estimated fuel exhaustion, and any observation locating the aircraft.  A start later than the estimate or a finish earlier than the reference time cannot pass a thirty-minute comparison by unsigned wraparound.

The [predicates](LightingSpec.lean) and [word proofs](LightingProof.lean) use the argument order in the [call proofs](LightingExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](LightingFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.LightingExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcLighting
```

## Vehicle groups and individual reports

The [visit predicates](Convoy.lean) distinguish a crossing instruction, authorization for runway work, presence in a safety area, an emergency site on the runway, and a report of physical clearance.  The [incremental monitor](ConvoyCheck.lean) keeps a separate state per participant and visit.  The host supplies one fact per addressed visit.  Changing a group does not resolve an omitted visit.

| Call | Inputs and result |
|---|---|
| `observe` | Visit key, airport, physical strip, previous-runway flag, four state words, subject key, fact tag, and two runway words.  The call returns the next four words and a receipt. |
| `findings`, `details` | The four state words.  The [word definitions](ConvoyWords.lean) specify the field order and validity bit. |
| `start` | The completeness flag starts an occupancy, outstanding duty, and uncertainty tally. |
| `tally` | The query airport and strip, preceding tally, member airport and strip, and current state words produce the next tally. |
| `verdict` | The final tally yields separate occupancy and outstanding-duty results.  Both must be 1 before a conflicting movement can pass these tests.  A 2 means an observed obstacle or unresolved duty.  A 3 means unknown. |

The [sequence theorem](ConvoyExport.lean) starts each visit with four zeros and uses every value returned by a call in the next call.  The caller binds each key and supplies the complete, ordered facts.  Receipt 0 refuses the input, 1 records it, 2 identifies another visit, and 3 records a malformed history.  A refused input requires an incomplete roster or withholding the result.  A report of an emergency alone leaves the roster uncertain until evidence establishes who is present.

A stop transmission suspends transit authority.  In the [proved predicates](ConvoyProof.lean), work, coverage, and a closure agreement remain independent reasons to withhold a competing grant.  The presence of one of these authorizations does not establish compliance with a stop instruction.  The [file proof](ConvoyFile.lean) covers the word interface.  The host remains responsible for separate checks of stop compliance, emergency response, arrival timing, and the completeness of each visit and roster.

```sh
lake -R -K leanThreads=1 build Demos.ATC.ConvoyExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcConvoy
```

## Airport lighting intensity tables

The normal settings in JO 7110.65BB tables 3-4-1 through 3-4-13 use visibility in thousandths of a statute mile and runway visual range in feet.  A table match tests an operating light at one observation.  The caller establishes whether the light must operate, supplies a physically available step, and identifies any applicable exception for the proposed setting.

| Calls | Evidence |
|---|---|
| `three`, `slope`, `path` | Three-step identification, approach, or alignment lights, two- or three-step VASI with a distinct twilight period, and five-step PAPI |
| `als` | Five-step approach lights, using the applicable runway’s RVR where available |
| `rail`, `unstaffed` | Two-step MALS or ODALS with an optional single-step RAIL, and separate conditions for unstaffed part-time towers in darkness without duplicate controls |
| `high`, `medium` | Runway light levels, including the supplied RVR equivalence for table 8 and visibility for table 9 |
| `taxi` | Equipment codes 1, 2, and 3 for one, three, and five steps respectively |
| `exceptional` | A pilot request, a qualifying directive, or a controller’s judgment where permitted for the table.  Nighttime ALS steps 4 and 5 require the pilot’s request. |

A failure to match the ordinary row alone establishes no violation.  For example, table 1 gives a daytime setting through five miles and a setting on request.  The caller distinguishes an unlisted condition from an observed mismatch, checks any exception, and reports missing evidence.

The [predicates](IntensitySpec.lean) and [word proofs](IntensityProof.lean) use the argument order in the [call proofs](IntensityExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](IntensityFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.IntensityExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcIntensity
```

## Runway status lights

Under JO 7110.65BB §3-4-19, the `current` call updates one of two service conditions.  The host passes 1 for a previously established condition and 0 otherwise.  Change code 0 preserves the condition, 1 suspends it, and 2 confirms it.  The next call uses 1 exactly when the previous result was 1.

| Condition | Suspension | Confirmation |
|---|---|---|
| Communication | Lost communication indication | Check and confirmation by technical operations |
| Permission to operate | Lights turned off | Return to service by technical operations |

The [history proof](StatusLightsProof.lean) starts each condition without evidence.  For every pair of finite histories, `operational` requires power and a confirmation as the most recent relevant event for each condition.  The caller assigns events to the right system and maintains both histories.

The caller binds an inability to accept a clearance to one report and one examination.  The `scan` call checks visual and ASDE coverage.  The `shutdown` call tests whether the report, completed examination, clear runway, and continued indication require shutdown.  For `reissue` the caller establishes the order of shutdown, the current runway assessment, and the separate clearance requirements.  The `requested` call checks a pilot’s request for an intensity adjustment against the observed response.

The [predicates](StatusLightsSpec.lean) and [word proofs](StatusLightsProof.lean) use the argument order in the [call proofs](StatusLightsExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](StatusLightsFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.StatusLightsExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcStatusLights
```

## Emergency routes and tower duties

Under JO 7110.65BB §10-1-6, the caller identifies all areas needed by responders during a single interval.  These include airport routes to and from an emergency elsewhere.  Other air and ground traffic may affect areas outside their paths.  The caller supplies these effects, including any interference from nearby aircraft.

The `avoid` call compares a protected region with an affected one.  Its first argument starts at 1 and thereafter is 1 exactly when the preceding result was 1.  The [area proof](ServiceProof.lean) characterizes a traversal of both lists by disjointness.  A complete positive assessment needs complete inputs.  The `emergency` call checks protection in the applicable circumstances.  The `monitoring` and `assist` calls distinguish workload from the need for directions.

The remaining calls check individual provisions of §§3-1-1, 3-1-2, 3-1-6, 3-1-10, 3-1-11, and 3-1-13 through 3-1-15.  The caller supplies applicability and local facts, including operational feasibility, the service agreement, and disruption as defined by the facility.  The speed input is in knots.  The response tests for Class C or D requests state the approval duty when traffic permits and the restriction on speeds above 250 knots.  A caller assessing a proposed approval must also test traffic conditions.

The [predicates](ServiceSpec.lean) and [word proofs](ServiceProof.lean) use the argument order in the [call proofs](ServiceExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](ServiceFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.ServiceExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcService
```

## Ground movement instructions

The tests apply to civil ground movements without waivers under JO 7110.65BB §§3-1-3, 3-1-4, and 3-7-1 through 3-7-4.  The caller identifies the addressed movement and phase, interprets the transmission, and supplies the time and applicability of approvals and directives.  The [route checker](TaxiRule.lean) handles visit order and multiple runway crossings.

| Calls | Inputs |
|---|---|
| `authority`, `completion`, `frequency`, `activation`, `exchange` | Local and ground coordination.  Exchange media are verbal, flight progress strip, other writing, and automation, numbered 1 through 4. |
| `method`, `follow`, `condition`, `checks`, `prefixType` | Specific instruction, follow conditions, dependence on other traffic, and positive control.  Prefixes 1 through 5 are taxi, proceed, hold, cleared, and proceed as requested. |
| `lengthDue`, `distance`, `fullLength` | The measured distance in feet from the intersection to the runway end, rounded down to a multiple of 50, and the rules for shortened runways |
| `route`, `limit`, `afterCrossing`, `progressive`, `urgency`, `approachHold` | Runway assignment, extent of route, crossing point, continuing directions, and required instructions |
| `power`, `wash`, `proximity` | Excess power, helicopter proximity, and a hold instruction clear of a runway |

The `lengthDue` predicate treats an applicable military directive as an exception to the routine announcement for a military aircraft.  Where a pilot also requests the distance, this predicate retains the request.  A caller without evidence on the scope of an exception should withhold judgment on an omitted announcement.

The [predicates](InstructionSpec.lean) and [word proofs](InstructionProof.lean) use the argument order in the [call proofs](InstructionExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](InstructionFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.InstructionExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcInstruction
```

## Traffic patterns and parallel operations

The `phase` call follows one cleared operation under §3-8-2.  Operation codes 1, 2, and 3 mean touch-and-go, stop-and-go, and low approach.  Observation codes 1, 2, and 3 mean touchdown, complete stop, and threshold passage.  Code 0 stands for any other observation.  The first call uses 0 for the previous departure flag.  Each later call uses 1 exactly when its predecessor returned 1.  The [classification proof](PatternProof.lean) equates the departure phase with occurrence of the corresponding observation in a complete history.

| Calls | Tests |
|---|---|
| `sequenceRule`, `optionUse` | Spacing adjustments and hold readbacks, and approval of the option at an operating tower |
| `weather`, `communication`, `sameDirection`, `opposite` | Parallel operations under §§3-8-3 and 3-8-4.  Distances in feet between runway centerlines, or nearest edges if a strip is involved.  The host checks wake separation. |
| `restricted`, `closedTraffic` | Low approach restrictions in feet above the airport and the response to a request for successive operations |
| `overhead`, `overheadBreak`, `overheadFlight` | Initial and break reports, conflict avoidance, and the initial point at a functioning tower |
| `practice`, `reports` | Military practice procedures, agreement terms, prior altitude information, and reports for overhead or straight-in maneuvers |

The [predicates](PatternSpec.lean) and [word proofs](PatternProof.lean) use the argument order in the [call proofs](PatternExport.lean).  Each Boolean input uses 0 or 1.  All calls return 0 for malformed input.  The phase result is 1 for departing and 2 for arriving.  Other calls return 1 for a met condition and 2 for a failed condition.  The [file proof](PatternFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.PatternExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcPattern
```

## Automatic terminal information service

[JO 7110.65BB §2-9](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap2_section_9.html) separates the recording, change announcement, and pilot contact.  `letter` takes an authorized contiguous range, the previous letter, an interruption in seconds (zero for continuous operation), and the proposed code.  Letters run from 1 through 26.  An interruption of more than 43,200 seconds restarts the sequence.

The caller identifies the operation, relevant changes, current reports, and applicable message content.  For `item`, the numbers exception covers current runway, wind, and altimeter information.  An acknowledgment concerns a specific recording.  A later broadcast can establish the changed item when the pilot previously acknowledged the original message.  The caller checks that the broadcast covered that item on all appropriate frequencies.  Rapid changes require direct issuance.  `sky` uses feet and thousandths of a statute mile.  `illumination` uses seconds since the last report.  `shortened` and `reminder` use completed days since the respective events.  The proofs take the contents of a transmission as input.

The [predicates](AtisSpec.lean) and [word proofs](AtisProof.lean) use the argument order in the [call proofs](AtisExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](AtisFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.AtisExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcAtis
```

## Terminal information and departure communications

[Altimeter settings](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap2_section_7.html), [departure information and communications](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_9.html), and [landing information and forwarding](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_10.html) impose different duties on the same flight.  Each call evaluates one provision.  The host supplies the applicable facility, service and aircraft class, controlling minima, and timely delivery of each item.  `Atis` checks the basis for omitting a transmission.  `Lineup` checks the additional takeoff wording.  `Field` covers braking reports and runway condition codes.

`radio` takes height in feet above the surface.  `changed` takes a ceiling in feet and visibility in thousandths of a mile.  The caller evaluates the highest circling minima independently.  `contact` uses a judgment about proximity to the half-mile point beyond the runway.  `delayArea` checks the duty to approve a pilot request when both space and traffic permit.  This test gives no authority to enter the area.

The [predicates](BriefingSpec.lean) and [word proofs](BriefingProof.lean) use the argument order in the [call proofs](BriefingExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](BriefingFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.BriefingExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcBriefing
```

## Terminal radio communications

The radio calls check one reported exchange or one tower assignment at a time.  JO 7110.65BB §§2-1-17(b,d–h), 2-4-3, 2-4-8, 2-4-9, 2-4-14, 2-4-15, 2-4-20, and 2-10-3(c) supply the selected tests.  The caller identifies the aircraft and the position, classifies the exchange, and reports which elements the participants spoke.  The transfer and readback monitors handle the sequence of events.

For `frequency`, the forms 1, 2, and 3 mean full frequency, fractional part, and omission.  The caller selects applicable exceptions for that destination.  A frequency in the 121 MHz ground band permits a fractional transmission.  Omitting the entire frequency needs separate evidence.  The helicopter relay test evaluates guidance for a known single pilot.

For `registration`, the prefixes 1, 2, and 3 denote November, type or model or manufacturer, and other forms.  For `carrier`, the number forms denote group, individual digits, and other forms.  For `weight`, the categories and spoken designators denote ordinary, heavy, and super.  These tests cover terminal operations.  The ground message test excludes final radar approach guidance.  The radio exception for Air Force One or Two applies to direct communication with the aircraft.

The [predicates](RadioSpec.lean) and [word proofs](RadioProof.lean) use the argument order in the [call proofs](RadioExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](RadioFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.RadioExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcRadio
```

## Ground deicing under Part 121

The selected tests in 14 CFR §121.629 cover the opinion about icing in (a), contamination and authorized underwing frost in (b), and the operating alternatives in (c) and (d).  The caller establishes applicability, the aircraft and operation, the contents of the operations specifications, and which personnel and critical surfaces require evidence.  The personnel test applies to one person.  Initial and annual flight crew evidence includes testing.

The contamination inspection uses exact seconds from completion of the inspection to the beginning of takeoff.  The host establishes that the check preceded takeoff.  An approved program may specify an inspection from inside.  The alternative in (d) requires an outside check.

The maximum test concerns one final application of fluid.  Its elapsed seconds begin at the start of that application.  The host supplies the applicable maximum, including any adjustment, and the inspection result.  Redoing the treatment and determining a new holdover time satisfies one alternative for the earlier application.  The new application requires a fresh evaluation.  A passing maximum test alone supplies no evidence of continuing fluid effectiveness or clean critical surfaces.

The [predicates](IcingSpec.lean) and [word proofs](IcingProof.lean) use the argument order in the [call proofs](IcingExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](IcingFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.IcingExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcIcing
```

## Event orders with bounded times

A record has a closed interval of possible times in nonnegative ticks.  The [order theorem](ChronologyProof.lean) proves that a proposed list admits a nondecreasing assignment of times exactly when every lower endpoint is at most every upper endpoint at or after its position.  The comparison includes each record against its own endpoints.  Checking adjacent pairs alone would accept the intervals [7, 8], [2, 9], [3, 5] in that order.

The host enumerates candidate orders, enforces any separate causal constraints, and applies `possible` with the strict flag clear for these pairs.  A set flag asks for distinct, ordered times for one pair.  The second export, `assignable`, tests whether an interval contains a time at or after a bound, or strictly after it.  The interval model assumes that the clocks have a common origin and that no additional relation restricts the choices within intervals.  Equal readings leave both orders open unless the host has independent sequencing evidence.

The [predicates](ChronologySpec.lean) and [word proofs](ChronologyProof.lean) use the argument order in the [call proofs](ChronologyExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](ChronologyFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.ChronologyExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcChronology
```

## Pilot and crew evidence

The [receipt theorem](PilotProof.lean) characterizes a search of the current clearances received by a pilot.  Each record has an aircraft key, an operation, a location, and a visit.  For a single candidate, the host passes its current validity and keys to `identifies`.  The list theorem assumes the caller has already selected the current received records.  An addressed transmission alone leaves receipt open.

The ordinary clearance condition in 14 CFR §91.129(i) concerns an aircraft operating on a runway or taxiway, taking off, or landing at an airport with an operating tower.  The host determines applicability and the meaning of each restriction.  Sections 91.3, 91.13, 91.103, and 91.123 supply the separate deviation, preflight, notification, and reporting tests.  The emergency priority report uses seconds elapsed from the applicable origin, supplied by the host.

The carrier duty and distraction tests in §121.542(a–c) cover ground operations involving taxi under the airplane’s own power, takeoff, or landing.  The device test in (d) uses flight time and duty station instead.  External judgments include whether an activity can distract the crew and whether a use follows approved procedures.

The [predicates](PilotSpec.lean) and [word proofs](PilotProof.lean) use the argument order in the [call proofs](PilotExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](PilotFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.PilotExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcPilot
```

## Arrival and exit

[ApproachSpec](ApproachSpec.lean) separates a landing clearance, threshold passage, touchdown, and runway occupancy.  A go-around withdraws landing authority.  The host must still record subsequent motion.  A threshold passage after a go-around retains a separation check as a project precaution.  The checker tests landing authority at touchdown under [14 CFR §91.129(i)](https://www.ecfr.gov/current/title-14/section-91.129) and records earlier authority at the threshold as a separate project finding.

[ApproachWords](ApproachWords.lean) defines the layout of `atcApproach.approach`.  Its arguments are the five-word visit key (airport, strip, aircraft, position, operation), the previous state, the record’s five-word key, mode, act, requirements, contents, and external checks.  The reply contains a new state, result, failed tests, and visit status.  Zero starts a new visit.  Result zero rejects a malformed input, 1 and 2 assess a proposal, 3 and 4 record an observation, and 5 and 6 identify another operation or a conflicting key.  A proposal leaves the state unchanged.  An observation updates it even when a test fails.

[ApproachProof](ApproachProof.lean) establishes the meaning of each duty and the persistence of failed tests.  [The execution proof](ApproachExport.lean) covers a series of calls with exact state reuse.  The host supplies the chronology, unique keys, instruction contents, clearance requirements, physical observations, and current separation, line-up, wake, and geometry findings.  A taxi record must satisfy any applicable §3-10-9(b)(1) directions.  The entry bit tests the distinct duty under §3-10-9(b)(2).  The host keeps each reply because an evidence bit records only the existence of a failure.

The visit’s acknowledgment flag assumes each identified acknowledgment answers all outstanding instructions in that history.  For overlapping instructions, [ApproachExchange](ApproachExchange.lean) proves that a table indexed by instruction number returns the same word as replay of each instruction’s own calls.  The host uses the visit for movement and exit duties, and each exchange for its acknowledgment, readback, and request.  An answer to one instruction leaves the others unchanged.  A request for a missing readback belongs to the original exchange.  The caller identifies the transmissions each reply answers.  Readiness for another movement requires a separate runway check.

## Airport operating rules

The caller identifies the airspace class and all applicable rules, including those incorporated by reference in [14 CFR §§91.126–131](https://www.ecfr.gov/current/title-14/part-91/subpart-B).  A towered departure requires communication with the tower and subsequent compliance with instructions.  For a satellite airport without an operating tower in Class C or D, the test uses contact with the responsible facility as soon as practicable after departure.  The four-mile check in §§91.126(d) and 91.127(c) uses altitude above ground at the boundary.  The caller supplies the weather assessment, tower contact, and actual landing clearance after a radio failure.  The IFR procedure in §91.185(c) remains an external finding.

Class B clearance, equipment, and pilot qualifications have separate tests.  The host supplies compliance with the referenced Part 61 qualifications, any applicable deviations, and the obligations of §§91.215 and 91.225.  The [Appendix D, section 4](https://www.law.cornell.edu/cfr/text/14/appendix-D_to_part_91) restriction applies to civil takeoffs and landings at listed airports.  A clearance to operate in the area leaves the pilot’s runway clearance requirement to the [pilot checker](PilotSpec.lean).

The [predicates](AirspaceSpec.lean) and [word proofs](AirspaceProof.lean) use the argument order in the [call proofs](AirspaceExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](AirspaceFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.AirspaceExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcAirspace
```

## Shared runway ledger

[LedgerSpec](LedgerSpec.lean) keeps the accepted grant on a physical runway separate from every observed instruction, entry, and occupancy.  Each of those observations opens a duty on its own visit, even after a refusal.  Release requires a matching owner or open duty and a nonempty list of met requirements.  It frees the owner only when that visit holds the runway.  A later observation can reopen a duty.  A used visit can never receive a new grant.

The host binds each visit key once to an airport, physical strip, and kind.  It records every opening, including one reported after reconciliation, and starts fresh release evidence at each grant or opening.  A convoy has one group key, and the host checks each member’s duties before release.  A change of membership needs a new key.  The [roster proof](LedgerRoster.lean) covers enumeration of every recorded key, optionally restricted to the strip or deduplicated, plus external visits.  Missing external traffic evidence keeps the completeness input false.

[LedgerWords](LedgerWords.lean) defines six exports.  Each observation uses `observe`.  A proposal calls `start` and then `tally` for each visit.  The host runs `gather` on the applicable findings from an initial zero before `propose` or `reconcile`.  Codes 1 through 5 mean met, failed, pending, unknown, and inconsistent.  The host supplies unknown for a missing finding.  An empty fold also gives unknown.  Result zero on an observation, proposal, or reconciliation signals a malformed call.  The host must correct the input before proceeding.

The [execution proof](LedgerExport.lean) relates those calls from empty tables to the decisions on every prefix.  It assumes that the caller uses the stored visit and owner words, reports all observations, supplies current results for every applicable check, and identifies the correct physical strip.  The [file theorem](LedgerFile.lean) covers the distributed bytes.  The example with a roster that omits an earlier duty demonstrates the consequence of violating the enumeration assumption.

## Recovery from an independent record

The [journal comparison](JournalSpec.lean) requires the same configuration and ordered events, including observations and refused proposals.  The host keeps a reference for the interruption point apart from the candidate.  It encodes each configuration and each event as a byte sequence that identifies the value uniquely.

The first frame carries the configuration.  Each later frame carries one event.  The host sends bytes in order, 256 after each frame, and 257 after the record.  It pairs the two streams, using 258 to pad the shorter one after its end.  Starting with state zero, the host calls `feed` with the current state and one pair, and retains the returned state and code.  After the last pair it calls `verdict` with the final state.

| Code | Evidence |
|---:|---|
| 0 | The state or framing is invalid.  Subsequent calls preserve this result. |
| 1 | The prefixes agree and the comparison is incomplete. |
| 2 | The streams differ.  Later malformed input changes the code to 0. |
| 3 | Both records ended and all tokens agree. |

The [file proof](JournalFile.lean) covers the comparison on the emitted module.  Only a final 3 permits replay.  The [continuation proof](JournalProof.lean) assumes the same deterministic monitor and configuration.  Equal records yield the same duties and results at every interruption and through the remaining events.  The caller establishes the origin of the reference, includes the configuration version and generation, and supplies the complete streams.

## Combined findings and runway calls

[CompositeSpec](CompositeSpec.lean) gives each required finding a visit, operation, rule, and evidence period.  The host names the required findings and certifies coverage separately from its statement about traffic.  The [composition proof](CompositeProof.lean) relates each monitor to its own projection of the history, gives the reply of the compiled ledger on the resulting checks, and proves that reconciliation preserves every other visit.  An empty or uncertified inventory prevents endorsement.

[Scoped calls](CompositeScope.lean) use `Inventory.checked` before a proposal or reconciliation.  The theorem `scoped_calls` characterizes both replies after any earlier history.  Each required key must name the requested operation, either the subject visit or a declared member, and the current period for that visit.  An individual request supplies an empty member list.  The caller establishes the correct group, the current periods, the complete rule set, and the association of each monitor with its key.

In the [worked example](CompositeCases.lean) each monitor returns a value even before it receives an event.  Two monitors for a key can therefore disagree because one still returns its initial value.  The example checks this interpretation of total monitors.  A source with optional reports needs a separate test for whether it has provided a judgment.

## Airport personnel and wind indicators

For [14 CFR 139.303](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.303), `training` requires initial training before the first covered duty and fewer than twelve consecutive applicable calendar months without qualifying training.  The caller supplies the longest such gap, including past intervals.  For a training completion after June 9, 2004, `trainingRecord` checks the date, description, and uninterrupted custody through the present or for twenty-four consecutive calendar months after completion.  The caller determines the applicable calendar intervals and supplies the duration of continuous retention.  Separate calls test staffing, the curriculum, communications, specialized duties, and delegation.

For [14 CFR 139.323](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.323), `mainCone` checks the airport wind indicator and `supplement` checks one runway available for air carrier use.  A location away from the runway end requires visibility on final and before takeoff at the same location.  Airport availability for air carrier operations at night determines the lighting requirement.  For `patternMarkers`, the caller supplies whether the airport serves any air carrier operation without an operating tower and whether the runway has a right-hand pattern.

The [predicates](OperatorSpec.lean) and [word proofs](OperatorProof.lean) use the argument order in the [call proofs](OperatorExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](OperatorFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.OperatorExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcOperator
```

## Airport condition reports and closed runways

[The condition specification](ConditionsSpec.lean) separates evidence for a movement, notification duties on a received report, the timing of an advisory, and the exchange with a pilot requesting use of a closed or unsafe runway.  The [history proof](ConditionsProof.lean) covers stale revisions, retransmission, ordering conflicts, and the effects of a change.  Under the project rule a material change requires a new exchange, including a new judgment about other traffic.  The exchange test by itself does not require a recovery report.  The [snow removal case](ConditionsExport.lean) includes a change, a restart, and an unresolved report after reopening.

The [word functions](ConditionsWords.lean) take an identity first and return it first.  The host matches the identity to its call.  Except for `decision`, the next result is 0 on success, 1 for a bad tag, or 2 for bad words.  Word validation checks ranges.  The [host proof](ConditionsHost.lean) establishes reachability from empty tables under the specified calls.

| Export | Use |
|---|---|
| `condition`, `disturb` | Tag 0 changes a version.  If the disturb flag is set, apply `disturb` to every stored row of that dependency.  Tag 1 records recovery for a version. |
| `report`, `status` | Update one row and query it on a common clock.  A new row starts with the dependency's `ever` flag in its `unsettled` word.  The status codes are 1 met, 2 failed, 3 pending, 4 unknown, and 5 inconsistent. |
| `notice` | Tags 0 through 5 record receipt, copy with source, confirmation, relay, unsuccessful contact, and NOTAM.  Tag 6 queries the remaining duties. |
| `advisory` | Tags 0 and 1 open a duty and record issue.  Tag 2 returns 1 closed, 2 due, 3 overdue, 4 timely, or 5 late.  The caller supplies the deadline. |
| `pilot` | Tags 0 through 6 cover request through advisory.  Every change requires tag 7 on every stored request for that dependency.  Tag 8 queries the request. |
| `decision` | Fold the status codes of the position and every other required row from 1.  The result is 1 eligible, 2 refused, 3 withheld, or 0 for invalid input. |

The [export proofs](ConditionsExport.lean) assume that each change completes its follow-up calls before another event.  The host stores requests throughout the history, including after a completed exchange.  The [file proof](ConditionsFile.lean) connects the bytes to the interface, replies on arbitrary words, and call sequences.

```sh
lake -R -K leanThreads=1 build Demos.ATC.ConditionsExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcConditions
```

## Pavement, safety areas, signs, and lighting

The tests under [§139.305](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.305) and [§139.307](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.307) compare exact measurements.  `hole` uses the smallest diameter of a circle that covers the entire hole and the slope to the nearest lip.  The caller supplies each point or a certified worst case.  Inputs for depths, edge differences, and diameter are thousandths of an inch.  Angular inputs are thousandths of a degree.  `slope` uses common units for horizontal distance and descent.  The word limits on descent and edge difference are 4,294,967,295.  The descent bound keeps doubling in range.

Under [§139.309](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.309), the caller establishes the applicable construction history, dimensions, and conditions of a safety area.  `fixture` checks functional necessity, practicability of the mounting and height, and an identified frangible point measured above grade.  Under [§139.311](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.311), each argument for a required system includes its approved scope and maintenance.  The host supplies eligibility for any exception, the airport class, the operating conditions, and the inventory of applicable installations.  The tests use the present-day sign requirements after the Class III transition.

The [predicates](FacilitiesSpec.lean) and [word proofs](FacilitiesProof.lean) use the argument order in the [call proofs](FacilitiesExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](FacilitiesFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.FacilitiesExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcFacilities
```

## Record retention and requests

The [record terms](RetentionSpec.lean) cover the ten classes in 14 CFR 139.301(b), the separate access and incident rules of 139.329(f), and requests under 139.301(a).  Access can continue after the general training term has ended.  A pedestrian alone can trigger the specific incident rule.  For a covered record the event date limits the specific term, while the content check depends on the parties.  Safety risk documentation can require both the analysis and mitigation periods.

The `retention` export of `atcRetention` accepts a class, fact bits, maintenance and content evidence, two pairs of clock status and count, a request, and an inventory.  [Row encoding](Retention.lean) defines the tags.  Invalid inputs return two zero words.  For each canonical row, [the program proof](RetentionProof.lean) gives the exact findings and a nonzero disposition.  [Field extraction](RetentionFields.lean) recovers the six findings from successive groups of three bits and the five disposition flags from individual bits.

The caller determines the inventory, dates, and complete intervals, and supplies one row for each applicable class.  A partial exception that changes which rules apply within a row falls outside the model.  A request leaves all term findings unchanged.  Expiration records the end of the listed minimum periods and grants no permission to discard a record.

## Aircraft rescue and firefighting capability

The checks in `atcFleet` cover the operation period and ordinary rescue index under [14 CFR 139.5](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-A/section-139.5) and [139.315](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.315).  The caller establishes the longest group serving the airport and the busiest three-month period.  Groups A through E have codes 1 through 5.  Under [FAA Order 5280.5D, 4.16.1](https://www.faa.gov/sites/faa.gov/files/2021-08/order-5280-5D-airport-certification.pdf#page=51), the `schedule` theorem connects the frequency and index calls to the departures in the longest group.  A shorter group leaves the count unchanged for a fixed period.  An authorized Class III alternative has its own test.

The equipment checks apply to a specified set of distinct vehicles under [139.317](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.317).  The caller identifies each qualifying vehicle and the quantities it carries.  Other checks concern radio capability, identification, readiness, response guidance, and access roads under [139.319](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.319).  The separate transition checks use [FAA CertAlert 24-11](https://www.faa.gov/airports/airport_safety/certalerts/part_139_certalert_24_11) for a change to fluorine-free foam.  Their inputs include evidence of test order, equipment configuration, and the applicable authorization.

The [predicates](FleetSpec.lean) and [word proofs](FleetProof.lean) use the argument order in the [call proofs](FleetExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](FleetFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.FleetExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcFleet
```

## Gate, apron, and movement area

[ApronSpec](ApronSpec.lean) describes a single visit.  The airport identifies the
areas, local issuers, control arrangements, and procedures.  The host supplies
observations and effective changes in order, including loss of contact or
accompaniment, the expiration of an instruction, and loss of evidence of compliance.
[ApronProof](ApronProof.lean) relates the findings and unresolved entries to that
history.  `following_requires_renewed_evidence` rules out another valid instruction
to follow an aircraft after loss of observation until fresh evidence arrives.

[ApronWords](ApronWords.lean) specifies the word order.  The host starts with a
zero cell for each participant and area and a zero status for each participant.
For a grant it reads `grantVerdict`.  For an observed entry it reads `escortView`
and `proposal` before recording the entry, including one that lacks evidence.
All calls to `updateCell` and `updateStatus` read the same preceding state.
A nonzero final word identifies a malformed call.

[ApronExport](ApronExport.lean) proves the individual calls, the results on raw
words, and `series` for any finite history.  The `runTouched_eq` proof permits
updating only the keys selected by `touches` and `Fact.observes`.  The
[trip example](ApronCases.lean) covers gate departure, pushback, entry, return,
and tow.  Its choices of local authority apply to the example.

## Vehicle entries after a stop

[VehicleStop](VehicleStop.lean) adds a project restriction to [Convoy](Convoy.lean).
An addressed stop bars entry for that visit until the controller gives a fresh
movement instruction for the participant, visit, and physical runway.  A crossing
instruction qualifies only when the preceding crossing requirement holds.
An instruction lifting the stop leaves the other entry requirements and
outstanding protections in force.  The [history proof](VehicleStopProof.lean)
preserves a recorded violation even after a new instruction.

[VehicleStopWords](VehicleStopWords.lean) defines `observe`.  Each visit starts
with state 1.  Arguments in order are the participant, visit, airport, strip,
previous-runway flag, previous state, tag, addressed participant and visit, and
the named airport and strip.  Tags 1 through 27 follow the convoy interface.
Tag 28 reports a fresh direction other than a crossing instruction.  The result
gives the next state, the restriction on a new entry, and the finding for
recorded entries.  The two findings use 1 for met, 2 for failed, 3 for unknown,
and 0 for a malformed call.

The [call proof](VehicleStopExport.lean) covers the state reached by applying
every observation to each visit in order.  A missing event name uses 0.  An
ambiguous attribution can produce more than one possible state.  For the
combined criterion, the host evaluates both monitors on the same order and
binding for each alternative.  A difference between alternatives leaves the
finding unknown.  An incomplete roster or record precludes endorsement.

## Rescue personnel and emergency plans

The [personnel requirements](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.319) in 14 CFR 139.319(i) apply to each responder and the available complement during carrier operations.  Initial training, live-fire participation, and medical qualifications have distinct evidence.  Medical instruction uses minutes.  A recurrence gap counts complete consecutive calendar months without the required event.  For records, the caller supplies the months of continuous retention after completion or confirms retention through the present.

The [airport emergency plan](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.325) checks cover §139.325(a–i).  The caller evaluates the scope and adequacy of the reported provisions, including qualifications about practicability.  The medical planning target uses the largest carrier aircraft reasonably expected.  Water rescue capacity uses the largest carrier aircraft in the required Index group.  The capacity comparison tests the full target.  A shortfall requires separate evidence about practicability.

The area of each body of water or marsh uses hundredths of an acre.  The test requires more than 16,000 units and terrain that conventional land rescue vehicles cannot traverse.  The caller establishes adjacency and intersection with the carrier flight paths.  A review involves all parties and covers the allocation of duties and the accuracy of the plan.  A qualifying exercise for the separate Class I requirement is full scale.

The [predicates](EmergencySpec.lean) and [word proofs](EmergencyProof.lean) use the argument order in the [call proofs](EmergencyExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](EmergencyFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.EmergencyExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcEmergency
```

## Fueling agents and cargo duties

The [program checks](FuelSpec.lean) cover the current duties in [14 CFR 139.321(a–g)](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.321).  The caller identifies the holder’s roles, the tenant agents, their personnel, the applicable items, and all qualifying records.  Inspection and written confirmation require separate histories per tenant.  Both types of records have retention checks.  The [retention model](RetentionSpec.lean) covers the separate requirements of §139.301.

The [word program](Fuel.lean) takes inclusive deadlines on one caller-supplied time scale.  The host calculates each period using the applicable calendar.  An action starts the next interval even when the action was late.  The earlier failure persists.  A change of evaluation time requires replay of each history and the supervisor roster at the new time.  The host includes the current interval for an ongoing duty.

The individual supervisor provision and the agent’s completion finding answer different questions.  [FAA Order 5280.5D, §§4.19.2.7–9](https://www.faa.gov/sites/faa.gov/files/2021-08/order-5280-5D-airport-certification.pdf#page=61) addresses initial training, enrollment at the start of duties, and recurrence.  The host supplies enrollment and completion separately.  Enrollment alone leaves completion unproved.  The roster check concerns completion as of the stated time.  The host checks recurrence and the qualifications of each trainer at the time of instruction.  Under paragraph (g) the model applies another authorization to the corrective requirement and evaluates the notice separately.

The [roster proof](FuelRoster.lean) uses two flags alongside the returned completion word.  The first starts true and remains true while every action status is 1 (outstanding).  The second starts false and becomes true on a pending provision (code 2) after duties began.  When both hold, the agent’s result is 3 (enrolled only).  An unknown enrollment cannot erase another person’s known enrollment in this case.  A missing completion record makes the first flag false.

The [proofs of the calls](FuelExport.lean) cover malformed input, successive intervals, and a list of supervisors.  The [checked examples](FuelCases.lean) include late instruction and a notice due under a corrective exception.  The [file proof](FuelFile.lean) identifies the bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.FuelExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcFuel
```

## Operator safeguards and unsafe areas

For one proposed air carrier use, [§139.343](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.343) restricts the portions made unsafe by an uncorrected condition when the holder cannot meet subpart D.  The caller supplies those findings and any authorization from the Administrator for the specified use.  Results concern the named portion under this rule.  The caller must check any closure or conflicting movement separately.

The obstruction test under [§139.331](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.331) accepts any authorized treatment or an FAA study dispensing with treatment.  The [§139.333](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.333) checks distinguish ownership of navigation aids, help to another owner, harmful construction, and signal protection.  Compliant fencing in a covered area satisfies the entry duty in [§139.335](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.335).  The blast test requires evidence for persons and property.

For [§139.341](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.341), `workArea`, `workAccess`, and `aidArea` return 1 when the specified clause applies.  When any clause covers the item, the input to `marking` and `lighting` is 1 in the first position.  The caller establishes the site facts, the appropriateness of lighting, and the procedures to prevent damage to underground facilities.

The [predicates](SafeguardsSpec.lean) and [word proofs](SafeguardsProof.lean) use the argument order in the [call proofs](SafeguardsExport.lean).  Each Boolean input uses 0 or 1.  Each call returns 0 for malformed input, 1 for a met condition, and 2 for a failed condition.  The [file proof](SafeguardsFile.lean) identifies the executable bytes.

```sh
lake -R -K leanThreads=1 build Demos.ATC.SafeguardsExport LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
make file-atcSafeguards
```

## Airport inspections and condition reports

[Inspection duties](InspectionSpec.lean) cover scheduled, unusual-condition, and accident or incident inspections under [14 CFR §139.327](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.327).  The manual can replace the daily schedule.  A special trigger creates its own obligation.  The host identifies each inspection, supplies the judgments of timeliness and adequacy, and associates records with completed actions.  A missed obligation survives late completion.

[Snow and ice control](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.313) and [condition reporting](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-139/subpart-D/section-139.339) have distinct findings.  A report starts its collection and distribution duties.  For snow, each carrier has separate evidence of normal access to a portion and insufficient clearance for its aircraft.  The [distribution proof](InspectionAudience.lean) requires a complete roster, an applicable report, and successful assessments of the dissemination, channel, and record for each recipient.  It establishes an action after the trigger, no missed or open distribution duty, and affirmative evidence of channel, contents, and retention without contrary judgments.

The host starts with the key followed by zeroes and calls `update` in time order.  The [word representation](InspectionWords.lean) uses 29 words per key.  The [export proofs](InspectionExport.lean) connect each `assess` reply and the `combine` fold to the [history predicates](InspectionProof.lean).  The [file proof](InspectionFile.lean) concerns `atcInspection.wasm`.  The [examples](InspectionCases.lean) distinguish a late action from its record, two carriers with different access, and a third whose access remains unknown.

## Tower service and control transfers

The [service specification](TowerSpec.lean) tracks runway duties across closures, loss of service, and restoration.  A position report withdraws recovered authority.  Reconciliation requires evidence for each relevant movement in the current service period.  Even a successful reconciliation leaves open duties and grants in force.

The [control proof](TowerControl.lean) takes a nonempty list of valid accounts of one transfer and a common last confirmed station.  The transfer takes effect when the [control decision](Transfer.lean) allows every account.  If every account rules it out, control stays with the last effective holder.  Missing or conflicting evidence withholds recovery.  The host must bind subsequent evidence to the same exchange before it can resolve an uncertainty.

The [word host](TowerHost.lean) keeps a list of bindings without duplicates.  Its calls to [the compiled functions](TowerExport.lean) cover all finite command sequences starting with empty storage.  The host must establish the traffic inventory and record grants at the corresponding requests to use the stronger exclusion results.  The [examples](TowerCases.lean) include contradictory reports, repeated closures, stale evidence, and independent runways.  The [file proof](TowerFile.lean) covers `atcTower.wasm`.

## Wildlife hazard records

The [specification](WildlifeSpec.lean) for [14 CFR §139.337](https://www.ecfr.gov/current/title-14/section-139.337) distinguishes immediate action on detecting a hazard from the assessment required after a qualifying occurrence.  The [finding proofs](WildlifeMeaning.lean) cover the evidence for the assessment, its submission, the Administrator’s decision, plan approval and implementation, and reviews.  The caller supplies the records, calendar deadlines, and judgments about the facts.  A missed review remains in the summary when a later review counts.

The [word functions](Wildlife.lean) and [row proofs](WildlifeProof.lean) cover each occurrence, plan, periodic review, event review, and summary step.  The [host procedure](WildlifeCases.lean) joins related records and tests the chronology of the reviews.  The [call proofs](WildlifeExport.lean) cover the rows and the folds.  In this module the host evaluates the links between rows as Lean functions.  The [file proof](WildlifeFile.lean) covers the five exports of `atcWildlife.wasm`.

## Rescue and firefighting coverage

The [coverage model](Rescue.lean) checks the [operational requirements](https://www.ecfr.gov/current/title-14/section-139.319) of §139.319(a–d), (g)(3), and (h)(1–2) for one airport.  A loss of a required vehicle starts a separate record for the response, restoration, and restrictions after 48 hours.  The host supplies the Index required and provided, applicability of exceptions, evidence for the conditions of any reduction, the immediacy boundary, and each operation’s compatibility with the available equipment.  The separate coverage test applies throughout the loss.

The [word functions](RescueWords.lean) also assess demonstrations from the alarm, the roster of required vehicles, and their arrivals and first applications of the extinguishing agent.  The [proofs](RescueProof.lean) cover the histories and the roster fold.  The [examples](RescueCases.lean) distinguish an unidentified vehicle, an incomplete roster, and observations across different alarms.  The [call proofs](RescueExport.lean) describe each export and the [file proof](RescueFile.lean) gives the bytes of `atcRescue.wasm`.

## Winter runway evidence

The [winter scenario](WinterSpec.lean) ties an operator’s report to one version of the runway plan and the last useful time for an advisory.  A new version requires recovery and fresh evidence for each affected row, its own report, discharge of the applicable notice duties, and a timely issue.  The host binds the affected rows to the plan and opens each advisory on receipt of the operator’s report.

The [joint test](Winter.lean) uses the stored words and calls of [the conditions host](ConditionsHost.lean).  Its equivalence with the history conditions holds for every record.  The query time applies to reports and issues within that record.  A review of an earlier point in the history requires its prefix.  The [examples](WinterCases.lean) distinguish a report for a prior version, a late issue, and delivery at the deadline.

## Required and optional reports

[Reports and keys](Sources.lean) separate an obligation’s aggregate result from the result for each required source.  A silent source contributes no observation.  Its absence leaves its own required finding unknown.  If the policy names no required source for a listed obligation, the aggregate still needs a report.  [Agreement and exclusion](SourcesProof.lean) proves when the compiled ledger grants or releases a visit and which later observations can open a duty on a reserved runway.

[Scoped requests](ScopedSources.lean) check every listed key against the operation, the target visit or a named group member, and that visit’s current period.  The theorem applies after any interleaving of reports, requests, and observations.  The host supplies source identities, attribution, group membership, periods, and evidence of inventory completeness.  The [worked sequence](SourcesCases.lean) includes an observed issue after refusal and a release that requires new evidence.

## Ramp access and taxiway assignment

The [transfer rule](TransferLaneSpec.lean) uses the ramp and movement evidence at the instant of each proposal.  The host supplies a complete priority list with distinct movement identities and a report about each far exit.  [Selection and exclusion](TransferLaneProof.lean) characterizes the first eligible movement and proves that a later loss of authority leaves the holder unchanged.  Only a verified exit at the other end for the same movement releases the segment.

The [composition proof](TransferLaneExport.lean) relates calls to both programs to the area and segment records from the same history.  The caller retires a waiting request when its party leaves that ramp, reports unauthorized use of the segment, and distinguishes the two ends.  The [examples](TransferLaneCases.lean) include a return to the near end, reentry under a new instruction, and a later selection based on refreshed evidence.

## Tower reservations and the runway ledger

The [reservation console](Reserve.lean) takes ordinary commands, reservation attempts, and release attempts.  It records every proposal.  An affirmative tower reply permits the host to record a grant only when the other checks pass.  For every input list, `follows` proves that the resulting history respects the tower rule, and `exclusive_words` proves that at most one visit has a grant on each physical runway.  The proof permits the host to refuse an eligible proposal.

The [joint decision](ReserveLedger.lean) takes the compiled ledger’s word functions as the external test.  A grant requires a fresh visit, a complete roster, a free runway, no open duty in the tally, and a nonempty list of met findings.  A release requires current recovery, no outstanding tower obligation for that visit, met findings, and a matching grant or open ledger duty.  A release for a visit without a grant preserves every grant.  The caller binds both records to the same visit and supplies the roster and the applicable checks.

The [file proof](TowerFile.lean) relates the console’s tower calls to the bytes of `atcTower.wasm`.  [Examples](ReserveCases.lean) separate recovery, occupancy, and ownership.  They include a withheld request followed by a grant and two requests on distinct strips.

## Mixed traffic through an interruption

The [shift policy](Shift.lean) assigns each visit to a physical runway and specifies the applicable local rules.  A local monitor sees a selection of the evidence and the recorded ledger decisions.  A new reservation or observed opening advances the affected visit’s period.  An external change can advance one period or all periods.  A release after a change requires reports for the current period.

The [decision proof](ShiftProof.lean) characterizes a grant or release using the local monitors’ specifications, current obligations, named reports, and prior ledger records.  A later conflicting entry preserves the existing grant.  Only a successful reconciliation for the affected visit can close its duty.  The [tower rule](ShiftTower.lean) checks the reply before a grant and recovery and movement duties before release.  Under the [common assignment](ShiftAuthority.lean) the tower grant word and the ledger owner words agree after every event.

The [restart proof](ShiftReplay.lean) relates the compiled journal comparison to the whole sequence of states and replies.  The host supplies independent retention, injective encodings, the same policy for the same configuration, and the remaining events in order.  The [examples](ShiftCases.lean) include an omitted tug, loss of tower service between a clear observation and a report, a closure during inspection, emergency protection, and an entry reported after a departure reservation.  The tug has an issued crossing duty.  The other visits rely on the named positions’ findings for the evidence of completion.

The [closure rule](ShiftRunway.lean) reads every proposed status change for a physical runway, including a change that the reopening check withholds.  For any shift policy requiring this rule, `grant_history` proves that a grant has a compiled call history with a later accepted reopening after each closing report.  Each such reopening has a version above every preceding forwarded version and meets all seven findings.  Status evidence changes neither the runway owner nor any open movement duty.  The host identifies the runway, supplies each proposal in order, and requires separate evidence of readiness.

The [inspection case](ShiftCases.lean) compares proposed changes after the inspector leaves and the position reports are current.  A direction alone, a duplicate version, a failed authority check, and an unresolved safety review each block the grant even with a claim that the runway is available.  The same request succeeds after a newer reopening with all findings met.

## Changes in firefighting capability

The [outage record](Outage.lean) distinguishes a reduction below the required Index from complete loss of capability.  The host identifies the change, ties each notice to that change, and supplies the end of the immediate response period.  The [examples](OutageCases.lean) distinguish a timely notice with wrong content, a late correction, a missing closure, and a missing notice to the assigned inspector.

The [word program](OutageWords.lean) takes the change key, the previous time and two state words, the event key, an action, three fields, and the event time.  The host starts each record with three zeros.  The first three results pass to the next call.  The remaining results report carrier notice, notice content, closure, inspector notice, observed operations, current capability, and evidence of a closing notice.  The last finding records issuance and does not track cancellation.

The [joint proof](OutageExport.lean) uses the coverage answer from [Rescue](Rescue.lean) and the current capability of every change.  The [file proof](OutageFile.lean) relates the joint calls with the compiled Rescue module to the bytes of `atcOutage.wasm`.  The host establishes the completeness of the change list, attributes each carrier operation to each applicable record, and supplies evidence of restoration for each affected change.  A favorable capability finding supplies no runway authority.

The [attribution proof](OutageScopeProof.lean) compares two calls per step and change.  Each observed movement belongs to every change recorded before it.  When its carrier status is uncertain, the host counts the movement as an operation in one history and as a clock observation in the other.  Agreement determines the operations finding for every attribution.  Disagreement gives two witnesses and an unknown finding under the [independence assumptions](OutageScope.lean).  The other six findings and the joint capability test agree in both histories.  The [examples](OutageScopeCases.lean) include multiple movements, overlapping changes, and a confirmed operation before restoration.

## Terminal separation

The [terminal criteria](TerminalSpec.lean) cover selected provisions for civil operations under JO 7110.65BB Change 3 and Notices 7110.801 through 805.  The [program](Terminal.lean) uses unsigned flight levels, feet, and thousandths of a nautical mile.  The caller supplies measurements and identifies the applicable rules and method.  The advisory, parallel approach, overtaking, target resolution, and wake checks report distinct findings.  A parallel runway distance of 2,500 feet or more leaves the additional clearance criteria outside this model.

The host assigns a separate chronological exchange to the pilot maintaining visual separation in each encounter.  It starts `exchange` at zero and checks the returned mask before retaining the next state or using a path.  It rejects a malformed record.  The [path proof](TerminalMeaning.lean) characterizes the two ordered exchanges on the selected history.  The host passes the common findings and the selected method’s findings to `joint` and supplies its verdict to `radar` for the visual method.

The [call proofs](TerminalExport.lean) and [file proof](TerminalFile.lean) relate the results to `atcTerminal.wasm`.  The program accepts a word for each numerical argument.  Handling a missing measurement, checking the source of a findings word, and determining whether the exchange record is complete belong to the host.

## Position relief

The [position relief model](ReliefSpec.lean) covers one transfer between two specialists at a staffed tower.  The caller supplies a complete chronological record and a fixed list of necessary questions.  The roles, traffic, local checklist, authority for an alternative briefing, and judgments of coverage, timeliness, and accuracy depend on the supplied evidence.

The host initializes the episode to 47 zero words and each question to its positive identity followed by five zeros.  For each canonical act it calls `update` once and `track` for each question, retaining the returned state only on code zero.  The [argument tables](ReliefWords.lean) distinguish Boolean act values from the four possible states of a recorded judgment.  The host reduces `questionStanding` with `combine` starting at grade zero, then supplies that grade to `answerAssumption` and `answerRelief`.  A nonzero code invalidates the call.

The [history proof](ReliefProof.lean) uses each specialist’s latest assessment during the briefing.  A withdrawal supersedes an earlier approval.  The first indication of assumption fixes the answer, even if the specialist renews approval later.  The outgoing specialist releases the position, notes the time, and uses that time to sign on the incoming specialist after review.  Sign-off or completion follows sign-on.  The [call proofs](ReliefExport.lean) distinguish the observation of assumption from its endorsement and the later progress of each question from its status at acceptance.  The [file proof](ReliefFile.lean) relates these results to `atcRelief.wasm`.

## Relief in a mixed shift

The [position relief monitor](ShiftRelief.lean) uses the episode and question words in the combined shift.  The caller supplies one position, the specialists, all applicable questions, and a projection from local observations to chronological lists of relief acts.  A single local observation can establish several facts.  Reports from other sources and runway decisions contribute no relief acts.

Where the policy includes this rule, the shift can accept either a grant or a release after relief starts only with a completed relief.  This project restriction preserves a grant and any open duty through an incomplete review.  Later evidence cannot cure an omission at assumption within the same episode.  The [authority proof](ShiftAuthority.lean) and [restart proof](ShiftReplay.lean) apply to this policy under their stated assumptions.  The caller still establishes that the traffic inventory and the specialist’s briefing reflect the position at the time.

## Crossing the holding position marking

The [physical crossing test](MarkingSpec.lean) compares the entry over the marking with a controller’s visual observation of the designated departure turning or with the departure’s passage of the named intersection.  Operation, airport, and physical strip must match in either case.  The separate [instruction policy](Spec.lean) requires passage before issuance.  The [comparison proofs](Marking.lean) relate definite and possible passages to projected crossing histories and identify the difference when the only earlier observation is a turn.

For one entry, the host initializes three flags to zero and fixes the operation, airport, strip, point, and entry interval.  It calls `observe` once per report and passes each returned state to the next call.  It calls `conclude` with the last state, the same entry limits, and the completeness flag.  The [word format](MarkingWords.lean) specifies the identity, diagnostic, and result fields.  The [series proof](MarkingExport.lean) covers this sequence of calls and the [file proof](MarkingFile.lean) identifies the bytes.

Each closed interval uses a common clock.  The model allows independent choices of times and either order at a tie.  An inverted interval anywhere makes the record inconsistent.  An incomplete inventory permits an earlier unreported observation.  The [cases](MarkingCases.lean) cover identity, uncertainty, and the largest word.  The host establishes observation quality, identity, independence, clock bounds, and completeness.

## Links between wildlife records

The [record comparisons](Habitat.lean) complete the four summaries of a [wildlife episode](WildlifeSpec.lean).  The host folds occurrences, determinations, event reviews, and lists of periodic reviews in strictly increasing key order within each group.  It retains the trigger word of each occurrence, the determination word of each plan record, and the final review state of each period sequence.  A summary of 32 rejects the input.

The host searches for the assessment submission cited by a determination, compares the event records with the occurrence and the plans in force at the time, and checks each sequence of periods against the implementation time.  It also checks each record in the reverse direction to detect a reference with no corresponding row.  The [link proofs](HabitatProof.lean) establish equality with the episode summary on canonical rows and rejection on malformed rows.  The [examples](HabitatCases.lean) include a decision before submission and a review that claims a plan was in force before implementation.

The [call proofs](HabitatExport.lean) cover the combined sequence of calls to both programs.  The [file proof](HabitatFile.lean) identifies the bytes of `atcHabitat.wasm`.  The caller supplies the collection of records, their identities, and the evidence for the findings in each row.

## Radar wake separation

The [table relations](RadarWakeSpec.lean) give terminal wake minima for each ordered pair of categories.  The [two tables](https://www.faa.gov/documentLibrary/media/Order/7110.65BB_Bsc_w_Chg_1_2_and_3_dtd_7-9-26_Final.pdf#page=329) distinguish an aircraft directly behind another from an aircraft on approach behind another.  [Notice 7110.806](https://www.faa.gov/documentLibrary/media/Notice/2026-08-11_Notice_7110.806_MEARTS_3_NM_Separation_Utilizing_FDM_v2.pdf) changes the paragraph letters.  The [table proof](RadarWakeProof.lean) covers every pair, including blank cells, and compares the minima in the two tables.  A blank cell supplies no minimum under that table.

The [word interface](RadarWakeWords.lean) takes distances in thousandths of a nautical mile with the lower bound rounded down and the upper bound rounded up.  The interval proof considers every rational separation within these bounds.  The host supplies applicability and the currency of each observation.  For Table 5-5-2 it checks applicability at the time the preceding aircraft is over the landing threshold.  The separate NOWGT test covers an ordered pair.  An aircraft with that indication needs the test on both sides when there is traffic ahead and behind.

For a proposed substitution under §3-9-6(f)–(h), the host supplies the clause, method, authorization, and evidence of separation by the time the follower becomes airborne.  The [program](RadarWake.lean) also distinguishes the parallel departure procedure for category I following category E and the notification due when a hold is necessary.  For the latter the host supplies the need, opportunity, and completeness, and calls `matchNotice` for each recorded message with a fixed aircraft and visit.  The [call proofs](RadarWakeExport.lean) relate the fold of these replies and the final `notice` call to the same recorded observations.  The [file proof](RadarWakeFile.lean) identifies the module bytes.

## Arrival communications and separation

The [arrival specification](ArrivalDuty.lean) distinguishes wake advisories, crossing separation, visual protection for a possible go-around, runway and wind information, and assistance while withholding clearance.  Each finding concerns one encounter or visit at a stated time.  The host supplies the geometry, the aircraft categories, whether the record is complete, and when the opportunity to act ends.  A finding can be met, failed, pending, unknown, inconsistent, or outside the scope of the selected duty.

The [word interface](ArrivalDutyWords.lean) uses categories A through I as 1 through 9.  The [trigger result](ArrivalDutyProof.lean) passes to the advisory call for the same encounter.  Caution, position, altitude if known, and direction have distinct findings.  The [call proofs](ArrivalDutyExport.lean) include malformed words.  The [file proof](ArrivalDutyFile.lean) identifies the bytes.

Under [§3-10-4(c)](https://www.faa.gov/documentLibrary/media/Order/7110.65BB_Bsc_w_Chg_1_2_and_3_dtd_7-9-26_Final.pdf#page=204) the separation test keeps radar, interval, and their alternative separate.  Interval bounds in whole seconds include both ends.  The host supplies the relevant observations and an outward bound on elapsed time, or marks it unknown.  Where the host establishes applicability for a pair with no listed interval, this interpretation requires appropriate radar separation.  A table lookup alone cannot supply that fact.  The [cases](ArrivalDutyCases.lean) test the boundaries and distinguish timing evidence from duties to communicate.

## Passage evidence at transmission

The [receipt model](MarkingReceipt.lean) takes one crossing, the departure operation, and a record in receipt order.  It uses only reports before the first instruction in that order, even if the report and the instruction have the same clock reading.  The passage test requires an ordered interval for every received report and a matching passage whose upper time bound precedes the instruction.  The host establishes the identity of the aircraft flying the designated departure and the correspondence of the binding to the plan.

The [call proof](MarkingReceiptCalls.lean) uses two runs of the marking program at the instruction time.  The first checks consistency across all reports.  The second checks passage alone.  The host supplies completeness word 1 to both runs.  The two comparisons use only inconsistency and definite passage, which give the same answers with either completeness word.  The proof relates the result to the passage condition in the [instruction policy](Spec.lean) under its other hypotheses.

Later reports can change the finding about physical entry.  The finding at transmission stays fixed.  The [examples](MarkingReceiptCases.lean) include an earlier turn, a report that arrives late, and observations with equal clock readings.

## Advisory messages for one encounter

The [message history](ArrivalMessages.lean) fixes the recipient and the traffic by aircraft and visit, together with the encounter.  Only transmissions with those identities before the first matching closure can supply any part of the advisory.  The caller establishes that the parts belong to one advisory and still apply.  The caller also supplies the situation, the controller’s knowledge of altitude, and the completeness of the record.

The [history proof](ArrivalMessagesProof.lean) characterizes each item by the transmissions in that prefix.  An affirmative transmission supplies the item even if another transmission omitted it.  The theorem about delivery requires altitude when the controller knew it.  The altitude result for unknown or conflicting knowledge still enters the four-item result.  The [cases](ArrivalMessagesCases.lean) include a split message, different visits, and a late transmission that leaves the result unchanged.

## Interleaved pilot exchanges

The [exchange history proof](TerminalTrace.lean) assigns each pilot a separate state in the current encounter.  The caller supplies chronological inputs, pilot identities, and increasing encounter numbers.  The host opens each encounter with empty records, stops at the first rejected input, and returns the unprocessed suffix including that input.  For every accepted prefix, the retained words equal the results of the exported reducer on that pilot’s own events in the encounter, in order.

A trusted partial recording preserves the events it contains and their order.  An observed qualifying exchange persists under every insertion of missing calls.  When the recorded calls establish no exchange, the pilot and joint verdicts for all possible completions reduce to two tests, one with a qualifying exchange and one without.  A disagreement leaves the verdict incomplete.  The [examples](TerminalTraceCases.lean) distinguish the pilots’ acknowledgments and compare the separate records with a single shared record.

## Endorsement of a wake advisory

The [endorsement proof](ArrivalMessagesEndorse.lean) relates the replies from `trigger` and `advisory` to the ordered transmission history.  For valid inputs the result passes exactly when the advisory applies, matching calls supplied the caution, position, and direction before the first matching closure, and the altitude condition holds.  The altitude condition requires evidence that the controller knew and supplied the altitude or evidence that the controller lacked it.

The examples compare all four knowledge values with and without a spoken altitude.  Unknown or conflicting knowledge leaves endorsement withheld even if the recording contains an altitude.  The result concerns this advisory for one encounter.  The timing of the opportunity, the controller’s knowledge, and the interpretation of the transmissions are inputs.

## Radar evidence through liftoff

The [history specification](RadarHistorySpec.lean) selects distance reports for an ordered pair of aircraft and visits through the first liftoff of the follower on that visit.  A report at that instant counts.  A liftoff marker for another aircraft can carry a simultaneous report for the selected pair without closing the interval.  Until a matching marker appears, the caller must confirm that the follower is still on the ground.

The [proof](RadarHistory.lean) relates the sequence of `distance` calls and the final `substitute` reply to independent choices of a rational distance within each current report’s bounds.  On a nonempty table cell, an obsolete reading leaves its distance unknown, a conflicting report prevents endorsement, and an incomplete record can lack a qualifying measurement.  The [cases](RadarHistoryCases.lean) test the cutoff, repeated visits, and ambiguous measurements.  The caller supplies report validity, coverage, and the authority to use the method.  The result concerns establishment by liftoff, with continuing separation a separate duty.

## Confirmation on the ground

The [evidence proof](RadarEvidence.lean) covers two sources of timing evidence for the same follower and visit.  A liftoff marker or a confirmation that the follower remained on the ground through the check permits use of the distance record.  Without either source, the timing facts are unknown.  With both, they conflict.

`RadarHistory.Evidence.series` covers the distance calls for selected observations in all four cases.  It gives the exact two timing words the host supplies at the final call and its reply.  The other findings keep their original values.  An affirmative result requires exactly one timing source and the [history test](RadarHistory.lean) to succeed.

## Taxi instructions and sea-lane follow-up

The [controller duties](SpecialDutySpec.lean) distinguish an open opportunity to give an instruction, a complete record, and missing evidence.  The [word interface](SpecialDutyWords.lean) takes an identifier first and echoes it before the finding.  Codes 1 through 6 mean met, failed, pending, unknown, inconsistent, and outside scope.  Zero reports an invalid argument.  For `duty` and `prefer`, each unknown fact admits both Boolean values, and a conflict admits neither.  A one-part duty ignores the value of its second item after checking the encoding.  The [proofs](SpecialDuty.lean) compare the result with all admitted cases.

For a floatplane, the caller identifies a single line-up instruction by aircraft, visit, lane, and instruction number.  The first practical opportunity ends at an explicit matching observation.  A clearance for that instruction must precede the observation to count.  Start with state zero after line-up and carry the last returned state into each `follow` call.  The [series theorem](SpecialDutyExport.lean) relates these calls and `finding` to the ordered record at fixed completeness.  The [file proof](SpecialDutyFile.lean) covers the encoded module.  These checks assume accurate observation order, identities, applicability, and coverage.

## Active runways and line-up staffing

[RunwayUse](RunwayUseSpec.lean) covers selected facility procedures in JO 7210.3EE §§[10-1-7](https://www.faa.gov/documentLibrary/media/Order/7210.3EE_Bsc_w_Chg_1_2_and_3_dtd_7-9-26.pdf#page=269) and [10-3-8](https://www.faa.gov/documentLibrary/media/Order/7210.3EE_Bsc_w_Chg_1_2_and_3_dtd_7-9-26.pdf#page=279) with [Notice 7210.979](https://www.faa.gov/documentLibrary/media/Notice/2026-10-09_NOTICE_7210.979_10-3-8_LUAW_Operations_FINALv2.pdf).  Each [word function](RunwayUse.lean) tests the supplied facts for one operation or record.  The [exactness proofs](RunwayUseProof.lean) distinguish a met provision (1), a failed provision (2), and a malformed argument (0) even when the condition for applying a rule is false.  The [call proofs](RunwayUseExport.lean) and [file proof](RunwayUseFile.lean) cover the exported functions in `atcRunwayUse`.

A caller checks the Local assignment and watch supervision for each proposed line-up.  For multiple aircraft on the same runway in daylight, a staffed assist or monitor means a separate person in this model.  The landing test checks the terms of a permission in the directive.  The caller determines whether the directive addresses landing at all and supplies the applicable operating conditions separately.  The day numbers for a proposed night intersection procedure and its submission use the same calendar.  Neither an accepted directive nor an accepted assignment establishes movement authority.

## Takeoff weather and obstacle procedures

[TakeoffWeather](TakeoffWeather.lean) models selected provisions for instrument departures from civil airports.  The [word functions](TakeoffWeatherWords.lean) and [exactness theorems](TakeoffWeatherProof.lean) use visibility in eighths of a statute mile and runway visual range in feet.  The [export proofs](TakeoffWeatherExport.lean) give the call signatures and replies.  The [file proof](TakeoffWeatherFile.lean) covers `atcTakeoffWeather`.

For [§91.175(f)](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-F/part-91/subpart-B/section-91.175), `scope` checks the part, flight rules, and airport.  The caller identifies any approved exception to (f)(3) under (f)(4).  For the ordinary route test, `assigned` means use of the procedure or route that air traffic control assigned.  The [2007 explanation](https://www.govinfo.gov/content/pkg/FR-2007-06-07/pdf/E7-10609.pdf#page=13) discusses previously approved routes.  The [2009 amendment](https://www.govinfo.gov/content/pkg/FR-2009-05-01/pdf/E9-10089.pdf) restores the assigned alternative.  The `obstacle` test accepts only part codes 121, 129, and 135.  An air traffic control assignment alone cannot establish compliance with an operator’s performance limits.  For [§91.175(h)](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-F/part-91/subpart-B/section-91.175), the caller first establishes that conversion applies.  If a minimum has no row in the published table, `rvrRow` returns (6, 0) and `visibility` returns 6.  A host needs a separate finding for the missing row before combining results.

For [§121.651(a)](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-121/subpart-U/section-121.651) and [§135.225(g–i)](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-135/subpart-D/section-135.225), the caller checks both `source` and the corresponding weather test.  For [§125.381(a)(1)](https://www.ecfr.gov/current/title-14/chapter-I/subchapter-G/part-125/subpart-K/section-125.381), `weather125` checks the supplied comparison with the operator’s specifications.  The caller supplies the applicable specifications, approvals, operating limits, and reports.  None of the weather findings issues a clearance.

## Pilot priority, aircraft lights, and crew duties

[Right of way](RightOfWaySpec.lean) separates a priority comparison from a pilot’s conduct.  Each [word function](RightOfWay.lean) reads complete observations for one provision at one event.  A priority table returns 1 for the first craft, 2 for the second, and 3 when that comparison assigns neither.  Other tests return 1 for a satisfied implication and 2 for a violation.  All exports return 0 for an out-of-range input, including an unused flag.  The [proofs](RightOfWayProof.lean) give both directions for each table and test.

For [14 CFR §91.113(d)](https://www.ecfr.gov/current/title-14/section-91.113), the caller identifies the categories and their relationship.  The class codes are balloon, glider, airship, and other powered aircraft, in that order from 1.  The last includes powered-lift in either mode under [Amendment 91-381](https://www.govinfo.gov/content/pkg/FR-2025-07-24/pdf/2025-13972.pdf#page=187).  For an encounter with landing traffic the caller can pass the result of `landing` to `giveWay` after comparing the priority with 2.  Competing provisions need separate review.

On water, an overtaking craft may change course either way to pass well clear.  The corresponding rule in flight requires a turn to the right.  The [cases](RightOfWayCases.lean) distinguish these operations and test the separate lighting period in Alaska.  The caller selects the applicable provision, supplies the observations, and decides whether a change of course kept the craft well clear.  The [export proofs](RightOfWayExport.lean) and [file proof](RightOfWayFile.lean) cover the word tests.

## Tower procedures and deicing

`atcFacilityPlan` tests the selected managerial and traffic management duties in FAA JO 7210.3EE Change 3, §§10-1-5, 10-1-6, 10-1-8 through 10-1-10, 10-1-12, and 10-1-13.  [Facility findings on words](FacilityPlanWords.lean) lists the arguments and output order.  Each export returns the caller’s identity word and one to five findings.  A malformed input sets every finding to zero.  Code 1 means the predicate holds and code 2 means it fails.  The predicates of `suggestion` and `deiceAdvice` concern guidance.

The authority and report calls use the party named in the same report.  The caller authenticates the report and supplies the airport, physical runway, change number, and action.  The proof of `ready_iff` requires both an authorized party and an exact match.  Active runway selection has separate findings.  The proof of `factors_iff` covers every factor supplied.  The caller establishes completeness and the facts about local procedures.

The deicing checks under §10-1-12(c) concern participation at the airport operator’s request.  The facility coordinates each time with the center.  The center forwards that time to the command center.  A ground stop applicable to a treated aircraft suspends the duty to release it.  A positive release finding in that case gives no movement authority.

## Reopening a closed runway

The [reopening history](ReopeningSpec.lean) covers one physical runway in both directions.  A closing report puts a closure on record even when the reported version is late.  Another inactive status leaves the closure in place.  A change to an active direction alone can take effect only in the absence of a closure.  Reopening for active use requires an outstanding closure, a version greater than every version forwarded to the condition monitor, and seven positive findings.

The caller starts with closure and version both zero.  For each proposal, `atcReopening.step` takes those two words, the kind of change, the proposed version, and the findings for authority, report matching, selection authority, coordination, wind, procedures, and safety factors.  The [word program](ReopeningWords.lean) gives the codes.  The program checks the range of every finding even for ordinary changes.  The reply contains the decision, the next closure word, and the next version.  Only code 1 sends a change at the proposed version to `atcConditions`.  Code 2 withholds the change, and code 0 signals malformed input.

The [proof](Reopening.lean) relates each decision to the preceding proposals and the changes sent to the condition monitor.  After a reopening, `reopening_due` requires recovery of that version and a later report for any dependent row that meets its requirement before the next change.  For complete evidence, `opening_iff` uses the findings computed by `atcFacilityPlan`.  For partial evidence, `fused_iff` assumes each supplied finding describes the same set of possible records and that the set contains the true facts.  The host supplies the set of records.  A reopening requires every finding to hold throughout that set.  An extra record can prevent reopening.  Omitting a record can conceal a failure.  The caller authenticates the reports, binds the airport and runway, and supplies every known factor.  The general test on a list of factors accepts an empty list.

## Partial observations of a proposed reopening

The [typed record](ReopeningInputSpec.lean) fixes the sample airport and physical runway to 1 and the proposed action to open.  The caller supplies a reported version and either a value or an unknown for each other field.  A complete record fits when it agrees with every supplied value.  Unknowns vary independently.  The caller accounts for all material facts and ensures that the true record fits.

The [proof of equivalence](ReopeningInput.lean) limits the search to at most 48 reports, 192 selections, and three assessments per safety category.  Each record includes all seven categories.  Within a category, any known factor left out of the assessment counts as an omission.  The theorem `input_code_typed` proves that a reopening succeeds exactly when the runway is closed, the proposed version exceeds the recorded version, and every fitting record meets the requirements.

The [program calls](ReopeningInputCalls.lean) allow the caller to choose identifiers for each alternative.  The [combination proof](ReopeningInputCombine.lean) checks the compiled `atcFindings.combine` calls for each group of alternatives.  The caller takes the conjunction of the seven category results and passes the findings to `atcReopening.step`.  The [test cases](ReopeningInputCases.lean) distinguish an unknown that leaves the decision unchanged from missing evidence that prevents reopening.

## Distance intervals for simultaneous movements and sea lanes

The [interval model](BoundedReadings.lean) allows any rational distance between two inclusive whole-foot bounds.  The caller supplies a Boolean observation or leaves it unknown.  An unknown admits both values at every distance.  For each fixed value, the test must agree with the predicate at whole feet, and increasing the distance must preserve a positive result.  Under those hypotheses, testing the distinct endpoints gives the same finding as considering all fitting pairs of distance and observation.

With reversed bounds there are no pairs and the finding is inconsistent.  Otherwise the finding is met if every pair passes, failed if every pair fails, and unknown if both results occur.  The [examples](BoundedReadingsCases.lean) include an exact distance and an interval with an endpoint at the minimum.

The [applications](SpecialBounds.lean) cover conflict evidence for simultaneous pad movements and landmark evidence for a preceding departure or arrival on a sea lane.  The [proofs of the calls](SpecialBoundsCalls.lean) use the compiled `atcSpecial` exports and `atcFindings.combine` starting at code 5.  They assume valid aircraft categories for the sea lane tests.  The host supplies the other facts, establishes applicability, and identifies the distances and observations to which the tests apply.

## Native comparison

The [native driver](../../tests/TestSupport/ATC/Calls.lean) reads one record per call.  Each record consists of four fields separated by `|`.  The fields give the program name without `atc`, the export name, the argument words, and the expected result words.  A space separates unsigned decimal words in calling order.

```sh
lake -R -K leanThreads=1 build atc-calls
printf '%s\n' 'Footprint|sampleAge|5 7 6 8 8 3|1 3' | .lake/build/bin/atc-calls
```

The executable runs the Lean function on the supplied arguments and checks the result against the recorded words.  On success it writes a case for the [Wasmtime driver](../../tests/verified/cases.py).  An unknown export, a wrong number of arguments, an invalid word, or a difference in the result stops the comparison.
