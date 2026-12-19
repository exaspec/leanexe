# One coordinated runway crossing

This research model addresses one decision at a time. A controller at one position
wants to instruct a taxiing aircraft to cross an active runway behind a particular
departure. The controlling position and the issuing position are distinct. The
aircraft is already assigned a route to the specified crossing. Its earlier runway
crossings are complete. One episode covers at most one crossing.

## Sources and limits

The baseline is [JO 7110.65BB Change 3](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/index.html),
effective July 9, 2026. The links below are live FAA pages. Check the edition
when reusing them. A new edition, an applicable notice, a local directive or a
waiver requires review. This is a selected interpretation for simulation.

| Paragraph | Scope in [Spec.lean](Spec.lean) | Additional assumptions and policy |
|---|---|---|
| [3-1-3(a,b)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_1.html) | `Coordinated` requires prior local authorization at the runway and point. | `verbalCross` denotes verified verbal coordination with the prescribed word and location. We bind it to both aircraft, the exact departure operation and controller assignments. Supersession and withdrawal end its validity. |
| [3-1-3(c)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_1.html) | `NotificationDue` tracks ground control's completion report to local control. | Also enforce this handshake for the modeled split positions. The host confirms completion and delivers the report. |
| [3-7-1(a), 3-7-2(a,c)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_7.html) | `Explicit` checks the movement, runway and location. | Only one explicitly named crossing. Exclude all pilot instructions conditioned on traffic. A dependency between controllers is distinct from a condition spoken to a pilot. |
| [3-7-2(g)(1)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_7.html) | `DepartureCondition` describes evidence of passage at the point or a controller's visual observation of a turn. The restriction concerns movement past the holding position marking. | Require passage before issuing the crossing. Turn alone falls outside this conservative policy. Exclude altitude-restricted low approaches. |
| [2-4-3](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap2_section_4.html) and [3-7-2(h)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_7.html) | `ReadbackDue` identifies a hold needing a correct readback. | The host distinguishes a correct readback with identification from a generic acknowledgment and handles the request. Require discharge before endorsement. |

## Operating contract

* Use one authoritative episode per physical runway. Both runway designators share
  the same resource. The airport table is an externally validated snapshot of
  permitted points and position assignments. Serialize all proposals and evidence.
* Supply a complete chronological stream starting before any relevant coordination,
  hold or clearance. A plan fixes the sole relevant departure and crossing. The
  host verifies identity, location, message contents, applicability and freshness.
  An observed turn must be visual. Passage must refer to the designated departure
  and intersection. A generic indication of an empty runway establishes neither.
* Enter a gap on loss of coverage, ambiguity, changing traffic or assignments,
  unexpected actions or contradictory evidence. Never silently discard an issued
  instruction because the checker would have rejected its proposal. Reconcile
  outstanding authorities before starting any new episode.
* Charge an accepted crossing immediately. A matching observation of completion
  must follow issuance. Apply the FAA [clear-of-runway criteria](https://www.faa.gov/air_traffic/publications/atpubs/pcg_html/glossary-c.html)
  in the adapter. A timer, a nose position, a coordination withdrawal and a
  clearance readback each fail to establish completion.
* A departure reservation only arbitrates use of this runway against the crossing.
  Takeoff clearance, arrival separation, multiple simultaneous
  crossings, vehicles, emergency handling, speech recognition, sensor integrity
  and compliance by actual aircraft remain outside this model.

The report and readback predicates express duties that remain open. Proving a
controller will eventually perform them requires additional progress assumptions.
The stronger policy restrictions are engineering choices. A policy refusal alone
does not establish an FAA violation.

## Optional passage model

[Passage.lean](Passage.lean) uses a one-dimensional coordinate increasing along
the departure runway. Its inputs are in feet and seconds. They are bounds on
the actual interval between a measurement and the decision. A verified lower
bound on forward speed over that entire interval gives a lower bound on
displacement. A single speed measurement cannot justify that extrapolation.
Use zero only when non-reversal is supported. Invalidate the episode if a
rejected takeoff or other change invalidates the operating assumptions.

The lowest possible station of the rear of the aircraft is

    measured station − position error + minimum elapsed time × speed floor − maximum aft extent.

The test requires that value to exceed the upper bound on the crossing station.
The rule prescribes no such numerical formula. This stricter geometric test is
a simulation assumption about the evidence used for 3-7-2(g)(1). It introduces
no FAA separation minimum. Equality, overlapping bounds and uncertain passage
supply no evidence. Invalid envelopes cause a gap in [Evidence.lean](Evidence.lean).

The proof ranges over rational time and coordinates. It assumes correct association
of the track, clock, direction, speed bound, aircraft extent and surveyed crossing
with the named operation. It does not validate surveillance as an approved means
of observation. The optional adapter refuses raw passage events so the provenance
of every accepted crossing can be traced back to a sample.

## Wake interval for a departure pair

[Wake.lean](Wake.lean) implements a separate query under
[3-9-6(e), (f) and (g)(1)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_9.html).
These are the wake classes from A through I, not the three same-runway
separation categories. The adapter must supply an applicable pair of actual
operations, authoritative classifications, and two full-length departures
in the same direction on one runway using time separation. Each clock window
uses seconds on the same monotone scale, with any uncertainty rounded outward.

| Clause | Leader | Follower | Interval |
|---|---|---|---|
| (f)(1) | A | B through I | 180 s |
| (f)(2) | B or D | B through I | 120 s |
| (f)(3) | C | E through I | 120 s |
| (g)(1) | E | I | 120 s |

Use the lead's actual roll start. For the recommendation in the note after
(e), the demo waits for the interval to have elapsed before indicating that
this check is met. This is a conservative issuance policy. The mandatory
separation provisions and the recommendation about when to issue a clearance
have different force. No pilot waiver is modeled for these pairs.

* `refer` means unsupported, including pairs absent from these clauses,
  overlapping or invalid clock windows, parallel or opposite direction
  operations, intersection departures and use of the radar alternative.
* `holdUntil t` gives the earliest time guaranteed to suffice for every
  admitted roll start. Compare it to the lower bound on current time.
* `intervalMet` applies only to this pair and criterion. The caller must
  identify every relevant leader and check other applicable rules. Neither
  this result nor a runway reservation authorizes takeoff.

The two queries are independent. A departure may still be blocked by an
outstanding crossing when the wake interval has elapsed, or conversely.

## Fixed-size checks

[Words.lean](Words.lean) gives two positive predicates for use at a
machine-word interface. The host must supply the same identity and validity
comparisons as in the theorems and the flags of a represented state. A caller
must not transfer the state to a different plan or airport. The typed checker
retains the reasons for a negative result.

Clock bounds use unsigned 64-bit seconds in a common epoch, with lower bounds
rounded down and upper bounds rounded up. Require a fresh epoch before a
clock resets. The implementation tests the ordering of all four endpoints
before subtracting. It never adds the minimum to a word-sized timestamp.
The proof covers the entire input range, including malformed intervals.
