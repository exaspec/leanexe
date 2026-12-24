module

public import Demos.ATC.SourcesProof

@[expose] public section

/-! A worked example of the source host over the ledger calls.

The visits are those of `LedgerExport.bindE`: 21 an arrival, 22 a departure, and 23 a tug on
runway A, 31 a departure on runway B, and 41 a vehicle on runway C.  `bindE` places every other
key on the runway words (0, 0), and the vehicles 51, 61, and 71 use that runway; 62 is a vehicle
that never acts.  Rule 1 requires that the visit's runway be open for its movement, and rule 2
that its movement be complete.  Source 7 is the tower, source 9 a field observer, source 3 ramp
control, and source 5 the release authority.  Each visit's keys start at period 1, and the host
refreshes a visit's release key at its grant and at each observed opening, so the release keys of
21 and 22 are at period 2.
Every proposal states its roster complete with no external keys.

Every check below is the checker's: the host computes `sourceChecks` from the reports among the
events, and the replies come from the compiled ledger's word calls on the host's tables.
Each refusal of a single case is isolated by a call that differs from the refused one in that case
alone and passes (`example_isolation`). -/

namespace Demos.ATC.Sources.Cases

open Demos.ATC.Ledger Demos.ATC.Ledger.Words Demos.ATC.Sources Wasm LeanExe.Pipeline
open Demos.ATC.Composite (Obligation HostState)

def grantKey (k : UInt64) : Obligation UInt64 Nat := ⟨k, .grant, 1, 1⟩

def releaseKey (k : UInt64) (p : Nat) : Obligation UInt64 Nat := ⟨k, .release, 2, p⟩

/-- A certified inventory of one obligation with its designated mandatory sources. -/
def needs (o : Obligation UInt64 Nat) (mandatory : List Nat) : SourceInventory UInt64 Nat Nat :=
  ⟨[⟨o, mandatory⟩], true⟩

def report (s : Nat) (o : Obligation UInt64 Nat) (r : Result) : Console Nat Nat :=
  .report ⟨s, o, r⟩

/-- The steps, by index:

* 0–2: the tower reports A open for 21.  With the field observer designated mandatory, its silence
  withholds the grant; with the tower alone mandatory, the observer is optional, its silence
  changes nothing, and 21 is granted.
* 3–5: the proposal of 22 is refused, since A is held and the designated observer is silent, and
  the issue of 22 is then observed anyway, which opens its duty.
* 6–7: the tower's reports for 21, 22, and 62 differ from 61's grant key only in the visit, so
  61's grant key has no report.
* 8–9: the tower's report for 41 names the release operation, so 41's grant key has no report.
* 10–11: the tower's report for 51 names period 0, so 51's grant key at period 1 has no report.
* 12–14: for 31, the tower reports B open and the optional observer reports it closed: the same
  key disagrees, the aggregate is inconsistent, and the proposal is refused on the free runway B.
* 15–17: for 71, the tower reports open and the optional observer reports an explicit unknown,
  which stays effective: the aggregate is inconsistent and the proposal is refused.
* 18–22: after 21's grant, the tower reports its movement complete under the current release key,
  and the release authority reports under the stale period 1, so the release is refused for the
  authority's missing report though the aggregate is met; the authority then reports under period
  2, and 21 is released.
* 23–28: the tug 23 is refused while 22's duty is open, the authority reports 22 complete twice,
  22 is released, and 23 is granted.
* 29: 31 is proposed again with ramp control also designated: the aggregate stays inconsistent and
  ramp control's finding is unknown, so a known disagreement and an unknown finding appear in one
  request. -/
def steps : List (Console Nat Nat) :=
  [report 7 (grantKey 21) .met,
    .propose 21 [] true (needs (grantKey 21) [7, 9]),
    .propose 21 [] true (needs (grantKey 21) [7]),
    report 7 (grantKey 22) .met,
    .propose 22 [] true (needs (grantKey 22) [7, 9]),
    .observe 22 .issued,
    report 7 (grantKey 62) .met,
    .propose 61 [] true (needs (grantKey 61) [7]),
    report 7 ⟨41, .release, 1, 1⟩ .met,
    .propose 41 [] true (needs (grantKey 41) [7]),
    report 7 ⟨51, .grant, 1, 0⟩ .met,
    .propose 51 [] true (needs (grantKey 51) [7]),
    report 7 (grantKey 31) .met, report 9 (grantKey 31) .failed,
    .propose 31 [] true (needs (grantKey 31) [7]),
    report 7 (grantKey 71) .met, report 9 (grantKey 71) .unknown,
    .propose 71 [] true (needs (grantKey 71) [7]),
    report 7 (releaseKey 21 2) .met, report 5 (releaseKey 21 1) .met,
    .reconcile 21 (needs (releaseKey 21 2) [5]),
    report 5 (releaseKey 21 2) .met,
    .reconcile 21 (needs (releaseKey 21 2) [5]),
    report 7 (grantKey 23) .met,
    .propose 23 [] true (needs (grantKey 23) [7]),
    report 5 (releaseKey 22 2) .met, report 5 (releaseKey 22 2) .met,
    .reconcile 22 (needs (releaseKey 22 2) [5]),
    .propose 23 [] true (needs (grantKey 23) [7]),
    .propose 31 [] true (needs (grantKey 31) [7, 3])]

/-- The ledger requests of `steps`, with the checks that the reports give. -/
def requestsS : List (Request Pair UInt64) :=
  [.propose 21 [] true [.met, .met, .unknown], .propose 21 [] true [.met, .met],
    .propose 22 [] true [.met, .met, .unknown], .observe 22 .issued,
    .propose 61 [] true [.unknown, .unknown], .propose 41 [] true [.unknown, .unknown],
    .propose 51 [] true [.unknown, .unknown], .propose 31 [] true [.inconsistent, .met],
    .propose 71 [] true [.inconsistent, .met], .reconcile 21 [.met, .unknown],
    .reconcile 21 [.met, .met], .propose 23 [] true [.met, .met], .reconcile 22 [.met, .met],
    .propose 23 [] true [.met, .met], .propose 31 [] true [.inconsistent, .met, .unknown]]

/-- Unendorsed unknown, granted, unendorsed unknown, recorded, unendorsed unknown three times,
unendorsed inconsistent twice, unendorsed unknown, reconciled, outstanding, reconciled, granted,
and unendorsed inconsistent. -/
def codesS : List UInt64 := [14, 2, 14, 1, 14, 14, 14, 15, 15, 14, 3, 7, 3, 2, 15]

/-- The host's state before the step of index `n`. -/
abbrev before (n : Nat) : HostState (Report UInt64 Nat Nat) := Sources.run bindE (steps.take n)

abbrev reports (n : Nat) : List (Report UInt64 Nat Nat) := reportsOf (before n).seen

/-- The host's requests carry the checks of `requestsS`, and the specification and the word calls
reply to its history with `codesS`. -/
theorem example_replies :
    (Sources.run bindE steps).requests = requestsS ∧
      (specReplies bindE ((Sources.run bindE steps).history bindE)).map Reply.code = codesS ∧
      Storage.replies bindE ((Sources.run bindE steps).history bindE) = codesS := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [storage_replies]
  decide +kernel

/-- The checker's findings at the requests: the silent observer's finding is unknown when it is
mandatory and absent when it is optional; reports of another visit, operation, or period leave the
grant keys of 61, 41, and 51 without a report; the same-key disagreement makes 31's aggregate
inconsistent, and with ramp control also designated, its unknown finding appears beside it; the
explicit unknown makes 71's aggregate inconsistent, where silence would leave it met; the
stale-period report leaves the authority's finding of 21's release unknown while the aggregate is
met, and the authority's current report meets it; and the repeated report of 22's release changes
no check. -/
theorem example_findings :
    sourceChecks (needs (grantKey 21) [7, 9]) (reports 1) = [.met, .met, .unknown] ∧
    sourceChecks (needs (grantKey 21) [7]) (reports 2) = [.met, .met] ∧
    ⟨7, grantKey 62, .met⟩ ∈ reports 7 ∧
    sourceChecks (needs (grantKey 61) [7]) (reports 7) = [.unknown, .unknown] ∧
    ⟨7, ⟨41, .release, 1, 1⟩, .met⟩ ∈ reports 9 ∧
    sourceChecks (needs (grantKey 41) [7]) (reports 9) = [.unknown, .unknown] ∧
    ⟨7, ⟨51, .grant, 1, 0⟩, .met⟩ ∈ reports 11 ∧
    sourceChecks (needs (grantKey 51) [7]) (reports 11) = [.unknown, .unknown] ∧
    sourceChecks (needs (grantKey 31) [7]) (reports 14) = [.inconsistent, .met] ∧
    sourceChecks (needs (grantKey 31) [7, 3]) (reports 29) = [.inconsistent, .met, .unknown] ∧
    sourceChecks (needs (grantKey 71) [7]) (reports 17) = [.inconsistent, .met] ∧
    sourceChecks (needs (grantKey 71) [7]) (reports 16) = [.met, .met] ∧
    ⟨5, releaseKey 21 1, .met⟩ ∈ reports 20 ∧
    sourceChecks (needs (releaseKey 21 2) [5]) (reports 20) = [.met, .unknown] ∧
    sourceChecks (needs (releaseKey 21 2) [5]) (reports 22) = [.met, .met] ∧
    reports 27 = reports 26 ++ [⟨5, releaseKey 22 2, .met⟩] ∧
    ⟨5, releaseKey 22 2, .met⟩ ∈ reports 26 ∧
    sourceChecks (needs (releaseKey 22 2) [5]) (reports 27) =
      sourceChecks (needs (releaseKey 22 2) [5]) (reports 26) := by
  decide +kernel

/-- The host state after the steps before index `n` and then the console steps `extra`. -/
abbrev after (n : Nat) (extra : List (Console Nat Nat)) : HostState (Report UInt64 Nat Nat) :=
  Sources.run bindE (steps.take n ++ extra)

/-- Each refusal of a single case is caused by that case.  The proposal of 21 with the observer
optional is granted on the state of the refused one.  The proposals of 61, 41, and 51 are granted
after one more report of the tower with the visit's own grant key, which adds no request, so the
ledger history and the tables are those of the refused proposal's state.  The proposals of 31
and 71 are granted on the state before the disagreeing or unknown report, whose requests are those
of the refused proposal's state, since a report adds none, so that its ledger history and, by
`host_invariant`, its tables are those of that state too.  21's release with the tower designated
in place of the silent authority is reconciled on the state of the refused one.  The proposal of
22 is no such case: A is held and the observer is silent. -/
theorem example_isolation :
    ((before 1).tables.call bindE
        (proposeInput bindE (before 1) 21 [] true (needs (grantKey 21) [7]))).2 = 2 ∧
    ((before 1).tables.call bindE
        (proposeInput bindE (before 1) 21 [] true (needs (grantKey 21) [7, 9]))).2 = 14 ∧
    (after 7 [report 7 (grantKey 61) .met]).requests = (before 7).requests ∧
    (after 9 [report 7 (grantKey 41) .met]).requests = (before 9).requests ∧
    (after 11 [report 7 (grantKey 51) .met]).requests = (before 11).requests ∧
    ((after 7 [report 7 (grantKey 61) .met]).tables.call bindE
        (proposeInput bindE (after 7 [report 7 (grantKey 61) .met]) 61 [] true
          (needs (grantKey 61) [7]))).2 = 2 ∧
    ((after 9 [report 7 (grantKey 41) .met]).tables.call bindE
        (proposeInput bindE (after 9 [report 7 (grantKey 41) .met]) 41 [] true
          (needs (grantKey 41) [7]))).2 = 2 ∧
    ((after 11 [report 7 (grantKey 51) .met]).tables.call bindE
        (proposeInput bindE (after 11 [report 7 (grantKey 51) .met]) 51 [] true
          (needs (grantKey 51) [7]))).2 = 2 ∧
    (before 13).requests = (before 14).requests ∧
    ((before 13).tables.call bindE
        (proposeInput bindE (before 13) 31 [] true (needs (grantKey 31) [7]))).2 = 2 ∧
    (before 16).requests = (before 17).requests ∧
    ((before 16).tables.call bindE
        (proposeInput bindE (before 16) 71 [] true (needs (grantKey 71) [7]))).2 = 2 ∧
    ((before 20).tables.call bindE
        (reconcileInput bindE (before 20) 21 (needs (releaseKey 21 2) [7]))).2 = 3 ∧
    ((before 20).tables.call bindE
        (reconcileInput bindE (before 20) 21 (needs (releaseKey 21 2) [5]))).2 = 14 := by
  decide +kernel

/-- The actual WebAssembly calls of the run follow `Steps` from empty tables, and `sourcesSeries`
gives the criteria of its decisions.  On the state before step 1, `SourcesMet` holds with the
observer optional and fails with it mandatory while every ledger condition of 21's grant holds.
On the state before step 20, `SourcesMet` fails for 21's release with the authority mandatory
while 21's grant is outstanding, and before step 22 it holds.  22's release meets its inventory
while 22 is outstanding, and 23's grant meets its inventory with the ledger's conditions.  Each
`SourcesMet` fact comes from `endorsed_iff` and the checker, or from the series and a reply of the
word calls. -/
theorem example_series (env : HostEnv Unit) (store : Store Unit) :
    Steps compiled.module env store bindE Storage.empty []
        ((Sources.run bindE steps).history bindE) ∧
      (SourcesMet (needs (grantKey 21) [7]) (reports 1) ∧
        ¬ SourcesMet (needs (grantKey 21) [7, 9]) (reports 1) ∧
        ¬ Used (labels bindE ((before 1).history bindE)) 21 ∧
        ¬ Active bindE (labels bindE ((before 1).history bindE)) runwayA ∧
        ∀ j, (bindE j).runway = runwayA → ¬ Open (labels bindE ((before 1).history bindE)) j) ∧
      (¬ SourcesMet (needs (releaseKey 21 2) [5]) (reports 20) ∧
        Outstanding (labels bindE ((before 20).history bindE)) 21) ∧
      SourcesMet (needs (releaseKey 21 2) [5]) (reports 22) ∧
      (SourcesMet (needs (releaseKey 22 2) [5]) (reports 27) ∧
        Outstanding (labels bindE ((before 27).history bindE)) 22) ∧
      (SourcesMet (needs (grantKey 23) [7]) (reports 28) ∧
        ¬ Used (labels bindE ((before 28).history bindE)) 23 ∧
        ¬ Active bindE (labels bindE ((before 28).history bindE)) runwayA ∧
        ∀ j, (bindE j).runway = runwayA → ¬ Open (labels bindE ((before 28).history bindE)) j) := by
  have s := sourcesSeries Nat Nat env store bindE
  refine ⟨(s steps).1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, u, -, a, o⟩ :=
      ((s (steps.take 1)).2.2.2.2.1 21 [] true (needs (grantKey 21) [7])).mp (by decide +kernel)
    refine ⟨e, ?_, u, a, o⟩
    rw [← endorsed_iff]
    decide +kernel
  · refine ⟨by rw [← endorsed_iff]; decide +kernel, ?_⟩
    exact (((s (steps.take 20)).2.2.2.2.2 21 (needs (releaseKey 21 2) [7])).mp
      (by decide +kernel)).2
  · rw [← endorsed_iff]
    decide +kernel
  · exact ((s (steps.take 27)).2.2.2.2.2 22 (needs (releaseKey 22 2) [5])).mp (by decide +kernel)
  · obtain ⟨e, u, -, a, o⟩ :=
      ((s (steps.take 28)).2.2.2.2.1 23 [] true (needs (grantKey 23) [7])).mp (by decide +kernel)
    exact ⟨e, u, a, o⟩

end Demos.ATC.Sources.Cases
