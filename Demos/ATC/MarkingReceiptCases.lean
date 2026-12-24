module

public import Demos.ATC.MarkingReceipt
public import Demos.ATC.MarkingCases

@[expose] public section

/-! Kernel cases of the reading at issue and the physical test.  The binding names departure
operation 7 on the runway of airport 1 and strip 4 and crossing point 8, as the plan of
`Demos.ATC.Marking.Cases` does.  The instruction is issued at tick 100, and the entry over the
marking lies between 110 and 120 unless a case states otherwise.  The second argument of each
report item is its receipt tick. -/

namespace Demos.ATC.Marking.Receipt.Cases

open Demos.ATC.Marking.Cases (plan airport passage turn)

def bind : Binding := ⟨7, 1, 4, 8⟩

def entered : Item := .entry ⟨110, 120⟩

/-- A qualifying passage received before the instruction gives a favorable reading, and the
physical test is met for either completeness flag. -/
theorem passage_first :
    issueFinding bind [.report (passage 7 1 4 8 90 95) 96, .issue 100, entered] = some true ∧
    physical bind true [.report (passage 7 1 4 8 90 95) 96, .issue 100, entered] = some .met ∧
    physical bind false [.report (passage 7 1 4 8 90 95) 96, .issue 100, entered] = some .met := by
  decide +kernel

/-- A turn alone before the instruction meets the physical test and gives no favorable reading:
the converse of `favorable_met` fails. -/
theorem turn_alone :
    issueFinding bind [.report (turn 7 1 4 8 90 95) 96, .issue 100, entered] = some false ∧
    physical bind true [.report (turn 7 1 4 8 90 95) 96, .issue 100, entered] = some .met := by
  decide +kernel

/-- A passage that ended before the instruction but was received after it gives no favorable
reading, and the physical test is met once it arrives: the converse fails again.  At the entry,
before the report, the physical test was failed for a complete record and unknown for an
incomplete one, and the reading at issue stays the same through the late report. -/
theorem reported_after :
    issueFinding bind [.issue 100, entered] = some false ∧
    physical bind true [.issue 100, entered] = some .failed ∧
    physical bind false [.issue 100, entered] = some .unknown ∧
    issueFinding bind [.issue 100, entered, .report (passage 7 1 4 8 90 95) 130] = some false ∧
    physical bind true [.issue 100, entered, .report (passage 7 1 4 8 90 95) 130] =
      some .met := by
  decide +kernel

/-- A passage that ended before the instruction and was received between the issue and the entry
gives no favorable reading, and the physical test at the entry is met. -/
theorem received_between :
    issueFinding bind [.issue 100, .report (passage 7 1 4 8 90 95) 105, entered] = some false ∧
    physical bind true [.issue 100, .report (passage 7 1 4 8 90 95) 105, entered] =
      some .met := by
  decide +kernel

/-- Receipt order is the stream's order, also when a report and the issue marker carry the same
tick. -/
theorem equal_ticks :
    issueFinding bind [.report (passage 7 1 4 8 90 95) 100, .issue 100] = some true ∧
    issueFinding bind [.issue 100, .report (passage 7 1 4 8 90 95) 100] = some false := by
  decide +kernel

/-- A passage that may end at the issue tick or later gives no favorable reading, and one that
surely ends before it does.  At the entry, a passage at the entry's exact time leaves the physical
test unknown. -/
theorem tie :
    issueFinding bind [.report (passage 7 1 4 8 100 100) 100, .issue 100] = some false ∧
    issueFinding bind [.report (passage 7 1 4 8 99 100) 100, .issue 100] = some false ∧
    issueFinding bind [.report (passage 7 1 4 8 95 105) 99, .issue 100] = some false ∧
    issueFinding bind [.report (passage 7 1 4 8 99 99) 100, .issue 100] = some true ∧
    physical bind true [.issue 100, .report (passage 7 1 4 8 110 110) 110, .entry ⟨110, 110⟩] =
      some .unknown := by
  decide +kernel

/-- Passages of another operation, airport, strip, or point, and a turn of the departure, give no
favorable reading, alone or together, and a qualifying passage among them does. -/
theorem unrelated :
    issueFinding bind [.report (passage 9 1 4 8 90 95) 96, .issue 100] = some false ∧
    issueFinding bind [.report (passage 7 2 4 8 90 95) 96, .issue 100] = some false ∧
    issueFinding bind [.report (passage 7 1 5 8 90 95) 96, .issue 100] = some false ∧
    issueFinding bind [.report (passage 7 1 4 9 90 95) 96, .issue 100] = some false ∧
    issueFinding bind [.report (turn 7 1 4 8 90 95) 96, .report (passage 9 1 4 8 90 95) 96,
      .report (passage 7 1 4 9 90 95) 97, .issue 100] = some false ∧
    issueFinding bind [.report (turn 7 1 4 8 90 95) 96, .report (passage 9 1 4 8 90 95) 96,
      .report (passage 7 1 4 8 90 95) 97, .issue 100] = some true := by
  decide +kernel

/-- A passage after the instruction gives no favorable reading.  Before the entry it meets the
physical test, and overlapping the entry it leaves the physical test unknown. -/
theorem late_passage :
    issueFinding bind [.issue 100, .report (passage 7 1 4 8 105 105) 105, entered] = some false ∧
    physical bind true [.issue 100, .report (passage 7 1 4 8 105 105) 105, entered] =
      some .met ∧
    physical bind true [.issue 100, .report (passage 7 1 4 8 115 118) 118, entered] =
      some .unknown := by
  decide +kernel

/-- An inverted interval received before the instruction blocks a favorable reading: an inverted
qualifying passage alone, or an inverted report, related or not, beside a qualifying passage.  An
inverted interval received after the instruction, or an inverted entry interval, leaves the reading
at issue favorable and makes the physical test inconsistent. -/
theorem inverted :
    issueFinding bind [.report (passage 7 1 4 8 95 90) 96, .issue 100] = some false ∧
    issueFinding bind [.report (passage 7 1 4 8 90 95) 96, .report (passage 7 1 4 8 95 90) 97,
      .issue 100] = some false ∧
    issueFinding bind [.report (passage 7 1 4 8 90 95) 96, .report (turn 9 2 5 3 5 3) 97,
      .issue 100, entered] = some false ∧
    physical bind true [.report (passage 7 1 4 8 90 95) 96, .report (turn 9 2 5 3 5 3) 97,
      .issue 100, entered] = some .inconsistent ∧
    issueFinding bind [.report (passage 7 1 4 8 90 95) 96, .issue 100,
      .report (turn 9 2 5 3 5 3) 101, entered] = some true ∧
    physical bind true [.report (passage 7 1 4 8 90 95) 96, .issue 100,
      .report (turn 9 2 5 3 5 3) 101, entered] = some .inconsistent ∧
    issueFinding bind [.report (passage 7 1 4 8 90 95) 96, .issue 100, .entry ⟨120, 110⟩] =
      some true ∧
    physical bind true [.report (passage 7 1 4 8 90 95) 96, .issue 100, .entry ⟨120, 110⟩] =
      some .inconsistent := by
  decide +kernel

/-- After a favorable reading, an entry that may begin before the issue tick leaves the physical
test unknown, and an entry marker received before the issue marker with an earlier interval
fails it: `favorable_met` needs the entry to begin no earlier than the issue tick. -/
theorem early_entry :
    issueFinding bind [.report (passage 7 1 4 8 90 95) 96, .issue 100, .entry ⟨95, 120⟩] =
      some true ∧
    physical bind true [.report (passage 7 1 4 8 90 95) 96, .issue 100, .entry ⟨95, 120⟩] =
      some .unknown ∧
    issueFinding bind [.entry ⟨50, 60⟩, .report (passage 7 1 4 8 90 95) 96, .issue 100] =
      some true ∧
    physical bind true [.entry ⟨50, 60⟩, .report (passage 7 1 4 8 90 95) 96, .issue 100] =
      some .failed := by
  decide +kernel

/-- Without an issue marker there is no reading at issue, and without an entry marker no physical
answer. -/
theorem markers :
    issueFinding bind [.report (passage 7 1 4 8 90 95) 96, entered] = none ∧
    physical bind true [.report (passage 7 1 4 8 90 95) 96, .issue 100] = none := by
  decide +kernel

theorem matching : Matches (bind.query ⟨100, 100⟩) plan := ⟨rfl, rfl, rfl⟩

/-- The projected history of the reports received before the instruction at tick 100, with the
local position's verbal approval as its newest event. -/
def approved (l : List Report) : History :=
  .observed (.verbalCross plan) :: history plan (bind.query ⟨100, 100⟩) l

/-- With a qualifying passage received before the instruction, the policy allows the crossing on
the approved history, which holds the plan's passage exactly when the projection does, so every
hypothesis of `allows_iff` holds.  With an inverted unrelated report beside the passage, the
approved history of that record also holds the plan's passage exactly when its projection does,
and the policy allows the crossing on it while the reading is not favorable, so `allows_iff`
needs its hypothesis on the received intervals. -/
theorem allows :
    evidence bind 100 [passage 7 1 4 8 90 95] = true ∧
    Policy.Allows airport plan (approved [passage 7 1 4 8 90 95]) (.cross plan.crossing false) ∧
    (Event.observed (.passed plan.behind plan.crossing.point) ∈
        approved [passage 7 1 4 8 90 95] ↔
      Event.observed (.passed plan.behind plan.crossing.point) ∈
        history plan (bind.query ⟨100, 100⟩) [passage 7 1 4 8 90 95]) ∧
    evidence bind 100 [passage 7 1 4 8 90 95, turn 9 2 5 3 5 3] = false ∧
    (Event.observed (.passed plan.behind plan.crossing.point) ∈
        approved [passage 7 1 4 8 90 95, turn 9 2 5 3 5 3] ↔
      Event.observed (.passed plan.behind plan.crossing.point) ∈
        history plan (bind.query ⟨100, 100⟩) [passage 7 1 4 8 90 95, turn 9 2 5 3 5 3]) ∧
    Policy.Allows airport plan (approved [passage 7 1 4 8 90 95, turn 9 2 5 3 5 3])
      (.cross plan.crossing false) := by
  refine ⟨by decide +kernel, (authorize_iff _ _ _ _).mp (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, (authorize_iff _ _ _ _).mp (by decide +kernel)⟩

#print axioms passage_first
#print axioms turn_alone
#print axioms reported_after
#print axioms equal_ticks
#print axioms tie
#print axioms unrelated
#print axioms late_passage
#print axioms inverted
#print axioms received_between
#print axioms early_entry
#print axioms markers
#print axioms allows
#print axioms Demos.ATC.Marking.Receipt.evidence_bounds
#print axioms Demos.ATC.Marking.Receipt.evidence_iff
#print axioms Demos.ATC.Marking.Receipt.evidence_answers
#print axioms Demos.ATC.Marking.Receipt.evidence_incomplete
#print axioms Demos.ATC.Marking.Receipt.incomplete_met
#print axioms Demos.ATC.Marking.Receipt.project_passed
#print axioms Demos.ATC.Marking.Receipt.passed_mem_history
#print axioms Demos.ATC.Marking.Receipt.evidence_history
#print axioms Demos.ATC.Marking.Receipt.grant
#print axioms Demos.ATC.Marking.Receipt.allows_iff
#print axioms Demos.ATC.Marking.Receipt.atIssue_iff
#print axioms Demos.ATC.Marking.Receipt.entryOf_iff
#print axioms Demos.ATC.Marking.Receipt.issueFinding_eq
#print axioms Demos.ATC.Marking.Receipt.atIssue_append
#print axioms Demos.ATC.Marking.Receipt.issue_stable
#print axioms Demos.ATC.Marking.Receipt.atIssue_reports
#print axioms Demos.ATC.Marking.Receipt.physical_iff
#print axioms Demos.ATC.Marking.Receipt.favorable_met

end Demos.ATC.Marking.Receipt.Cases
