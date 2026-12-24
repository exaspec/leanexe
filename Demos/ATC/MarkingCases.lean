module

public import Demos.ATC.Marking

@[expose] public section

/-! Kernel cases of the physical crossing test.  Departure operation 7 uses the runway of airport 1
and strip 4, and the crossing waits at point 8 and enters between 100 and 110.  Each case decides
the reducer's answer with `decide +kernel`, and `Demos.ATC.Marking.classify_iff` makes it the
specification's. -/

namespace Demos.ATC.Marking.Cases

def query : Query := ⟨7, 1, 4, 8, ⟨100, 110⟩⟩

def passage (operation airport strip point lo hi : UInt64) : Report :=
  ⟨.passage, operation, airport, strip, point, ⟨lo, hi⟩⟩

def turn (operation airport strip point lo hi : UInt64) : Report :=
  ⟨.turn, operation, airport, strip, point, ⟨lo, hi⟩⟩

/-- A passage counts only for the designated operation, airport, strip, and point, and a turn
for the designated operation and runway at any point word. -/
theorem identity :
    classify query [passage 7 1 4 8 90 95] true = .met ∧
    classify query [passage 7 1 4 9 90 95] true = .failed ∧
    classify query [passage 9 1 4 8 90 95] true = .failed ∧
    classify query [passage 7 1 5 8 90 95] true = .failed ∧
    classify query [passage 7 2 4 8 90 95] true = .failed ∧
    classify query [turn 7 1 4 9 90 95] true = .met ∧
    classify query [turn 9 1 4 8 90 95] true = .failed ∧
    classify query [turn 7 1 5 8 90 95] true = .failed := by
  decide +kernel

/-- Intervals: before the entry interval is met, overlapping it is unknown, after it is failed
for a complete record.  At the boundary, a report ending at 99 is met, one ending at 100 may tie
with the entry and is unknown, one beginning at 110 may tie and is unknown, and one beginning at
111 is failed. -/
theorem timing :
    classify query [passage 7 1 4 8 95 105] true = .unknown ∧
    classify query [passage 7 1 4 8 99 99] true = .met ∧
    classify query [passage 7 1 4 8 90 100] true = .unknown ∧
    classify query [passage 7 1 4 8 110 120] true = .unknown ∧
    classify query [passage 7 1 4 8 111 120] true = .failed := by
  decide +kernel

/-- Missing information: an incomplete record is unknown unless a matching report is surely
earlier, also with no report and an entry at time 0, where no clock word precedes the entry. -/
theorem missing :
    classify query [] true = .failed ∧ classify query [] false = .unknown ∧
    classify query [passage 7 1 4 8 120 130] false = .unknown ∧
    classify query [passage 7 1 4 8 90 95] false = .met ∧
    classify ⟨7, 1, 4, 8, ⟨0, 0⟩⟩ [] false = .unknown ∧
    classify ⟨7, 1, 4, 8, ⟨0, 0⟩⟩ [turn 7 1 4 8 0 0] true = .unknown := by
  decide +kernel

/-- An inverted interval of the entry or of any report, related or not, makes the record
inconsistent, even beside a report that would meet the condition. -/
theorem reversed :
    classify query [passage 7 1 4 8 95 90] true = .inconsistent ∧
    classify query [passage 9 2 5 3 5 3, passage 7 1 4 8 90 95] true = .inconsistent ∧
    classify ⟨7, 1, 4, 8, ⟨110, 100⟩⟩ [passage 7 1 4 8 90 95] true = .inconsistent ∧
    classify ⟨7, 1, 4, 8, ⟨110, 100⟩⟩ [] false = .inconsistent := by
  decide +kernel

def top : UInt64 := 18446744073709551615

/-- Words at the top of the range compare without wrapping. -/
theorem high_words :
    classify ⟨7, 1, 4, 8, ⟨top - 1, top⟩⟩ [passage 7 1 4 8 (top - 2) (top - 2)] true = .met ∧
    classify ⟨7, 1, 4, 8, ⟨top - 1, top⟩⟩ [passage 7 1 4 8 top top] true = .unknown ∧
    classify ⟨7, 1, 4, 8, ⟨0, top⟩⟩ [passage 7 1 4 8 0 top] true = .unknown ∧
    classify ⟨7, 1, 4, 8, ⟨top, top⟩⟩ [turn 7 1 4 8 top top] true = .unknown ∧
    classify ⟨top, top, top, top, ⟨1, 1⟩⟩ [passage top top top top 0 0] true = .met := by
  decide +kernel

/-- Repeated reports and their order change nothing. -/
theorem repeated :
    classify query [passage 9 1 4 8 90 95, turn 7 1 4 8 120 130, passage 9 1 4 8 90 95] true =
      classify query [turn 7 1 4 8 120 130, passage 9 1 4 8 90 95] true ∧
    classify query [turn 7 1 4 8 120 130, passage 7 1 4 8 90 95, turn 7 1 4 8 120 130] true =
      .met := by
  decide +kernel

/-! The crossing model. -/

def runway : Runway := runwayOf 1 4

/-- The crossing of aircraft 29 at point 8, issued by position 2, behind operation 7 of aircraft
17, with local control at position 1. -/
def plan : Plan := ⟨⟨⟨runway, ⟨8⟩⟩, ⟨29⟩, ⟨2⟩⟩, ⟨1⟩, ⟨runway, ⟨17⟩, ⟨7⟩⟩⟩

def airport : Airport := ⟨⟨1⟩, [plan.assignment]⟩

theorem matching : Matches query plan := ⟨rfl, rfl, rfl⟩

/-- Exact times: a passage at 90 before an entry at 100 meets the condition, and the crossing
model's departure condition holds on the projected history.  A passage at 120 meets neither, and
it fails for a complete record. -/
theorem exact :
    classify ⟨7, 1, 4, 8, ⟨100, 100⟩⟩ [passage 7 1 4 8 90 90, turn 9 1 4 8 50 50] true = .met ∧
    FAA.DepartureCondition plan
      (history plan ⟨7, 1, 4, 8, ⟨100, 100⟩⟩ [passage 7 1 4 8 90 90, turn 9 1 4 8 50 50]) ∧
    classify ⟨7, 1, 4, 8, ⟨100, 100⟩⟩ [passage 7 1 4 8 120 120] true = .failed ∧
    ¬ FAA.DepartureCondition plan (history plan ⟨7, 1, 4, 8, ⟨100, 100⟩⟩ [passage 7 1 4 8 120 120])
    := by
  unfold FAA.DepartureCondition
  decide +kernel

/-- A matching passage between 95 and 105 overlaps the entry: the answer is unknown, and the
departure condition fails on the history surely before the entry and holds on the history
possibly before it. -/
theorem overlap :
    classify query [passage 7 1 4 8 95 105] true = .unknown ∧
    ¬ FAA.DepartureCondition plan (history plan query [passage 7 1 4 8 95 105]) ∧
    FAA.DepartureCondition plan (possibleHistory plan query [passage 7 1 4 8 95 105]) := by
  unfold FAA.DepartureCondition
  decide +kernel

/-- A turn alone, observed at 90 before an entry at 100, meets the physical condition and the
crossing model's departure condition, while the crossing model's instruction checker, which
requires passage, refuses an instruction on that history with a verbal approval as missing
passage. -/
theorem turn_only :
    classify ⟨7, 1, 4, 8, ⟨100, 100⟩⟩ [turn 7 1 4 8 90 90] true = .met ∧
    FAA.DepartureCondition plan (history plan ⟨7, 1, 4, 8, ⟨100, 100⟩⟩ [turn 7 1 4 8 90 90]) ∧
    plan.Valid airport ∧
    check airport plan
      (replay plan (history plan ⟨7, 1, 4, 8, ⟨100, 100⟩⟩ [turn 7 1 4 8 90 90] ++
        [.observed (.verbalCross plan)]))
      (.cross plan.crossing false) = .missingPassage := by
  unfold FAA.DepartureCondition
  decide +kernel

#print axioms identity
#print axioms timing
#print axioms missing
#print axioms reversed
#print axioms high_words
#print axioms repeated
#print axioms exact
#print axioms overlap
#print axioms turn_only
#print axioms Demos.ATC.Marking.classify_iff
#print axioms Demos.ATC.Marking.classify_bounds
#print axioms Demos.ATC.Marking.admissible_iff
#print axioms Demos.ATC.Marking.consistent_witness
#print axioms Demos.ATC.Marking.unknown_witnesses
#print axioms Demos.ATC.Marking.inverted_inconsistent
#print axioms Demos.ATC.Marking.classify_congr
#print axioms Demos.ATC.Marking.met_kept
#print axioms Demos.ATC.Marking.departure_iff
#print axioms Demos.ATC.Marking.possible_iff
#print axioms Demos.ATC.Marking.intervals
#print axioms Demos.ATC.Marking.history_order
#print axioms Demos.ATC.Marking.agree
#print axioms Demos.ATC.Marking.ordered
#print axioms Demos.ATC.Marking.tie
#print axioms Demos.ATC.Marking.no_passage
#print axioms Demos.ATC.Marking.passage_absent

end Demos.ATC.Marking.Cases
