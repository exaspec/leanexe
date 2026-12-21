module

public import Demos.ATC.IssuedUncertain

@[expose] public section

/-! Kernel tests of issued movements on an abstract airport.  Local 1 and Local 2 are
abstract positions.  Strip 1 and strip 2 are distinct physical runways.  Each test states
the expected answer twice: once for the specification's predicate on the evidence,
decided through its list splits, and once for the joint program. -/

namespace Demos.ATC.Issued.Cases

def local1 : Position := ⟨1⟩
def local2 : Position := ⟨2⟩
def strip1 : Runway := ⟨⟨1⟩, ⟨1⟩⟩
def strip2 : Runway := ⟨⟨1⟩, ⟨2⟩⟩

/-- Local 1 issues a crossing of strip 1 at its first point. -/
def crossing1 : Crossing := ⟨⟨strip1, ⟨1⟩⟩, ⟨10⟩, local1⟩
/-- Local 2 issues a crossing of strip 1 at its second point. -/
def crossing2 : Crossing := ⟨⟨strip1, ⟨2⟩⟩, ⟨20⟩, local2⟩
/-- Local 1 issues a crossing of strip 2. -/
def crossing3 : Crossing := ⟨⟨strip2, ⟨1⟩⟩, ⟨20⟩, local1⟩

def lead1 : Departure := ⟨strip1, ⟨30⟩, ⟨1⟩⟩
def lead2 : Departure := ⟨strip2, ⟨31⟩, ⟨2⟩⟩
def plan1 : Plan := ⟨crossing1, local2, lead1⟩
def plan2 : Plan := ⟨crossing3, local2, lead2⟩
def airport : Airport := ⟨⟨1⟩, [plan1.assignment, plan2.assignment]⟩

/-- Episodes 0 to 2 use strip 1 and episode 3 uses strip 2. -/
def setup : Authority.Setup Nat := ⟨airport, fun e => if e = 3 then plan2 else plan1⟩

def visit1 : Visit Nat := ⟨1, crossing1⟩
def visit2 : Visit Nat := ⟨2, crossing2⟩
def visit3 : Visit Nat := ⟨3, crossing3⟩
/-- A later visit by the same aircraft to the same point. -/
def visit4 : Visit Nat := ⟨4, crossing1⟩

def propose : Authority.Request Nat := ⟨0, .propose (.cross crossing1 false)⟩
def reserve : Authority.Request Nat := ⟨1, .propose (.reserveDeparture ⟨strip1, ⟨40⟩, ⟨5⟩⟩)⟩
def reserveAgain : Authority.Request Nat :=
  ⟨2, .propose (.reserveDeparture ⟨strip1, ⟨41⟩, ⟨6⟩⟩)⟩
def reserve2 : Authority.Request Nat := ⟨3, .propose (.reserveDeparture ⟨strip2, ⟨42⟩, ⟨7⟩⟩)⟩

abbrev Stream := List (Input Nat Nat)

def ev (v : Visit Nat) (f : Fact) : Input Nat Nat := .evidence ⟨v, f⟩

/-- The answer to each request at its place in the stream. -/
def replies (s : Joint Nat Nat) : Stream → List Reply
  | [] => []
  | .request q :: rest => answer setup s q :: replies (advance setup s (.request q)) rest
  | .evidence e :: rest => replies (advance setup s (.evidence e)) rest

def test (xs : Stream) : List Reply := replies start xs

abbrev held (xs : Stream) (r : Runway) : Prop := Occupied (events xs) r

def rejectedWithout : Stream :=
  [.request propose, ev visit1 .proposed, ev visit1 .withheld, ev visit1 .withdrawn]
def rejectedWith : Stream := rejectedWithout ++ [ev visit1 .issued]

theorem rejected_crossing :
    test (rejectedWithout ++ [.request reserve]) = [.refused .missingApproval, .ok] ∧
      ¬ held rejectedWithout strip1 ∧
      test (rejectedWith ++ [.request reserve]) = [.refused .missingApproval, .outstanding] ∧
      held rejectedWith strip1 := by
  decide +kernel

theorem entry_without_clearance :
    test [ev visit1 .entered, .request reserve] = [.outstanding] ∧
      held [ev visit1 .entered] strip1 := by
  decide +kernel

def regular : Stream := [ev visit1 .issued, ev visit1 .clear, ev visit1 .completionReport]

theorem regular_report :
    test (regular ++ [.request reserve]) = [.ok] ∧ ¬ held regular strip1 ∧
      test [ev visit1 .issued, ev visit1 .clear, .request reserve] = [.outstanding] ∧
      test [ev visit1 .issued, ev visit1 .completionReport, ev visit1 .clear, .request reserve] =
        [.outstanding] ∧
      held [ev visit1 .issued, ev visit1 .completionReport, ev visit1 .clear] strip1 ∧
      test [ev visit1 .clear, ev visit1 .issued, ev visit1 .completionReport, .request reserve] =
        [.outstanding] ∧
      test [ev visit1 .issued, ev visit1 .clear, ev visit1 .stopReport, .request reserve] =
        [.outstanding] := by
  decide +kernel

def cancelled : Stream :=
  [ev visit1 .issued, ev visit1 .cancel, ev visit1 .acknowledge, ev visit1 .stopShort,
    ev visit1 .stopReport]

theorem cancellation :
    test (cancelled ++ [.request reserve]) = [.ok] ∧ ¬ held cancelled strip1 ∧
      test [ev visit1 .issued, ev visit1 .cancel, ev visit1 .stopShort, ev visit1 .stopReport,
        .request reserve] = [.outstanding] ∧
      test [ev visit1 .issued, ev visit1 .cancel, ev visit1 .stopShort, ev visit1 .acknowledge,
        ev visit1 .stopReport, .request reserve] = [.outstanding] ∧
      test [ev visit1 .issued, ev visit1 .cancel, ev visit1 .acknowledge, ev visit1 .stopShort,
        ev visit1 .completionReport, .request reserve] = [.outstanding] ∧
      test [ev visit1 .cancel, ev visit1 .issued, ev visit1 .acknowledge, ev visit1 .stopShort,
        ev visit1 .stopReport, .request reserve] = [.outstanding] ∧
      test [ev visit1 .issued, ev visit1 .acknowledge, ev visit1 .stopShort,
        ev visit1 .stopReport, .request reserve] = [.outstanding] := by
  decide +kernel

def interrupted : Stream :=
  [ev visit1 .issued, ev visit1 .cancel, ev visit1 .acknowledge, ev visit1 .entered,
    ev visit1 .stopShort, ev visit1 .stopReport]

theorem entry_during_cancellation :
    test (interrupted ++ [.request reserve, ev visit1 .clear, ev visit1 .completionReport,
      .request reserve]) = [.outstanding, .ok] ∧
      held interrupted strip1 ∧
      ¬ held (interrupted ++ [ev visit1 .clear, ev visit1 .completionReport]) strip1 ∧
      test (interrupted ++ [ev visit1 .issued, ev visit1 .cancel, ev visit1 .acknowledge,
        ev visit1 .stopShort, ev visit1 .stopReport, .request reserve]) = [.outstanding] := by
  decide +kernel

def overlapping : Stream := [ev visit1 .issued, ev visit2 .issued]

theorem two_instructions :
    test (overlapping ++ [.request reserve, ev visit1 .clear, ev visit1 .completionReport,
      .request reserve, ev visit2 .cancel, ev visit2 .acknowledge, ev visit2 .stopShort,
      ev visit2 .stopReport, .request reserve]) = [.outstanding, .outstanding, .ok] ∧
      Open (events overlapping) visit1 ∧ Open (events overlapping) visit2 ∧
      test (overlapping ++ [.request propose]) = [.refused .missingApproval] := by
  decide +kernel

def approved : Stream :=
  [.request ⟨0, .observe (.verbalCross plan1)⟩,
    .request ⟨0, .observe (.passed lead1 crossing1.point)⟩]

/-- An endorsable crossing by Local 1 waits for Local 2's movement at another point of the
same strip, and an issue of its own movement before endorsement also holds it.  After the
endorsement, the authority's owner of the strip refuses another episode's reservation. -/
theorem crossing_through_guard :
    test (approved ++ [.request propose]) = [.ok, .ok, .ok] ∧
      test (approved ++ [ev visit2 .issued, .request propose, ev visit2 .clear,
        ev visit2 .completionReport, .request propose]) = [.ok, .ok, .outstanding, .ok] ∧
      test (approved ++ [ev visit1 .issued, .request propose]) = [.ok, .ok, .outstanding] ∧
      test (approved ++ [.request propose, ev visit1 .issued, .request reserve]) =
        [.ok, .ok, .ok, .conflict] ∧
      test (approved ++ [ev visit3 .issued, .request propose]) = [.ok, .ok, .ok] := by
  decide +kernel

/-- The authority's completion report releases its owner, and the strip stays held until
the evidence resolves the issued visit. -/
theorem separate_releases :
    test (approved ++ [.request propose, ev visit1 .issued,
      .request ⟨0, .observe (.clear crossing1)⟩, .request ⟨0, .propose .reportComplete⟩,
      .request reserve, ev visit1 .clear, ev visit1 .completionReport, .request reserve]) =
      [.ok, .ok, .ok, .ok, .ok, .outstanding, .ok] := by
  decide +kernel

theorem stale_report :
    test (regular ++ [ev visit4 .issued, ev visit1 .clear, ev visit1 .completionReport,
      .request reserve]) = [.outstanding] ∧
      Open (events (regular ++ [ev visit4 .issued, ev visit1 .clear,
        ev visit1 .completionReport])) visit4 ∧
      test (regular ++ [ev visit1 .issued, ev visit1 .completionReport, .request reserve]) =
        [.outstanding] ∧
      test (regular ++ [ev visit1 .issued, ev visit1 .completionReport, ev visit1 .clear,
        .request reserve]) = [.outstanding] := by
  decide +kernel

theorem independent_strip :
    test [ev visit3 .issued, .request reserve, .request reserve2] = [.ok, .outstanding] ∧
      ¬ held [ev visit3 .issued] strip1 ∧ held [ev visit3 .issued] strip2 := by
  decide +kernel

/-- The authority still holds one owner per strip. -/
theorem single_owner :
    test [.request reserve, .request reserveAgain] = [.ok, .conflict] := by
  decide +kernel

def always (_ : List (Event Nat)) : Bool := true

/-- An issue is the only fitting branch that refuses the reservation. -/
theorem uncertain_issue :
    judge setup Authority.empty always [[]] reserve = .endorse ∧
      judge setup Authority.empty always [[], [⟨visit1, .issued⟩]] reserve = .withhold ∧
      judge setup Authority.empty always [] reserve = .inconsistent ∧
      judge setup Authority.empty (fun h => h.isEmpty) [[⟨visit1, .issued⟩]] reserve =
        .inconsistent ∧
      judge setup Authority.empty (fun h => h.isEmpty) [[⟨visit1, .issued⟩], []] reserve =
        .endorse := by
  decide +kernel

/-- A gap about strip 2 leaves a reservation on strip 1 alone. -/
theorem unrelated_gap :
    judge setup Authority.empty always [[], [⟨visit3, .issued⟩]] reserve = .endorse ∧
      judge setup Authority.empty always [[], [⟨visit3, .issued⟩]] reserve2 = .withhold := by
  decide +kernel

end Demos.ATC.Issued.Cases
