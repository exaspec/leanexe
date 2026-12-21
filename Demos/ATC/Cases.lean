module

public import Demos.ATC.Evidence
public import Demos.ATC.Words
public import Demos.ATC.Stream
public import Demos.ATC.AuthorityProof
public import Demos.ATC.Recovery
public import Demos.ATC.Shared
public import Demos.ATC.SharedHost
public import Demos.ATC.RoutingCases
public import Demos.ATC.Itinerary
public meta import Demos.ATC.Evidence
public meta import Demos.ATC.Words

@[expose] public section

/-! A reduced JFK-inspired scenario and synthetic adversarial cases.
Keys are local to this fixture. There is no operational airport database. -/

namespace Demos.ATC.Cases

def r4L : Runway := ⟨⟨1⟩, ⟨1⟩⟩
def r4R : Runway := ⟨⟨1⟩, ⟨2⟩⟩
def hotel : Point := ⟨r4L, ⟨1⟩⟩
def golf : Point := ⟨r4L, ⟨2⟩⟩
def dal550 : Departure := ⟨r4L, ⟨550⟩, ⟨1⟩⟩
def swiss : Departure := ⟨r4L, ⟨17⟩, ⟨2⟩⟩
def dal29 : Crossing := ⟨hotel, ⟨29⟩, ⟨1⟩⟩
def plan : Plan := ⟨dal29, ⟨2⟩, swiss⟩
def fixture : Airport := ⟨⟨1⟩, [plan.assignment, ⟨golf, ⟨2⟩, ⟨1⟩⟩]⟩

def approval : Input := .observe (.verbalCross plan)
def wrong : Input := .observe (.passed dal550 hotel)
def right : Input := .observe (.passed swiss hotel)
def request : Input := .propose (.cross dal29 false)
def hold : Input := .observe (.holdShort dal29.aircraft r4L)
def reply : Input := .observe (.readback dal29.aircraft r4L)
def done : Input := .observe (.clear dal29)
def report : Input := .propose .reportComplete
def next : Departure := ⟨r4L, ⟨81⟩, ⟨3⟩⟩
def slot : Input := .propose (.reserveDeparture next)

/-- Chronological inputs and replies. Observations do not generate a reply. -/
def answers (a : Airport) (p : Plan) (s : State) : List Input → List Decision
  | [] => []
  | i :: rest =>
    let (s', result) := step a p s i
    result.toList ++ answers a p s' rest

def test (inputs : List Input) : List Decision := answers fixture plan initial inputs

/-- One historical ambiguity followed by a hypothetical corrected sequence. -/
def scenario : List Input :=
  [approval, wrong, request, right, request, slot, done, slot, report, slot]

theorem scenario_answers :
    test scenario = [.missingPassage, .accept, .crossingOutstanding,
      .crossingOutstanding, .accept, .accept] := by decide +kernel

#guard test [right, request] == [.missingApproval]
#guard test [approval, right, .observe .withdraw, request] == [.missingApproval]
#guard test [approval, right, .observe (.verbalCross {plan with behind := dal550}),
  request] == [.missingApproval]
#guard test [approval, .observe (.passed swiss golf), request] == [.missingPassage]
#guard test [approval, .observe (.passed {swiss with operation := ⟨1⟩} hotel),
  request] == [.missingPassage]
#guard test [approval, .observe (.observedTurn swiss), request] == [.missingPassage]
#guard test [approval, right, .propose (.cross {dal29 with point := golf} false),
  .propose (.cross dal29 true), request] == [.wrongMovement, .conditionalInstruction, .accept]
#guard test [approval, right, hold, .observe (.readback ⟨81⟩ r4L), request,
  .observe (.readback dal29.aircraft r4R), request, reply, hold, request, reply,
  request] == [.readbackDue, .readbackDue, .readbackDue, .accept]
#guard test [approval, right, .observe .gap, approval, right, request, slot] ==
  [.evidenceGap, .evidenceGap]
#guard test [approval, right, done, report, request, report, slot] ==
  [.noCrossing, .accept, .missingCompletion, .crossingOutstanding]
#guard test [approval, right, request, .observe .withdraw, slot, done, report, report,
  request, slot, slot] == [.accept, .crossingOutstanding, .accept, .alreadyReported,
    .alreadyIssued, .accept, .reserved]
#guard test [approval, right, slot, request] == [.accept, .reserved]
#guard test [.propose (.reserveDeparture swiss)] == [.outsideProfile]
#guard answers {fixture with active := []} plan initial [approval, right, request] ==
  [.outsideProfile]
#guard answers {fixture with name := ⟨2⟩} plan initial [approval, right, request] ==
  [.outsideProfile]

/-- Synthetic station data. Lower bound is 1000 - 5 + 2 * 50 - 95 = 1000 ft. -/
def sample : Sample := ⟨swiss, hotel, 1000, 5, 95, 1000, 2, 3, 50⟩

def fromSample (s : Sample) : List Decision :=
  test (([.input approval, .sample s, .input request] : List Reading).filterMap adapt)

#guard fromSample sample == [.missingPassage]
#guard fromSample {sample with stationFt := 1000 + 1 / 10} == [.accept]
#guard fromSample {sample with stationFt := 1001, errorFt := 6} == [.missingPassage]
#guard fromSample {sample with ageMinSec := 4} == [.evidenceGap]
#guard fromSample {sample with speedFloorFtSec := -1} == [.evidenceGap]
#guard fromSample {sample with stationFt := 1500, departure := dal550} == [.missingPassage]
#guard adapt (.input right) matches some (.observe .gap)

/-- Synthetic operation pair. All times are seconds on a common clock. -/
def pair : Wake.Pair :=
  ⟨swiss, next, .A, .B, true, true, ⟨99, 101⟩, ⟨280, 282⟩⟩

#guard Wake.assess pair == .holdUntil 281
#guard Wake.assess {pair with now := ⟨281, 282⟩} == .intervalMet
#guard Wake.assess {pair with leadClass := .B, now := ⟨220, 220⟩} == .holdUntil 221
#guard Wake.assess {pair with leadClass := .D, now := ⟨221, 221⟩} == .intervalMet
#guard Wake.assess {pair with leadClass := .C, followingClass := .D} == .refer
#guard Wake.assess {pair with leadClass := .C, followingClass := .E} == .intervalMet
#guard Wake.assess {pair with leadClass := .E, followingClass := .I} == .intervalMet
#guard Wake.assess {pair with timeMethod := false} == .refer
#guard Wake.assess {pair with sameDirectionFullLength := false} == .refer
#guard Wake.assess {pair with following := {next with runway := r4R}} == .refer
#guard Wake.assess {pair with rollStart := ⟨101, 100⟩} == .refer
#guard Wake.assess {pair with now := ⟨100, 102⟩} == .refer

def endOfClock : UInt64 := 18446744073709551615

def met (start now : UInt64) : Bool :=
  Words.wakeMet true true true true true .A .B start start now now

#guard met (endOfClock - 180) endOfClock
#guard !met (endOfClock - 179) endOfClock
#guard !met (endOfClock - 1) 1
#guard !Words.wakeMet true true true true true .F .I 0 0 endOfClock endOfClock
/-- The words of the synthetic pair: leader A or D, follower B, roll start in [99, 101].
The answer is 1 at the latest start plus 180 or 120 seconds and 0 one second earlier. -/
theorem wake_threshold :
    Words.wake 1 1 1 1 1 0 1 99 101 281 282 = 1 ∧ Words.wake 1 1 1 1 1 0 1 99 101 280 282 = 0 ∧
    Words.wake 1 1 1 1 1 3 1 99 101 221 222 = 1 ∧
    Words.wake 1 1 1 1 1 3 1 99 101 220 222 = 0 := by
  decide +kernel

#guard Words.wake 2 1 1 1 1 0 1 99 101 281 282 == 0
#guard Words.wake 1 1 1 1 1 9 1 99 101 281 282 == 0
#guard Words.wake 1 1 1 1 1 0 9 99 101 281 282 == 0
#guard Words.wake 1 1 1 1 1 2 3 0 0 endOfClock endOfClock == 0
#guard Words.wake 1 1 1 1 1 0 1 (endOfClock - 180) (endOfClock - 180) endOfClock endOfClock == 1
#guard Words.wake 1 1 1 1 1 0 1 (endOfClock - 999) (endOfClock - 999) 100 100 == 0
#guard Words.crossingMet true false true false true true false false false
#guard !Words.crossingMet true true true false true true false false false
#guard Words.crossing 1 0 1 0 1 1 0 0 0 == 1
#guard Words.crossing 1 0 1 0 1 1 0 0 2 == 0
#guard Words.crossing 3 0 1 0 1 1 0 0 0 == 0
#guard Words.crossing 1 0 1 0 1 1 0 0 (2 ^ 63) == 0

end Demos.ATC.Cases
