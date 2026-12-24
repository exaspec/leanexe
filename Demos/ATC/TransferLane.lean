module

public import Demos.ATC.TransferLaneSpec
public import Demos.ATC.ApronExport
public import Demos.ATC.LaneExport

@[expose] public section

/-! The transfer on machine words.  The host keeps the apron board words of
`Demos/ATC/ApronWords.lean` and the lane state words of `Demos/ATC/LaneWords.lean`.  An area
observation goes to the apron host procedure (`WordBoard.apply`), and an event of the segment
other than a proposal to the lane's `event` call.  For a proposal, the host computes each queued
movement's clearance word from the words of its party: its status, its cell on the ramp, and the
findings words that the apron `proposal` call returns for its entries onto the ramp and onto the
movement area (`clearanceWord`); it replaces the clearance word of the movement's request words
(`entryWords`), makes the lane's pick calls over the queue in its order, and makes the lane's
`grant` call with their final choice.  No call of either module changes the other module's words.
-/

namespace Demos.ATC.TransferLane

/-- The words of a party show it ready for a transfer: it is on the ramp, its entry onto the ramp
is not unresolved, the findings of its entry onto the ramp and onto the movement area are clean,
and it is not on the movement area. -/
def readyWord (s : Apron.StatusWords) (ramp : Apron.CellWords)
    (atRamp atMovement : Apron.FindingsWords) : Bool :=
  s.present.ramp == 1 && ramp.unresolved == 0 && Apron.cleanWord atRamp == 1 &&
    s.present.movement == 0 && Apron.cleanWord atMovement == 1

/-- The clearance word of a movement from the words of its party: 2 (entry) when the words show
the party ready, and 0 (none) otherwise. -/
def clearanceWord (s : Apron.StatusWords) (ramp : Apron.CellWords)
    (atRamp atMovement : Apron.FindingsWords) : UInt64 :=
  if readyWord s ramp atRamp atMovement then 2 else 0

/-- The request words `x` with the clearance word `w` in place of the host's. -/
def entryWords (x : Lane.RequestWords) (w : UInt64) : Lane.RequestWords := { x with clearance := w }

/-- The host's words: the apron board words and the lane state words. -/
structure Words where
  board : Apron.WordBoard
  lane : Lane.StateWords

/-- The words before any event: the empty board and the segment entering service. -/
def Words.empty : Words := ⟨Apron.WordBoard.empty, Lane.neutralState⟩

/-- The request words of `m` on the board words `b`. -/
def requestWords (A : Apron.AirportWords) (b : Apron.WordBoard) (m : Movement) :
    Lane.RequestWords :=
  entryWords m.request.words (clearanceWord (b.status m.party) (b.cell m.party .ramp)
    (b.findings A m.party .ramp) (b.findings A m.party .movement))

/-- The final choice of a proposal: the pick calls over the queue's request words. -/
def choiceWords (A : Apron.AirportWords) (b : Apron.WordBoard) (c : Lane.Clock)
    (q : List Movement) : Lane.ChoiceWords :=
  (Lane.picks c Lane.neutralChoice (q.map (requestWords A b))).1

/-- The grant call of a proposal: the next lane state words and the reply. -/
def proposeWords (A : Apron.AirportWords) (w : Words) (c : Lane.Clock) (q : List Movement) :
    Lane.StateWords × UInt64 :=
  Lane.grant w.lane (choiceWords A w.board c q)

/-- The host's words after one event. -/
def step (a : Apron.Airport) (w : Words) : Event → Words
  | .area f => { w with board := w.board.apply (Apron.encodeAirport a) (Apron.encodeAct f.act) }
  | .close => { w with lane := (Lane.event w.lane ⟨0, 0, 0⟩).1 }
  | .reopen => { w with lane := (Lane.event w.lane ⟨1, 0, 0⟩).1 }
  | .exit i s => { w with lane := (Lane.event w.lane ⟨2, i, Lane.endWord s⟩).1 }
  | .sight => { w with lane := (Lane.event w.lane ⟨3, 0, 0⟩).1 }
  | .clear => { w with lane := (Lane.event w.lane ⟨4, 0, 0⟩).1 }
  | .propose c q => { w with lane := (proposeWords (Apron.encodeAirport a) w c q).1 }

/-- The host's words after a history, newest first. -/
def run (a : Apron.Airport) : List Event → Words
  | [] => Words.empty
  | e :: h => step a (run a h) e

end Demos.ATC.TransferLane
