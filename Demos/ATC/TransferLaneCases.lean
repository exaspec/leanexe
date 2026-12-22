module

public import Demos.ATC.TransferLaneProof

@[expose] public section

/-! Cases of the transfer, checked in the kernel on the host's words and carried to the
specification by the theorems of `Demos/ATC/TransferLaneProof.lean`.  The airport is the apron
model's `Demos.ATC.Apron.Cases.field`; the aircraft waits at end `a` of the segment and the tug at
end `b`.  The scenarios list events oldest first. -/

namespace Demos.ATC.TransferLane.Cases

open Demos.ATC.TransferLane

/-- A history, newest first, from events listed oldest first. -/
def after (events : List Event) : List Event := events.reverse

def field : Apron.Airport := Apron.Cases.field

/-- The area observations `fs`, oldest first. -/
def areas (fs : List Apron.Fact) : List Event := fs.map .area

def clock : Lane.Clock := ⟨100, 30⟩

/-- A movement of `p` with identity `i` from the end `s`, with the host's fresh facts of a
determined position, an eligible vehicle, a place in the priority order, and a free far exit, and
a host clearance field of entry, which the transfer replaces. -/
def move (p : Apron.Party) (i : UInt64) (s : Lane.End) : Movement :=
  ⟨p, ⟨i, s, .entry, true, true, true, .free, 95⟩⟩

def plane : Movement := move .aircraft 7 .a
def tug : Movement := move .tug 9 .b

/-- The grant reply and the final choice of a proposal at `c` after `events`. -/
def decideAt (c : Lane.Clock) (events : List Event) (q : List Movement) :
    UInt64 × Lane.ChoiceWords :=
  ((proposeWords (Apron.encodeAirport field) (run field (after events)) c q).2,
    choiceWords (Apron.encodeAirport field) (run field (after events)).board c q)

/-- The grant reply and the final choice of a proposal at `clock` after `events`. -/
def decide (events : List Event) (q : List Movement) : UInt64 × Lane.ChoiceWords :=
  decideAt clock events q

/-- The lane words after `events`. -/
def lane (events : List Event) : Lane.StateWords := (run field (after events)).lane

/-- The apron board words after `events`. -/
def board (events : List Event) : Apron.WordBoard := (run field (after events)).board

/-- The tug on the ramp at end `b`, trained, with radio and a need for the movement area, its
position determined, and no movement instruction. -/
def tugOnRamp : List Event := areas Apron.Cases.tugReady

/-- The aircraft pushed back onto the ramp at end `a` by the tug, which then leaves the areas of
the model, the aircraft's position determined, with the tower's instruction that applies from the
ramp. -/
def planeReady : List Event :=
  areas (Apron.Cases.gate ++ Apron.Cases.pushback ++
    [.locate .aircraft, .grant (Apron.Cases.instruct .aircraft .ramp)])

/-- After the pushback, the tug returns from outside onto the ramp at end `b`, trained, with radio
and a need for the movement area, its position determined, and no movement instruction. -/
def tugBack : List Event :=
  areas (Apron.Cases.local3 .tug .ramp .rampTower ++ [.enter .tug .ramp, .clear .tug .outside,
    .trained .tug true, .radio .tug,
    .grant (Apron.Cases.basic .tug .movement .necessity .airport), .locate .tug])

/-! ## A tug ready on its ramp but without authority for the movement area -/

/-- The tug's host clearance field of entry is replaced by none: its party is on the ramp, not on
the movement area, with its entry onto the ramp resolved and the ramp's evidence, but its entry
onto the movement area lacks the tower's instruction and nothing else, so the proposal grants
nothing (reply 11) and the segment stays free. -/
theorem tug_without_authority :
    ((board (tugOnRamp ++ [.reopen])).status .tug).present = ⟨0, 0, 1, 0, 0⟩ ∧
    ((board (tugOnRamp ++ [.reopen])).cell .tug .ramp).unresolved = 0 ∧
    Apron.cleanWord ((board (tugOnRamp ++ [.reopen])).findings (Apron.encodeAirport field)
      .tug .ramp) = 1 ∧
    (board (tugOnRamp ++ [.reopen])).findings (Apron.encodeAirport field) .tug .movement =
      Apron.encodeFindings (Apron.Cases.only .instruction) ∧
    decide (tugOnRamp ++ [.reopen]) [tug] = (11, ⟨0, 0⟩) ∧
    (lane (tugOnRamp ++ [.reopen, .propose clock [tug]])).holder = 0 := by
  decide +kernel

theorem tug_not_selected : ∀ m, ¬ Selects field (after (tugOnRamp ++ [.reopen])) clock [tug] m :=
  fun m sel => absurd ((granted_iff _ _ _ _).mpr ⟨m, sel⟩) (by decide +kernel)

/-! ## The first eligible movement -/

def ready : List Event := planeReady ++ tugBack ++ [.reopen]

/-- The aircraft's movement with the host's facts as of time 60, older than the clock's limit of
30 at time 100 allows. -/
def stalePlane : Movement := { plane with request := { plane.request with asOf := 60 } }

/-- With the tug first and the aircraft second in the queue, the tug does not qualify and the
aircraft does: the proposal grants the aircraft's movement, and the segment's holder is its
identity at its end.  With facts too old, the aircraft's movement does not qualify either, and
the proposal grants nothing (reply 11). -/
theorem first_eligible :
    decide ready [tug, plane] = (0, ⟨7, 0⟩) ∧
    lane (ready ++ [.propose clock [tug, plane]]) = ⟨0, 7, 0, 0⟩ ∧
    decide ready [tug, stalePlane] = (11, ⟨0, 0⟩) := by
  decide +kernel

theorem plane_selected : Selects field (after ready) clock [tug, plane] plane :=
  (selects_iff _ _ _ _ _ (by unfold Distinct; decide) (by decide)).mp (by decide +kernel)

/-! ## A waiting request evaluated again -/

/-- Both parties ready, the tug with its own instruction, while the segment is still closed. -/
def bothReady : List Event :=
  planeReady ++ tugBack ++ areas [.grant (Apron.Cases.instruct .tug .ramp)]

def waiting : List Event := bothReady ++ [.propose clock [plane, tug]]

/-- A proposal on the closed segment names the aircraft's movement and is refused (reply 1), and
both movements wait.  With the same queue at the next proposal after the reopening, the
aircraft's movement is granted; after a withdrawal of the aircraft's instruction, it no longer
qualifies, and the tug's movement is granted. -/
theorem rechecked :
    decide bothReady [plane, tug] = (1, ⟨7, 0⟩) ∧
    lane waiting = ⟨1, 0, 0, 0⟩ ∧
    decide (waiting ++ [.reopen]) [plane, tug] = (0, ⟨7, 0⟩) ∧
    decide (waiting ++ areas [.revoke .aircraft .movement .instruction] ++ [.reopen])
      [plane, tug] = (0, ⟨9, 1⟩) := by
  decide +kernel

theorem withdrawn_tug_selected :
    Selects field (after (waiting ++ areas [.revoke .aircraft .movement .instruction] ++
      [.reopen])) clock [plane, tug] tug :=
  (selects_iff _ _ _ _ _ (by unfold Distinct; decide) (by decide)).mp (by decide +kernel)

def granted : List Event := ready ++ [.propose clock [tug, plane]]

/-! ## A lost authority and a competing request -/

/-- After the grant, the tower withdraws the aircraft's instruction. -/
def revoked : List Event := granted ++ areas [.revoke .aircraft .movement .instruction]

/-- While the aircraft lacks its instruction, the tug obtains its own. -/
def competing : List Event :=
  revoked ++ areas [.locate .tug, .grant (Apron.Cases.instruct .tug .ramp)]

/-- The tug's proposal is refused, and the aircraft's instruction is restored. -/
def restored : List Event :=
  competing ++ [.propose clock [tug]] ++ areas [.locate .aircraft,
    .grant (Apron.Cases.instruct .aircraft .ramp)]

/-- A claim against the restored instruction that the host has not verified. -/
def contested : List Event := restored ++ areas [.dispute .aircraft .movement .instruction]

/-- The withdrawal leaves the aircraft's entry onto the movement area without its instruction
and the aircraft holding the segment.  The tug's request, ready while the aircraft lacks its
authority, is refused as occupied (reply 3).  The restoration gives the aircraft's entry its
evidence again, and after the contradicting report the entry again lacks its instruction; neither
changes the holder. -/
theorem lost_authority :
    lane revoked = ⟨0, 7, 0, 0⟩ ∧
    (board revoked).findings (Apron.encodeAirport field) .aircraft .movement =
      Apron.encodeFindings (Apron.Cases.only .instruction) ∧
    decide competing [tug] = (3, ⟨9, 1⟩) ∧
    lane restored = ⟨0, 7, 0, 0⟩ ∧
    Apron.cleanWord ((board restored).findings (Apron.encodeAirport field) .aircraft
      .movement) = 1 ∧
    lane contested = ⟨0, 7, 0, 0⟩ ∧
    (board contested).findings (Apron.encodeAirport field) .aircraft .movement =
      Apron.encodeFindings (Apron.Cases.only .instruction) := by
  decide +kernel

/-! ## Exits and a fresh evaluation -/

/-- The host verifies the dispute resolved in favor of the instruction, and the aircraft enters
the segment from the ramp at end `a`. -/
def entered : List Event :=
  contested ++ areas [.resolve .aircraft .movement .instruction, .enter .aircraft .movement,
    .clear .aircraft .ramp]

/-- With the ramp's evidence, the aircraft leaves the segment past its own end `a` onto the ramp,
and with its position determined again and a new instruction, it enters the segment again under
the grant that it still holds. -/
def backed : List Event :=
  entered ++ areas (Apron.Cases.local3 .aircraft .ramp .rampTower) ++ [.exit 7 .a] ++
    areas [.enter .aircraft .ramp, .clear .aircraft .movement, .locate .aircraft,
      .grant (Apron.Cases.instruct .aircraft .ramp), .enter .aircraft .movement,
      .clear .aircraft .ramp]

/-- The ramp's evidence for the aircraft's arrival at end `b`. -/
def arriving : List Event := backed ++ areas (Apron.Cases.local3 .aircraft .ramp .rampTower)

/-- The aircraft leaves the segment past the far end `b` onto the ramp there. -/
def crossed : List Event :=
  arriving ++ [.exit 7 .b] ++ areas [.enter .aircraft .ramp, .clear .aircraft .movement]

/-- A clock at a later time. -/
def later : Lane.Clock := ⟨130, 30⟩

/-- The tug's movement with the host's facts renewed as of time 125. -/
def renewed : Movement := { tug with request := { tug.request with asOf := 125 } }

/-- The aircraft's entries onto the movement area are resolved.  The exit of its movement past its
own end leaves the hold (reply 16), and neither the apron record of its return onto the ramp nor
its clear of the movement area frees the segment.  Its verified exit at the far end frees the
segment (reply 0), and its entry onto the ramp at end `b` is resolved.  The tug's waiting
movement, refused while the aircraft held the segment, is evaluated again at a later proposal: with
the facts of time 95 it no longer qualifies (reply 11), and with the facts renewed it is
granted. -/
theorem exits_and_fresh :
    ((board entered).cell .aircraft .movement).unresolved = 0 ∧
    (Lane.event (lane entered) ⟨2, 7, Lane.endWord .a⟩).2 = 16 ∧
    lane backed = ⟨0, 7, 0, 0⟩ ∧
    ((board backed).cell .aircraft .movement).unresolved = 0 ∧
    (Lane.event (lane arriving) ⟨2, 7, Lane.endWord .b⟩).2 = 0 ∧
    lane crossed = ⟨0, 0, 0, 0⟩ ∧
    ((board crossed).cell .aircraft .ramp).unresolved = 0 ∧
    decideAt later crossed [tug] = (11, ⟨0, 0⟩) ∧
    decideAt later crossed [renewed] = (0, ⟨9, 1⟩) ∧
    lane (crossed ++ [.propose later [renewed]]) = ⟨0, 9, 1, 0⟩ := by
  decide +kernel

theorem renewed_selected : Selects field (after crossed) later [renewed] renewed :=
  (selects_iff _ _ _ _ _ (by unfold Distinct; decide) (by decide)).mp (by decide +kernel)

/-! ## An entry without authority -/

/-- The tug's movement waits, and the proposal of `tug_without_authority` refuses it. -/
def tugWaits : List Event := tugOnRamp ++ [.reopen, .propose clock [tug]]

/-- The tug enters the movement area by the segment without a grant, and the host withdraws its
movement.  The tug returns with the ramp's evidence onto its ramp, where it obtains an
instruction. -/
def intrusion : List Event :=
  tugWaits ++ areas [.enter .tug .movement, .clear .tug .ramp] ++ [.sight] ++
    areas (Apron.Cases.local3 .tug .ramp .rampTower ++ [.enter .tug .ramp,
      .clear .tug .movement, .locate .tug, .grant (Apron.Cases.instruct .tug .ramp)])

/-- The tug's new movement from end `b`. -/
def tugAgain : Movement := move .tug 10 .b

/-- Before the entry, the segment is free without a holder.  The apron history records the tug's
entry onto the movement area as unresolved and its return onto the ramp as resolved, and the
segment is sighted.  The tug's new movement, ready, is refused
(reply 2) until the segment is verified clear, and granted after; the tug's clear of the movement
area in the apron history does not clear the segment. -/
theorem entry_without_authority :
    lane tugWaits = ⟨0, 0, 0, 0⟩ ∧
    ((board (tugWaits ++ areas [.enter .tug .movement])).cell .tug .movement).unresolved = 1 ∧
    ((board intrusion).cell .tug .ramp).unresolved = 0 ∧
    (lane intrusion).intruded = 1 ∧
    decide intrusion [tugAgain] = (2, ⟨10, 1⟩) ∧
    (lane (intrusion ++ [.clear])).intruded = 0 ∧
    decide (intrusion ++ [.clear]) [tugAgain] = (0, ⟨10, 1⟩) := by
  decide +kernel

end Demos.ATC.TransferLane.Cases
