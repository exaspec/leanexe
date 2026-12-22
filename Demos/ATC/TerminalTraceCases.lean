module

public import Demos.ATC.TerminalTrace

@[expose] public section

/-! Interleaved radio events through the host of `Demos/ATC/TerminalTrace.lean`, decided in the
kernel.  In encounter 0, pilot 1 receives the controller-initiated exchange and pilot 2 states
the pilot-initiated one.  The event words are those of `Demos/ATC/Terminal.lean`: 241 traffic
information with every item, 2 the sight report, 3 the instruction, 52 an acknowledgment
addressed to the instruction with the call sign, 36 one that is not addressed, 53 the pilot's
statement, 6 the approval, and 7 no event.  The cases compare the host's words with those of one
reducer that both pilots share, which counts the other pilot's acknowledgment, and read the pilot
row `pilotOk` of `Demos/ATC/TerminalCases.lean` with the resulting paths. -/

namespace Demos.ATC.Terminal.Trace.Cases

/-- The pilot row of `Demos/ATC/TerminalCases.lean`. -/
abbrev row : Pilot := Terminal.Cases.pilotOk

/-- One state word and paths word over the event words of every pilot: the reducer that the host
replaces with one per pilot. -/
def shared (ws : List UInt64) : Slot :=
  ws.foldl (fun s w => ⟨(exchange s.state w).1, (exchange s.state w).2.1⟩) ⟨0, 0⟩

/-- Pilot 1's controller-initiated exchange interleaved with pilot 2's pilot-initiated one. -/
def both : List Input :=
  [.radio 0 1 241, .radio 0 2 53, .radio 0 1 2, .radio 0 2 6, .radio 0 1 3, .radio 0 1 52]

/-- The same events with the acknowledgment from pilot 2. -/
def otherAck : List Input :=
  [.radio 0 1 241, .radio 0 2 53, .radio 0 1 2, .radio 0 2 6, .radio 0 1 3, .radio 0 2 52]

/-- Pilot 1's paths word after a sequence from the empty host of encounter 0. -/
def firstPaths (ms : List Input) : UInt64 := ((Host.empty 0).run ms).1.first.paths

/-- The two sequences differ only in the pilot of the last acknowledgment.  The host credits
pilot 1 with the controller-initiated path in `both` and with no path in `otherAck`, so the pilot
row that reads pilot 1's paths word is met in one and failed in the other, while the shared
reducer credits the path in both.  When the caller states that pilot 1's record may be
incomplete, the reported verdict is met for `both` and incomplete for `otherAck`. -/
theorem filtering :
    (Host.empty 0).run both = (⟨0, ⟨4, 1⟩, ⟨16, 2⟩⟩, []) ∧
    (Host.empty 0).run otherAck = (⟨0, ⟨3, 0⟩, ⟨16, 2⟩⟩, []) ∧
    shared [241, 53, 2, 6, 3, 52] = ⟨20, 3⟩ ∧
    verdictOf { row with exchange := pathsOf (firstPaths both) }.findings = .met ∧
    verdictOf { row with exchange := pathsOf (firstPaths otherAck) }.findings = .failed ∧
    verdictOf { row with exchange := pathsOf (shared [241, 53, 2, 6, 3, 52]).paths }.findings =
      .met ∧
    reported row (firstPaths both) = .met ∧ reported row (firstPaths otherAck) = .incomplete := by
  decide +kernel

/-- Pilot 2's acknowledgment before, between, and after pilot 1's events, and pilot 1's own
acknowledgment not addressed to the instruction, give pilot 1 no path.  The shared reducer
credits the acknowledgment that follows the instruction. -/
theorem wrong_acks :
    (Host.empty 0).run [.radio 0 2 52, .radio 0 1 241, .radio 0 1 2, .radio 0 1 3] =
      (⟨0, ⟨3, 0⟩, ⟨0, 0⟩⟩, []) ∧
    (Host.empty 0).run [.radio 0 1 241, .radio 0 1 2, .radio 0 2 52, .radio 0 1 3] =
      (⟨0, ⟨3, 0⟩, ⟨0, 0⟩⟩, []) ∧
    (Host.empty 0).run [.radio 0 1 241, .radio 0 1 2, .radio 0 1 3, .radio 0 2 52] =
      (⟨0, ⟨3, 0⟩, ⟨0, 0⟩⟩, []) ∧
    (Host.empty 0).run [.radio 0 1 241, .radio 0 1 2, .radio 0 1 3, .radio 0 1 36] =
      (⟨0, ⟨3, 0⟩, ⟨0, 0⟩⟩, []) ∧
    shared [241, 2, 3, 52] = ⟨4, 1⟩ := by
  decide +kernel

/-- A late event of encounter 0 after encounter 1 opens, a malformed event word, an unknown
pilot, and a second start of encounter 2: the host keeps the words of the accepted prefix, which
a malformed call's state word 0 would reset, and processes no later input.  The events of
encounter 0 give pilot 1 no credit in encounter 5. -/
theorem rejections :
    (Host.empty 0).run [.radio 0 1 241, .radio 0 1 2, .start 1, .radio 0 1 3, .radio 1 1 241] =
      (⟨1, ⟨0, 0⟩, ⟨0, 0⟩⟩, [.radio 0 1 3, .radio 1 1 241]) ∧
    (Host.empty 0).run [.radio 0 1 241, .radio 0 1 7, .radio 0 1 2] =
      (⟨0, ⟨1, 0⟩, ⟨0, 0⟩⟩, [.radio 0 1 7, .radio 0 1 2]) ∧
    exchange 1 7 = (0, 7, 2) ∧
    (Host.empty 0).run [.radio 0 1 241, .radio 0 3 2, .radio 0 1 2] =
      (⟨0, ⟨1, 0⟩, ⟨0, 0⟩⟩, [.radio 0 3 2, .radio 0 1 2]) ∧
    (Host.empty 0).run [.start 2, .radio 2 2 53, .start 2, .radio 2 2 6] =
      (⟨2, ⟨0, 0⟩, ⟨8, 0⟩⟩, [.start 2, .radio 2 2 6]) ∧
    (Host.empty 0).run [.radio 0 1 241, .radio 0 1 2, .radio 0 1 3, .start 5, .radio 5 1 52] =
      (⟨5, ⟨0, 0⟩, ⟨0, 0⟩⟩, []) := by
  decide +kernel

/-- The controller-initiated path without its acknowledgment. -/
def missingAck : List Event := [.traffic true true true true, .sight, .instruct]

/-- A history that contains the record and completes the controller-initiated path. -/
def withAck : List Event := missingAck ++ [.ack true true]

/-- A history that contains the record and completes the pilot-initiated path instead. -/
def pilotInstead : List Event := .statement true true :: missingAck ++ [.approve]

/-- A record without the acknowledgment shows no path.  The tests with paths words 0 and 1
disagree, so the reported verdict is incomplete, and a history with the acknowledgment and one
without give each verdict.  A history that completes the pilot-initiated path instead, with paths
word 2, gives the verdict of word 1.  With the evidence of communication `no`, both tests fail
and the reported verdict is failed.  For `row`, a record that shows the path reports met, and the
joint verdict of the pair with `visualOk` is reported incomplete in the same way. -/
theorem incomplete :
    Paths.of missingAck = ⟨false, false⟩ ∧
    verdictOf { row with exchange := ⟨false, false⟩ }.findings = .failed ∧
    verdictOf { row with exchange := ⟨true, false⟩ }.findings = .met ∧
    verdictOf { row with exchange := Paths.of missingAck }.findings = .failed ∧
    verdictOf { row with exchange := Paths.of withAck }.findings = .met ∧
    (Paths.of pilotInstead).code = 2 ∧
    verdictOf { row with exchange := Paths.of pilotInstead }.findings = .met ∧
    reported row (Paths.of missingAck).code = .incomplete ∧
    reported { row with communication := .no } (Paths.of missingAck).code = .failed ∧
    reported row (Paths.of withAck).code = .met ∧
    reportedOf (Paths.of missingAck).code
      (Joint.ofPilot Terminal.Cases.visualOk { row with exchange := ⟨false, false⟩ }).verdict
      (Joint.ofPilot Terminal.Cases.visualOk { row with exchange := ⟨true, false⟩ }).verdict =
      .incomplete := by
  decide +kernel

/-- No verdict holds for every history that contains the record without the acknowledgment. -/
theorem missing_ack_open (f : Finding) :
    ¬ ∀ hs, missingAck.Sublist hs → verdictOf { row with exchange := Paths.of hs }.findings = f :=
  fun h => by
    obtain ⟨h1, h0⟩ := (determined row missingAck f).mp h
    have := h0 (by decide +kernel) (by decide +kernel)
    rw [← h1] at this
    exact absurd this (by decide +kernel)

/-- A record that shows the controller-initiated path gives the verdict of paths word 1 for
every history that contains it. -/
theorem observed_definitive :
    ∀ hs, controllerPath.Sublist hs → verdictOf { row with exchange := Paths.of hs }.findings =
      .met :=
  (determined row controllerPath .met).mpr
    ⟨by decide +kernel, fun c => absurd c (by decide +kernel)⟩

end Demos.ATC.Terminal.Trace.Cases
