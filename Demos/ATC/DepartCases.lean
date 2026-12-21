module

public import Demos.ATC.DepartProof

@[expose] public section

/-! Cases of the departure monitor.  Each case theorem compares the replies of the program with
the expected findings and evaluates the independent specification on the same records, both by
kernel evaluation.  `jfk_not_clear` instead quantifies over every later list of records.  The
identifiers are abstract numbers. -/

namespace Demos.ATC.Depart.Cases

def runway : Runway := ⟨⟨1⟩, ⟨1⟩⟩

def aircraft : Aircraft := ⟨1⟩

def first : Visit := ⟨runway, aircraft, ⟨1⟩⟩

/-- A later attempt of the same aircraft on the same runway, with a new key. -/
def second : Visit := ⟨runway, aircraft, ⟨2⟩⟩

def quiet : Judgment := ⟨false, false, false, false, false⟩

def separated : Judgment := { quiet with separated := true }

def assured : Judgment := { quiet with assured := true }

/-- A cancellation that tells the pilot the reason, where circumstances require it, for
safety. -/
def forSafety : Judgment := { quiet with reason := true, need := true, safety := true }

/-- The same cancellation solely for traffic management. -/
def forTraffic : Judgment := { quiet with reason := true, need := true }

def obs (v : Visit) (a : Act) (j : Judgment := quiet) : Record := ⟨v, .observe, a, j⟩

def ask (v : Visit) (a : Act) (j : Judgment := quiet) : Record := ⟨v, .propose, a, j⟩

/-- The findings with the tests `ts` failed and every other test met. -/
def failing (ts : List Test) : Findings :=
  ⟨!ts.contains .fresh, !ts.contains .separation, !ts.contains .outstanding,
    !ts.contains .reason, !ts.contains .need, !ts.contains .safety, !ts.contains .entry,
    !ts.contains .authority, !ts.contains .conflict⟩

/-- A line up and wait instruction without a takeoff clearance: the entry is authorized, the
roll is not, and the roll still records occupancy and ends the position of 3-9-4(c)(1)(a). -/
def lineUpOnly : List Record :=
  [obs first .lineUp, obs first .enter, ask first .roll separated, obs first .roll separated]

theorem lineUp_without_clearance :
    replies first lineUpOnly = [met, met, failing [.authority], failing [.authority]] ∧
      EntryAuthority (lineUpOnly.take 1) first ∧ ¬ RollAuthority (lineUpOnly.take 3) first ∧
      InPosition (lineUpOnly.take 3) first ∧ Occupied lineUpOnly first ∧
      ¬ InPosition lineUpOnly first ∧ ¬ ClearanceActive lineUpOnly first := by
  decide +kernel

/-- A direct takeoff clearance on reasonable assurance.  At the roll, separation does not exist,
and the assurance does not substitute for it. -/
def assuredThenMissing : List Record :=
  [ask first .clear assured, obs first .clear assured, ask first .roll quiet,
    ask first .roll assured, obs first .roll assured]

theorem assurance_then_missing :
    replies first assuredThenMissing =
        [met, met, failing [.separation], failing [.separation], failing [.separation]] ∧
      RollAuthority (assuredThenMissing.take 4) first ∧ Occupied assuredThenMissing first := by
  decide +kernel

/-- The same clearance with separation established at the roll. -/
def assuredThenSeparated : List Record :=
  [ask first .clear assured, obs first .clear assured, ask first .roll separated,
    obs first .roll separated]

theorem separation_at_roll :
    replies first assuredThenSeparated = [met, met, met, met] ∧
      ClearanceActive assuredThenSeparated first ∧
      ¬ RollAuthority assuredThenSeparated first ∧ ¬ Conflict assuredThenSeparated first := by
  decide +kernel

/-- Cancellation before the roll: the tests of reason and need are separate, the safety purpose
is not required, and a roll after the cancellation fails until a new takeoff clearance. -/
def cancelBefore : List Record :=
  [obs first .lineUp, obs first .enter, obs first .clear separated, ask first .cancel quiet,
    ask first .cancel forTraffic, obs first .cancel forTraffic, ask first .roll separated,
    obs first .clear separated, ask first .roll separated]

theorem cancel_before_roll :
    replies first cancelBefore =
        [met, met, met, failing [.reason, .need], met, met, failing [.authority], met, met] ∧
      ¬ ClearanceActive (cancelBefore.take 6) first ∧ Occupied (cancelBefore.take 6) first ∧
      InPosition (cancelBefore.take 6) first ∧ ¬ EntryAuthority (cancelBefore.take 6) first := by
  decide +kernel

/-- Cancellation after the start of the roll: traffic management alone fails the safety test,
and a safety purpose passes.  The cancellation leaves the runway occupied. -/
def cancelAfter : List Record :=
  [obs first .clear separated, obs first .roll separated, ask first .cancel forTraffic,
    ask first .cancel forSafety, obs first .cancel forSafety, ask first .roll separated,
    ask first .cancel forSafety]

theorem cancel_after_roll :
    replies first cancelAfter =
        [met, met, failing [.safety], met, met, failing [.authority], failing [.outstanding]] ∧
      Occupied cancelAfter first ∧ ¬ ClearanceActive cancelAfter first := by
  decide +kernel

/-- An entry without an instruction fails the entry test and still records occupancy.  It does
not spend the visit. -/
def unauthorizedEntry : List Record :=
  [ask first .enter, obs first .enter, ask first .lineUp, obs first .lineUp, ask first .enter]

theorem unauthorized_entry :
    replies first unauthorizedEntry =
        [failing [.entry], failing [.entry], met, met, met] ∧
      Occupied (unauthorizedEntry.take 2) first ∧ ¬ Spent unauthorizedEntry first := by
  decide +kernel

/-- A rejected takeoff ends takeoff authority and leaves the runway occupied until an observed
exit.  Neither a new takeoff clearance nor a line up and wait instruction can restart the visit. -/
def rejectThenExit : List Record :=
  [obs first .clear separated, obs first .roll separated, obs first .reject,
    ask first .roll separated, ask first .clear separated, ask first .lineUp, obs first .exit,
    obs first .clear separated, ask first .roll separated]

theorem reject_then_exit :
    replies first rejectThenExit =
        [met, met, met, failing [.authority], failing [.fresh], failing [.fresh], met,
          failing [.fresh], failing [.authority]] ∧
      Occupied (rejectThenExit.take 6) first ∧ ¬ ClearanceActive (rejectThenExit.take 6) first ∧
      ¬ Occupied rejectThenExit first ∧ Spent rejectThenExit first ∧
      ClearanceActive rejectThenExit first ∧ ¬ RollAuthority rejectThenExit first := by
  decide +kernel

/-- Two keys of one aircraft on one runway, interleaved.  The second attempt starts fresh while
the first is spent.  The monitor of each visit reads only its own records.  Whether the second
attempt may proceed while the first still occupies the runway is a question for the shared
guard. -/
def twoKeys : List Record :=
  [obs first .clear separated, obs first .roll separated, obs first .reject, ask second .lineUp,
    obs first .exit, obs second .lineUp, obs second .enter, obs second .clear separated,
    obs second .roll separated]

theorem two_keys :
    replies first twoKeys = [met, met, met, met] ∧
      replies second twoKeys = [met, met, met, met, met] ∧
      (twoKeys.filter fun r => r.visit = second) =
        [ask second .lineUp, obs second .lineUp, obs second .enter, obs second .clear separated,
          obs second .roll separated] ∧
      Spent twoKeys first ∧ ¬ Occupied twoKeys first ∧ Occupied twoKeys second ∧
      Occupied (twoKeys.take 4) first ∧ ¬ Spent (twoKeys.take 4) second := by
  decide +kernel

/-- A refused proposal, then a transmission of the clearance anyway, then separation evidence at
the roll.  The observation counts despite the refusal, and the earlier replies stay as they
were. -/
def lateEvidence : List Record :=
  [ask first .clear quiet, obs first .clear quiet, ask first .roll quiet, ask first .roll separated,
    obs first .roll separated]

theorem late_evidence :
    replies first lateEvidence =
        [failing [.separation], failing [.separation], failing [.separation], met, met] ∧
      replies first (lateEvidence.take 3) = (replies first lateEvidence).take 3 ∧
      RollAuthority (lateEvidence.take 2) first := by
  decide +kernel

/-- A transmitted instruction is no report of entry, and a takeoff clearance alone authorizes
entry for a direct departure. -/
def issuedThenEntered : List Record :=
  [obs first .lineUp, obs first .clear separated, ask first .enter, obs first .enter,
    obs first .roll separated]

theorem issuance_is_not_entry :
    replies first issuedThenEntered = [met, met, met, met, met] ∧
      ¬ Occupied (issuedThenEntered.take 1) first ∧ ¬ Occupied (issuedThenEntered.take 2) first ∧
      InPosition (issuedThenEntered.take 1) first ∧ Occupied (issuedThenEntered.take 4) first ∧
      replies first [obs first .clear separated, ask first .enter] = [met, met] ∧
      ¬ Occupied [obs first .clear separated] first := by
  decide +kernel

/-- An exit without a roll spends the visit: the aircraft left the line up and wait position and
the runway, and a new attempt needs a new key. -/
def exitWithoutRoll : List Record :=
  [obs first .lineUp, obs first .enter, obs first .exit, ask first .clear separated,
    ask first .lineUp, ask first .enter]

theorem exit_without_roll :
    replies first exitWithoutRoll =
        [met, met, met, failing [.fresh], failing [.fresh], failing [.entry]] ∧
      Spent exitWithoutRoll first ∧ ¬ Started exitWithoutRoll first ∧
      ¬ Occupied exitWithoutRoll first ∧ ¬ InPosition exitWithoutRoll first := by
  decide +kernel

/-- A cancellation recorded after the rejected takeoff finds no clearance in force.  It is still
recorded, and the runway stays occupied. -/
def cancelAfterReject : List Record :=
  [obs first .clear separated, obs first .roll separated, obs first .reject,
    ask first .cancel forSafety, obs first .cancel forSafety]

theorem cancel_after_reject :
    replies first cancelAfterReject =
        [met, met, met, failing [.outstanding], failing [.outstanding]] ∧
      Occupied cancelAfterReject first ∧ ¬ ClearanceActive cancelAfterReject first ∧
      Instructed (cancelAfterReject.take 4) first ∧ ¬ Instructed cancelAfterReject first := by
  decide +kernel

/-- Conflicting instructions and recovery.  A proposal of a line up and wait instruction over a
takeoff clearance in force fails `conflict`.  The transmitted instruction is recorded anyway: the
clearance stays in force, the conflict holds, a new takeoff clearance fails `conflict`, a roll
fails `authority` and `conflict`, and a repeated clearance changes nothing.  A cancellation that
meets 3-9-11 ends the conflict and the clearance without vacating the position, and a new
clearance restores takeoff authority. -/
def conflictRecovery : List Record :=
  [obs first .clear separated, ask first .lineUp, obs first .lineUp, ask first .roll separated,
    ask first .clear separated, obs first .clear separated, ask first .lineUp,
    ask first .cancel forTraffic, obs first .cancel forTraffic, ask first .roll separated,
    obs first .clear separated, ask first .roll separated]

theorem conflict_without_necessity :
    replies first (conflictRecovery.take 3 ++
        [ask first .cancel { forSafety with need := false }]) =
      [met, failing [.conflict], failing [.conflict], failing [.need]] := by
  decide +kernel

theorem conflict_and_recovery :
    replies first conflictRecovery =
        [met, failing [.conflict], failing [.conflict], failing [.authority, .conflict],
          failing [.conflict], failing [.conflict], failing [.conflict], met, met,
          failing [.authority], met, met] ∧
      Conflict (conflictRecovery.take 3) first ∧
      ClearanceActive (conflictRecovery.take 3) first ∧
      InPosition (conflictRecovery.take 3) first ∧
      Conflict (conflictRecovery.take 6) first ∧ ¬ RollAuthority (conflictRecovery.take 6) first ∧
      ¬ Conflict (conflictRecovery.take 9) first ∧
      ¬ ClearanceActive (conflictRecovery.take 9) first ∧
      InPosition (conflictRecovery.take 9) first ∧ RollAuthority conflictRecovery first := by
  decide +kernel

/-- A roll under a conflict is recorded and has no takeoff authority.  The roll leaves the
clearance and the conflict in force, so a cancellation during the roll needs a safety purpose,
and it ends the conflict while the runway stays occupied. -/
def conflictRoll : List Record :=
  [obs first .clear separated, obs first .lineUp, obs first .enter, obs first .roll separated,
    ask first .cancel forTraffic, obs first .cancel forSafety]

theorem conflict_during_roll :
    replies first conflictRoll =
        [met, failing [.conflict], met, failing [.authority, .conflict], failing [.safety], met] ∧
      Conflict (conflictRoll.take 4) first ∧ Occupied (conflictRoll.take 4) first ∧
      ¬ InPosition (conflictRoll.take 4) first ∧
      ¬ Conflict conflictRoll first ∧ ¬ ClearanceActive conflictRoll first ∧
      Occupied conflictRoll first := by
  decide +kernel

/-! The April 17, 2024 event at John F. Kennedy International Airport that the NTSB report
DCA24FA164, cited in the ATC README, describes, with abstract identifiers: `first` is the
departure.  The replay supplies judgments
under which the project checker refuses the takeoff clearance: neither prescribed separation nor
reasonable assurance.  These judgments are assumptions of the replay and are no finding about
the controllers' assessments.  The records are the takeoff clearance at 16:45:50 EDT, the start
of the roll at 16:46:10, and the report of the rejected takeoff at 16:46:15.  Other traffic on
the runway belongs to the shared guard and does not appear. -/

/-- 16:45:50: the proposal of the takeoff clearance, which the checker refuses. -/
def jfkProposal : Record := ask first .clear quiet

/-- 16:45:50: the transmission of the takeoff clearance. -/
def jfkClearance : Record := obs first .clear quiet

/-- 16:46:10: the start of the takeoff roll. -/
def jfkRoll : Record := obs first .roll quiet

/-- 16:46:15: the report of the rejected takeoff. -/
def jfkReject : Record := obs first .reject quiet

def jfk : List Record := [jfkProposal, jfkClearance, jfkRoll, jfkReject]

/-- The refused proposal leaves the observations in force: the transmitted clearance gives
takeoff authority, the roll has that authority and fails for separation, and after the rejected
takeoff the runway stays occupied with no takeoff authority. -/
theorem jfk_replay :
    replies first jfk =
        [failing [.separation], failing [.separation], failing [.separation], met] ∧
      ClearanceActive (jfk.take 2) first ∧ RollAuthority (jfk.take 2) first ∧
      Occupied jfk first ∧ ¬ ClearanceActive jfk first ∧ ¬ RollAuthority jfk first ∧
      Started jfk first ∧ Spent jfk first ∧
      (assess (run first jfk) .roll separated) = failing [.authority] ∧
      (assess (run first jfk) .clear separated) = failing [.fresh] := by
  decide +kernel

/-- The report of the rejected takeoff is no evidence that the runway is clear: occupancy
remains after any later records without an observed exit. -/
theorem jfk_not_clear (t : List Record) (none : ∀ y ∈ t, ¬ Seen first [.exit] y) :
    Occupied (jfk ++ t) first :=
  occupied_until_exit (by decide +kernel) t none

end Demos.ATC.Depart.Cases
