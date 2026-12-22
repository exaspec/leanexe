module

public import Demos.ATC.ApproachWords

@[expose] public section

/-! Cases of the arrival monitor.  Each case theorem compares the replies of the program with the
expected findings and evaluates the independent specification on the same records, both by
kernel evaluation.  A visit is inconclusive when the aircraft is off the runway and holds no
authority, while a duty stays due that no later record of the case meets, so the visit is not
released; each such visit is named in its case.  The last cases run the same records as raw
words and fix the layout of every word.  The identifiers are abstract numbers, and runway 4 is
strip 4 of airport 1. -/

namespace Demos.ATC.Approach.Cases

def runway4 : Runway := ⟨⟨1⟩, ⟨4⟩⟩

/-- Another runway of the same airport, for a runway change. -/
def runway31 : Runway := ⟨⟨1⟩, ⟨31⟩⟩

def tower : Position := ⟨1⟩

/-- Arrival A, which goes around. -/
def arrivalA : Visit := ⟨runway4, ⟨10⟩, tower, ⟨1⟩⟩

/-- Arrival B, whose exit is blocked. -/
def arrivalB : Visit := ⟨runway4, ⟨11⟩, tower, ⟨2⟩⟩

/-- Arrival C, cleared, landed, and turned off after B's exit. -/
def arrivalC : Visit := ⟨runway4, ⟨12⟩, tower, ⟨3⟩⟩

/-- A's next approach after the go-around, with a new key. -/
def arrivalA2 : Visit := ⟨runway4, ⟨10⟩, tower, ⟨4⟩⟩

/-- Arrival D, in the cases outside the runway 4 sequence. -/
def arrivalD : Visit := ⟨runway4, ⟨13⟩, tower, ⟨5⟩⟩

/-- A's approach after a change to runway 31, with a new key. -/
def arrivalA31 : Visit := ⟨runway31, ⟨10⟩, tower, ⟨6⟩⟩

def noNeeds : Needs := ⟨false, false, false, false, false, false, false, false, false⟩
def saysNothing : Says := ⟨false, false, false, false, false, false, false, false, false, false⟩
def noChecks : Checks := ⟨false, false, false, false, false, false⟩

def quiet : Judgment := ⟨noNeeds, saysNothing, noChecks⟩

/-- A reply of the pilot with the aircraft's identification. -/
def ack : Judgment := { quiet with says := { saysNothing with ident := true } }

/-- A correct read back with the identification. -/
def readbackOk : Judgment :=
  { quiet with says := { saysNothing with ident := true, correct := true } }

/-- A landing clearance that names runway 4 first, with separation and the LUAW, wake, and
geometry checks passed, and no further requirement. -/
def clean : Judgment :=
  ⟨noNeeds, { saysNothing with runwayFirst := true, runway := true },
    ⟨true, false, true, true, true, false⟩⟩

/-- Every requirement of a landing clearance and every fact that meets it: "shortened", the
runway change, not in sight, traffic information, separation and its anticipation, the LUAW,
wake, and geometry checks, and separation at the threshold. -/
def full : Judgment :=
  ⟨{ noNeeds with shortened := true, change := true, unseen := true, traffic := true },
    { saysNothing with runwayFirst := true, runway := true, shortened := true, change := true,
                       unseen := true, traffic := true },
    ⟨true, true, true, true, true, true⟩⟩

/-- A landing clearance proposed while the runway ahead is blocked: neither separation nor its
anticipation holds. -/
def blockedAhead : Judgment := { clean with checks := ⟨false, false, true, true, true, false⟩ }

/-- A landing clearance that names another runway. -/
def otherRunway : Judgment := { clean with says := { clean.says with runway := false } }

/-- A threshold passage with observed separation. -/
def separatedAtThreshold : Judgment := { quiet with checks := { noChecks with threshold := true } }

/-- The exit requirements: a turn-off, a hold short, taxi directions for both reasons of
3-10-9(b), and protection of an intersection. -/
def exitNeeds : Judgment :=
  { quiet with needs := { noNeeds with turn := true, hold := true, taxi := true, enter := true,
                                       intersection := true } }

/-- A turn-off instruction or taxi directions with a hold short. -/
def withHold : Judgment := { quiet with says := { saysNothing with hold := true } }

/-- Taxi directions that include the entry onto the active runway. -/
def withEntry : Judgment := { quiet with says := { saysNothing with enter := true } }

/-- A continue instruction on a shortened runway, with "shortened" after the runway number. -/
def withholdShortened : Judgment :=
  ⟨{ noNeeds with shortened := true },
    { saysNothing with runwayFirst := true, runway := true, shortened := true }, clean.checks⟩

/-- A clearance that changes the runway, without and with the change notice. -/
def changeUnstated : Judgment := ⟨{ noNeeds with change := true }, clean.says, clean.checks⟩

def changeStated : Judgment :=
  ⟨{ noNeeds with change := true }, { clean.says with change := true }, clean.checks⟩

/-- A clearance on the anticipation check alone, without the required traffic information, and
a reissue with it. -/
def anticipatedNoTraffic : Judgment :=
  ⟨{ noNeeds with traffic := true }, clean.says, ⟨false, true, true, true, true, false⟩⟩

def withTraffic : Judgment :=
  ⟨{ noNeeds with traffic := true }, { clean.says with traffic := true }, clean.checks⟩

def onlyTurn : Judgment := { quiet with needs := { noNeeds with turn := true } }

def onlyHold : Judgment := { quiet with needs := { noNeeds with hold := true } }

def onlyTaxi : Judgment := { quiet with needs := { noNeeds with taxi := true } }

def onlyEnter : Judgment := { quiet with needs := { noNeeds with enter := true } }

def obs (v : Visit) (a : Act) (j : Judgment := quiet) : Record := ⟨v, .observe, a, j⟩

def ask (v : Visit) (a : Act) (j : Judgment := quiet) : Record := ⟨v, .propose, a, j⟩

def met : Tests :=
  ⟨true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true⟩

/-- The findings with the tests `ts` failed and every other test met. -/
def failing (ts : List Test) : Tests :=
  ⟨!ts.contains .fresh, !ts.contains .runway, !ts.contains .runwayFirst, !ts.contains .shortened,
    !ts.contains .change, !ts.contains .unseen, !ts.contains .traffic, !ts.contains .alignment,
    !ts.contains .separation, !ts.contains .luaw, !ts.contains .wake, !ts.contains .geometry,
    !ts.contains .thresholdAuthority, !ts.contains .threshold, !ts.contains .authority,
    !ts.contains .goAround, !ts.contains .crossed, !ts.contains .surface, !ts.contains .hold,
    !ts.contains .ident, !ts.contains .readback, !ts.contains .exitDuties, !ts.contains .transfer⟩

/-- The visit is off the runway, holds no authority, and still owes a duty. -/
def Inconclusive (h : List Record) (v : Visit) : Prop :=
  Ended h v ∧ ¬ Occupied h v ∧ ¬ Incursion h v ∧ ¬ Cleared h v ∧ DutyDue h v

instance (h : List Record) (v : Visit) : Decidable (Inconclusive h v) := by
  unfold Inconclusive; infer_instance

/-! A schematic sequence on runway 4.  B is cleared, acknowledges, lands, and its exit is
blocked.  A, on final behind B, gets a continue instruction, and a landing clearance proposed for
A fails separation.  A is told to go around, acknowledges, and later is seen to have left the
runway environment.  B is told to turn off with a hold short and acknowledges without a read
back.  The controller requests the read back, B reads it back with its identification, gets
taxi directions, and B's exit clears once both controllers protect the intersection.  B is then
transferred to ground control.  C is cleared, lands, turns off, and exits.  Each visit's monitor
reads only its own records, and the exclusion of the shared runway belongs to the separate
checker. -/

def runway4Sequence : List Record :=
  [obs arrivalB .clear clean, obs arrivalB .acknowledge ack,
    obs arrivalB .threshold separatedAtThreshold, obs arrivalB .touchdown,
    obs arrivalB .decelerate, obs arrivalB .blocked,
    obs arrivalA .withhold clean, obs arrivalA .acknowledge ack, ask arrivalA .clear blockedAhead,
    obs arrivalA .goAround, obs arrivalA .acknowledge ack,
    obs arrivalB .require exitNeeds, obs arrivalB .turnOff withHold, obs arrivalB .acknowledge ack,
    obs arrivalA .left, obs arrivalB .request, obs arrivalB .readback readbackOk,
    obs arrivalB .taxi withEntry, obs arrivalB .acknowledge ack, obs arrivalB .protectGround,
    obs arrivalB .protectLocal, obs arrivalB .exit, obs arrivalB .transfer,
    obs arrivalB .acknowledge ack,
    ask arrivalC .clear clean, obs arrivalC .clear clean, obs arrivalC .acknowledge ack,
    obs arrivalC .threshold separatedAtThreshold, obs arrivalC .touchdown,
    obs arrivalC .decelerate, obs arrivalC .require onlyTurn, obs arrivalC .turnOff,
    obs arrivalC .acknowledge ack, obs arrivalC .exit]

/-- A goes around.  The continue instruction opens the re-evaluation, and the go-around does not
discharge it, so A's visit ends inconclusive once A has left: no authority, no occupancy, and
the withheld clearance never decided.  A later clearance of A fails `fresh`, and A's next
approach is a new visit. -/
theorem goAround_inconclusive :
    replies arrivalA runway4Sequence = [met, met, failing [.separation], met, met, met] ∧
      Reevaluate (runway4Sequence.take 7) arrivalA ∧
      GoAround (runway4Sequence.take 11) arrivalA ∧
      ¬ Ended (runway4Sequence.take 11) arrivalA ∧
      Reevaluate runway4Sequence arrivalA ∧ Inconclusive runway4Sequence arrivalA ∧
      ¬ Released runway4Sequence arrivalA ∧ ¬ Evidence runway4Sequence arrivalA ∧
      assess (run arrivalA runway4Sequence) .clear clean = failing [.fresh] ∧
      replies arrivalA2 (runway4Sequence ++ [ask arrivalA2 .clear clean]) = [met] := by
  decide +kernel

/-- B's touchdown with a blocked exit.  Deceleration and the blocked exit leave the runway
occupied.  The acknowledgment of the hold short is no read back: it fails `readback`, which
stays as evidence, and makes the request due.  Release comes only after the exit, every exit
duty, and the acknowledgment of the transfer. -/
theorem blocked_exit_holds_the_runway :
    replies arrivalB runway4Sequence = [met, met, met, met, met, met, met, met,
      failing [.readback], met, met, met, met, met, met, met, met, met] ∧
      Occupied (runway4Sequence.take 6) arrivalB ∧ Blocked (runway4Sequence.take 6) arrivalB ∧
      Decelerated (runway4Sequence.take 6) arrivalB ∧
      ReadbackDue (runway4Sequence.take 14) arrivalB ∧
      RequestDue (runway4Sequence.take 14) arrivalB ∧
      ¬ RequestDue (runway4Sequence.take 17) arrivalB ∧
      LocalDue (runway4Sequence.take 20) arrivalB ∧
      Occupied (runway4Sequence.take 21) arrivalB ∧ ¬ Released (runway4Sequence.take 21) arrivalB ∧
      AckDue (runway4Sequence.take 23) arrivalB ∧ ¬ Released (runway4Sequence.take 23) arrivalB ∧
      Released runway4Sequence arrivalB ∧ Failed runway4Sequence arrivalB .readback := by
  decide +kernel

/-- C is cleared, acknowledges, crosses the threshold with separation, lands, turns off, and
exits.  Every record is endorsed, and the visit is released without evidence. -/
theorem cleared_arrival_and_exit :
    replies arrivalC runway4Sequence = [met, met, met, met, met, met, met, met, met, met] ∧
      Cleared (runway4Sequence.take 26) arrivalC ∧
      Permitted (runway4Sequence.take 28) arrivalC .touchdown quiet ∧
      ¬ Permitted (runway4Sequence.take 27) arrivalC .touchdown quiet ∧
      Released runway4Sequence arrivalC ∧ ¬ Evidence runway4Sequence arrivalC := by
  decide +kernel

/-- The status after each prefix of B's records in the sequence: authority, occupancy,
incursion, duties, release, and evidence. -/
theorem status_of_B :
    (run arrivalB (runway4Sequence.take 4)).status = ⟨true, true, false, false, false, false⟩ ∧
      (run arrivalB (runway4Sequence.take 14)).status = ⟨true, true, false, true, false, true⟩ ∧
      (run arrivalB runway4Sequence).status = ⟨false, false, false, false, true, true⟩ := by
  decide +kernel

/-- Each fact of a landing clearance is necessary: falsifying one fact fails exactly its test.
The anticipation check alone meets the separation test. -/
theorem each_fact_is_needed :
    assess initial .clear full = met ∧
      assess initial .clear { full with says := { full.says with runway := false } } =
        failing [.runway] ∧
      assess initial .clear { full with says := { full.says with runwayFirst := false } } =
        failing [.runwayFirst] ∧
      assess initial .clear { full with says := { full.says with shortened := false } } =
        failing [.shortened] ∧
      assess initial .clear { full with says := { full.says with change := false } } =
        failing [.change] ∧
      assess initial .clear { full with says := { full.says with unseen := false } } =
        failing [.unseen] ∧
      assess initial .clear { full with says := { full.says with traffic := false } } =
        failing [.traffic] ∧
      assess initial .clear
          { full with checks := { full.checks with separated := false, anticipated := false } } =
        failing [.separation] ∧
      assess initial .clear { full with checks := { full.checks with separated := false } } =
        met ∧
      assess initial .clear { full with checks := { full.checks with luaw := false } } =
        failing [.luaw] ∧
      assess initial .clear { full with checks := { full.checks with wake := false } } =
        failing [.wake] ∧
      assess initial .clear { full with checks := { full.checks with geometry := false } } =
        failing [.geometry] ∧
      assess initial .clear { full with needs := noNeeds, says := clean.says } = met := by
  decide +kernel

/-- The affirmative path through every fact.  A's approach to runway 4 ends with the change to
runway 31, which A acknowledges on both visits, and A is seen to no longer approach runway 4.
Runway 31 is shortened, and A is cleared with the change notice, "shortened", the not-in-sight
notice, traffic information, separation, and the LUAW, wake, and geometry checks.  A crosses the
threshold with separation, lands, and meets every exit requirement before the exit: the turn-off
with the hold short and its read back, the taxi directions, and the protection of the
intersection by both positions.  The transfer to ground control follows the taxi directions. -/
def affirmative : List Record :=
  [obs arrivalA .change, obs arrivalA .acknowledge ack, obs arrivalA .left,
    obs arrivalA31 .clear full, obs arrivalA31 .acknowledge ack, obs arrivalA31 .threshold full,
    obs arrivalA31 .touchdown, obs arrivalA31 .decelerate, obs arrivalA31 .require exitNeeds,
    obs arrivalA31 .turnOff withHold, obs arrivalA31 .readback readbackOk,
    obs arrivalA31 .taxi withEntry, obs arrivalA31 .acknowledge ack, obs arrivalA31 .protectGround,
    obs arrivalA31 .protectLocal, obs arrivalA31 .exit, obs arrivalA31 .transfer,
    obs arrivalA31 .acknowledge ack]

theorem every_fact_released :
    replies arrivalA31 affirmative =
        [met, met, met, met, met, met, met, met, met, met, met, met, met, met, met] ∧
      ExitDue (affirmative.take 14) arrivalA31 ∧ ¬ ExitDue (affirmative.take 15) arrivalA31 ∧
      Released affirmative arrivalA31 ∧ ¬ Evidence affirmative arrivalA31 ∧
      replies arrivalA affirmative = [met, met, met] ∧
      ¬ Released (affirmative.take 2) arrivalA ∧ Released affirmative arrivalA := by
  decide +kernel

/-- A verification query and an acknowledgment after a misalignment are no positive evidence.
The duty stays, and a landing clearance fails `alignment` until the information to the pilot and
a verified alignment. -/
def misalignment : List Record :=
  [obs arrivalA .misaligned, ask arrivalA .clear clean, obs arrivalA .inform, obs arrivalA .verify,
    obs arrivalA .acknowledge ack, ask arrivalA .clear clean, obs arrivalA .aligned,
    ask arrivalA .clear clean]

theorem acknowledgment_is_no_evidence :
    replies arrivalA misalignment =
        [met, failing [.alignment], met, met, met, failing [.alignment], met, met] ∧
      AlignmentDue (misalignment.take 5) arrivalA ∧ ¬ AlignInform (misalignment.take 5) arrivalA ∧
      AlignControl (misalignment.take 5) arrivalA ∧ ¬ AlignmentDue misalignment arrivalA := by
  decide +kernel

/-- A runway change ends A's clearance and its need for a control instruction, and keeps the
re-evaluation and the unmet duty to inform the pilot on A's visit to runway 4, under its own key.
The old visit cannot be cleared again, and once A no longer approaches runway 4 it is
inconclusive: the kept duties prevent its release.  A's approach to runway 31 is a new visit
whose clearance needs the change notice. -/
def runwayChange : List Record :=
  [obs arrivalA .withhold withholdShortened, obs arrivalA .acknowledge ack,
    obs arrivalA .misaligned, obs arrivalA .change, obs arrivalA .acknowledge ack,
    ask arrivalA31 .clear changeUnstated, ask arrivalA31 .clear changeStated,
    obs arrivalA .left]

theorem runway_change_keeps_duties :
    replies arrivalA runwayChange = [met, met, met, met, met, met] ∧
      replies arrivalA31 runwayChange = [failing [.change], met] ∧
      Reevaluate runwayChange arrivalA ∧ AlignInform runwayChange arrivalA ∧
      ¬ AlignControl runwayChange arrivalA ∧ Inconclusive runwayChange arrivalA ∧
      assess (run arrivalA runwayChange) .clear clean = failing [.fresh, .alignment] ∧
      ¬ DutyDue runwayChange arrivalA31 := by
  decide +kernel

/-- A threshold passage and a landing without a clearance.  The threshold passage is occupancy
and fails the project's `thresholdAuthority`.  The touchdown is an incursion and fails
`authority`.  A later clearance fails `fresh`, confers no authority, and repairs nothing, and
the exit ends the incursion and leaves the evidence.  The visit is released once the clearance
is acknowledged: release and evidence are separate results. -/
def unclearedLanding : List Record :=
  [obs arrivalD .threshold separatedAtThreshold, obs arrivalD .touchdown, obs arrivalD .clear clean,
    obs arrivalD .acknowledge ack, obs arrivalD .exit]

theorem uncleared_landing_persists :
    replies arrivalD unclearedLanding =
        [failing [.thresholdAuthority], failing [.authority], failing [.fresh], met, met] ∧
      Occupied (unclearedLanding.take 1) arrivalD ∧
      Incursion (unclearedLanding.take 3) arrivalD ∧ ¬ Cleared (unclearedLanding.take 3) arrivalD ∧
      ¬ Incursion unclearedLanding arrivalD ∧ Failed unclearedLanding arrivalD .authority ∧
      Failed unclearedLanding arrivalD .thresholdAuthority ∧
      Released unclearedLanding arrivalD := by
  decide +kernel

/-- A clearance after the threshold passage.  The FAA sets no deadline for the clearance, so the
touchdown that follows is authorized.  The threshold passage without a clearance and without
observed separation keeps both findings, and the later clearance changes neither. -/
def lateClearance : List Record :=
  [obs arrivalD .threshold, obs arrivalD .clear clean, obs arrivalD .acknowledge ack,
    obs arrivalD .touchdown]

theorem threshold_findings_fixed :
    replies arrivalD lateClearance =
        [failing [.thresholdAuthority, .threshold], met, met, met] ∧
      Failed lateClearance arrivalD .thresholdAuthority ∧
      Failed lateClearance arrivalD .threshold ∧ ¬ Failed lateClearance arrivalD .authority ∧
      ¬ Incursion lateClearance arrivalD := by
  decide +kernel

/-- A continue instruction is no landing clearance: the threshold passage and the touchdown that
follow it fail `thresholdAuthority` and `authority`.  The touchdown does not discharge the
re-evaluation, so the visit ends inconclusive. -/
def continueThenLand : List Record :=
  [obs arrivalD .withhold clean, obs arrivalD .acknowledge ack,
    obs arrivalD .threshold separatedAtThreshold, obs arrivalD .touchdown, obs arrivalD .exit]

theorem continue_is_no_clearance :
    replies arrivalD continueThenLand =
        [met, met, failing [.thresholdAuthority], failing [.authority], met] ∧
      Reevaluate continueThenLand arrivalD ∧ Incursion (continueThenLand.take 4) arrivalD ∧
      Failed continueThenLand arrivalD .authority ∧ Inconclusive continueThenLand arrivalD := by
  decide +kernel

/-- A touchdown after a go-around instruction continues the landing despite it. -/
def ignoredGoAround : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack,
    obs arrivalD .threshold separatedAtThreshold, obs arrivalD .goAround,
    obs arrivalD .acknowledge ack, obs arrivalD .touchdown, obs arrivalD .exit]

theorem landing_despite_goAround :
    replies arrivalD ignoredGoAround =
        [met, met, met, met, met, failing [.authority, .goAround], met] ∧
      Failed ignoredGoAround arrivalD .goAround ∧ Failed ignoredGoAround arrivalD .authority ∧
      ¬ Incursion ignoredGoAround arrivalD := by
  decide +kernel

/-- A clearance issued after the go-around instruction and before the aircraft has left fails
`fresh` and restores no authority.  The touchdown that follows is uncleared, continues despite
the go-around, and has no threshold passage before it. -/
def clearAfterGoAround : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack, obs arrivalD .goAround,
    obs arrivalD .acknowledge ack, obs arrivalD .clear clean, obs arrivalD .touchdown]

theorem clearance_after_goAround :
    replies arrivalD clearAfterGoAround =
        [met, met, met, met, failing [.fresh], failing [.authority, .goAround, .crossed]] ∧
      ¬ Cleared (clearAfterGoAround.take 5) arrivalD ∧
      Failed clearAfterGoAround arrivalD .goAround ∧ Failed clearAfterGoAround arrivalD .crossed ∧
      Incursion clearAfterGoAround arrivalD := by
  decide +kernel

/-- A go-around that the pilot reports without an instruction ends the clearance and the
approach.  A later clearance fails `fresh` and confers no authority, and the visit is released
once the aircraft is seen to have left and every clearance is acknowledged.  After a continue
instruction, the same report leaves the re-evaluation due, so that visit ends inconclusive. -/
def pilotGoAround : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack, obs arrivalD .intent,
    obs arrivalD .clear clean, obs arrivalD .acknowledge ack, obs arrivalD .left]

def withheldGoAround : List Record :=
  [obs arrivalD .withhold clean, obs arrivalD .acknowledge ack, obs arrivalD .intent,
    obs arrivalD .left]

theorem pilot_goAround :
    replies arrivalD pilotGoAround = [met, met, met, failing [.fresh], met, met] ∧
      GoAround (pilotGoAround.take 3) arrivalD ∧ ¬ Cleared (pilotGoAround.take 4) arrivalD ∧
      Released pilotGoAround arrivalD ∧ Failed pilotGoAround arrivalD .fresh ∧
      Reevaluate withheldGoAround arrivalD ∧ Inconclusive withheldGoAround arrivalD := by
  decide +kernel

/-- A clearance on the anticipation check without the required traffic information, and a
threshold passage without separation.  Both are evidence, and a reissued clearance with the
traffic information repairs neither. -/
def anticipation : List Record :=
  [obs arrivalD .clear anticipatedNoTraffic, obs arrivalD .clear withTraffic,
    obs arrivalD .threshold, obs arrivalD .clear withTraffic]

theorem prediction_is_no_threshold_separation :
    replies arrivalD anticipation =
        [failing [.traffic], met, failing [.threshold], met] ∧
      Failed anticipation arrivalD .traffic ∧ Failed anticipation arrivalD .threshold := by
  decide +kernel

/-- A clearance that names another runway is refused, gives no authority, ends a clearance in
force, and stays as evidence.  The touchdown that follows is uncleared. -/
def wrongRunway : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .clear otherRunway, obs arrivalD .threshold,
    obs arrivalD .touchdown]

theorem wrong_runway_named :
    replies arrivalD wrongRunway =
        [met, failing [.runway], failing [.thresholdAuthority, .threshold],
          failing [.authority]] ∧
      Cleared (wrongRunway.take 1) arrivalD ∧ ¬ Cleared (wrongRunway.take 2) arrivalD ∧
      Failed wrongRunway arrivalD .runway ∧ Incursion wrongRunway arrivalD := by
  decide +kernel

/-- A turn-off without the required hold short fails `hold`, leaves the hold short due, and
opens no read back.  An exit with the hold short pending fails `exitDuties`, is evidence, and
leaves the visit unreleased.  Taxi directions with the hold short instead meet the duty and open
the read back, and the exit after the read back is endorsed. -/
def missingHold : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack,
    obs arrivalD .threshold separatedAtThreshold, obs arrivalD .touchdown,
    obs arrivalD .require onlyHold, obs arrivalD .turnOff, obs arrivalD .acknowledge ack,
    obs arrivalD .exit]

def taxiHold : List Record :=
  missingHold.take 7 ++
    [obs arrivalD .taxi withHold, obs arrivalD .readback readbackOk, obs arrivalD .exit]

theorem hold_short_before_exit :
    replies arrivalD missingHold =
        [met, met, met, met, met, failing [.hold], met, failing [.exitDuties]] ∧
      HoldDue (missingHold.take 6) arrivalD ∧ ¬ ReadbackDue (missingHold.take 6) arrivalD ∧
      Failed missingHold arrivalD .exitDuties ∧ ¬ Occupied missingHold arrivalD ∧
      Inconclusive missingHold arrivalD ∧
      replies arrivalD taxiHold =
        [met, met, met, met, met, failing [.hold], met, met, met, met] ∧
      ReadbackDue (taxiHold.take 8) arrivalD ∧ Released taxiHold arrivalD := by
  decide +kernel

/-- Readbacks of a hold short.  Radio silence observed by the controller makes the request due
without an elapsed time.  A read back without the identification fails `ident`, leaves the read
back due, and makes the request due again.  A correct read back with the identification meets
every duty. -/
def readbacks : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack,
    obs arrivalD .threshold separatedAtThreshold, obs arrivalD .touchdown,
    obs arrivalD .turnOff withHold, obs arrivalD .noReply, obs arrivalD .request,
    obs arrivalD .readback { quiet with says := { saysNothing with correct := true } },
    obs arrivalD .request, obs arrivalD .readback readbackOk, obs arrivalD .exit]

theorem readback_requests :
    replies arrivalD readbacks =
        [met, met, met, met, met, met, met, failing [.ident], met, met, met] ∧
      RequestDue (readbacks.take 6) arrivalD ∧ ¬ RequestDue (readbacks.take 7) arrivalD ∧
      ReadbackDue (readbacks.take 8) arrivalD ∧ RequestDue (readbacks.take 8) arrivalD ∧
      AckDue (readbacks.take 8) arrivalD ∧ ¬ ReadbackDue (readbacks.take 10) arrivalD ∧
      Released readbacks arrivalD ∧ Failed readbacks arrivalD .ident := by
  decide +kernel

/-- Taxi directions required before the change to ground control may follow the exit, and the
transfer is their deadline: a transfer while they are due fails `transfer`, and directions given
later meet the duty and leave the evidence.  Taxi directions required for entering an active
runway must precede the exit. -/
def taxiAfterExit : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack,
    obs arrivalD .threshold separatedAtThreshold, obs arrivalD .touchdown,
    obs arrivalD .require onlyTaxi, obs arrivalD .exit, obs arrivalD .taxi,
    obs arrivalD .acknowledge ack, obs arrivalD .transfer, obs arrivalD .acknowledge ack]

def lateTaxi : List Record :=
  taxiAfterExit.take 6 ++
    [obs arrivalD .transfer, obs arrivalD .acknowledge ack, obs arrivalD .taxi,
      obs arrivalD .acknowledge ack]

def enterAfterExit : List Record :=
  taxiAfterExit.take 4 ++
    [obs arrivalD .require onlyEnter, obs arrivalD .exit, obs arrivalD .taxi withEntry,
      obs arrivalD .acknowledge ack]

/-- Taxi directions without the entry onto the active runway meet (b)(1) and leave (b)(2) due, so
the exit fails `exitDuties`, and the visit ends inconclusive with (b)(2) due. -/
def entryMissing : List Record :=
  taxiAfterExit.take 4 ++
    [obs arrivalD .require { quiet with needs := { noNeeds with taxi := true, enter := true } },
      obs arrivalD .taxi, obs arrivalD .acknowledge ack, obs arrivalD .exit]

theorem taxi_directions_deadlines :
    replies arrivalD taxiAfterExit = [met, met, met, met, met, met, met, met, met, met] ∧
      TaxiDue (taxiAfterExit.take 6) arrivalD ∧ Released taxiAfterExit arrivalD ∧
      ¬ Evidence taxiAfterExit arrivalD ∧
      replies arrivalD lateTaxi =
        [met, met, met, met, met, met, failing [.transfer], met, met, met] ∧
      ¬ TaxiDue lateTaxi arrivalD ∧ Failed lateTaxi arrivalD .transfer ∧
      Released lateTaxi arrivalD ∧
      replies arrivalD enterAfterExit = [met, met, met, met, met, failing [.exitDuties], met, met] ∧
      EnterDue (enterAfterExit.take 6) arrivalD ∧ ¬ Released (enterAfterExit.take 6) arrivalD ∧
      Failed enterAfterExit arrivalD .exitDuties ∧ ¬ DutyDue enterAfterExit arrivalD ∧
      replies arrivalD entryMissing = [met, met, met, met, met, met, met, failing [.exitDuties]] ∧
      ¬ TaxiDue (entryMissing.take 6) arrivalD ∧ EnterDue (entryMissing.take 7) arrivalD ∧
      Inconclusive entryMissing arrivalD := by
  decide +kernel

/-- A touchdown with no threshold passage before it fails `crossed`, and the runway is
occupied. -/
def noThreshold : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack, obs arrivalD .touchdown]

theorem touchdown_needs_threshold :
    replies arrivalD noThreshold = [met, met, failing [.crossed]] ∧
      Failed noThreshold arrivalD .crossed ∧ Occupied noThreshold arrivalD := by
  decide +kernel

/-- A go-around after the threshold passage.  The go-around instruction and the pilot's
acknowledgment leave the runway occupied until the aircraft is seen to have left. -/
def lowGoAround : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack,
    obs arrivalD .threshold separatedAtThreshold, obs arrivalD .goAround,
    obs arrivalD .acknowledge ack, obs arrivalD .left]

theorem goAround_over_the_runway :
    replies arrivalD lowGoAround = [met, met, met, met, met, met] ∧
      Occupied (lowGoAround.take 5) arrivalD ∧ ¬ Cleared (lowGoAround.take 5) arrivalD ∧
      ¬ Released (lowGoAround.take 5) arrivalD ∧ Released lowGoAround arrivalD ∧
      ¬ Evidence lowGoAround arrivalD := by
  decide +kernel

/-- A landing that continues despite a go-around, with a threshold passage without separation:
the passage fails `threshold`, and the touchdown fails `authority` and `goAround`. -/
def unseparatedContinued : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack, obs arrivalD .goAround,
    obs arrivalD .acknowledge ack, obs arrivalD .threshold, obs arrivalD .touchdown]

theorem continued_landing_keeps_threshold :
    replies arrivalD unseparatedContinued =
        [met, met, met, met, failing [.threshold], failing [.authority, .goAround]] ∧
      Failed unseparatedContinued arrivalD .threshold ∧
      Failed unseparatedContinued arrivalD .goAround ∧ Incursion unseparatedContinued arrivalD := by
  decide +kernel

/-- A continue instruction after the approach is over fails `fresh` and opens no
re-evaluation. -/
def lateContinue : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack, obs arrivalD .goAround,
    obs arrivalD .acknowledge ack, obs arrivalD .left, obs arrivalD .withhold clean,
    obs arrivalD .acknowledge ack]

theorem late_continue_inert :
    replies arrivalD lateContinue = [met, met, met, met, met, failing [.fresh], met] ∧
      ¬ Reevaluate lateContinue arrivalD ∧ Released lateContinue arrivalD := by
  decide +kernel

/-- A landing on another surface is never endorsed, is evidence, and is an incursion until the
aircraft is seen clear of that surface. -/
def otherSurface : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack, obs arrivalD .wrongSurface,
    obs arrivalD .exit]

theorem wrong_surface :
    replies arrivalD otherSurface = [met, met, failing [.surface], met] ∧
      Incursion (otherSurface.take 3) arrivalD ∧ ¬ Cleared (otherSurface.take 3) arrivalD ∧
      Failed otherSurface arrivalD .surface ∧ ¬ Incursion otherSurface arrivalD := by
  decide +kernel

/-- A clearance after the approach is over confers no authority and leaves the re-evaluation
due: A's visit stays inconclusive after a continue instruction, a go-around, its departure, and
a late clearance that A acknowledges. -/
def staleClear : List Record :=
  [obs arrivalA .withhold clean, obs arrivalA .acknowledge ack, obs arrivalA .goAround,
    obs arrivalA .acknowledge ack, obs arrivalA .left, obs arrivalA .clear clean,
    obs arrivalA .acknowledge ack]

theorem stale_clearance_decides_nothing :
    replies arrivalA staleClear = [met, met, met, met, met, failing [.fresh], met] ∧
      ¬ Cleared staleClear arrivalA ∧ Reevaluate staleClear arrivalA ∧
      Inconclusive staleClear arrivalA ∧ Failed staleClear arrivalA .fresh := by
  decide +kernel

/-- A continue instruction ends a clearance in force and opens the re-evaluation. -/
def continueAfterClear : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack, obs arrivalD .withhold clean,
    obs arrivalD .acknowledge ack]

theorem continue_ends_clearance :
    Cleared (continueAfterClear.take 2) arrivalD ∧ ¬ Cleared continueAfterClear arrivalD ∧
      Reevaluate continueAfterClear arrivalD := by
  decide +kernel

/-- A departure from the runway environment, a landing on another surface, and an exit each end
the approach alone: a later clearance fails `fresh`. -/
theorem endings_spend_the_approach :
    replies arrivalD [obs arrivalD .left, ask arrivalD .clear clean] = [met, failing [.fresh]] ∧
      replies arrivalD [obs arrivalD .wrongSurface, ask arrivalD .clear clean] =
        [failing [.surface], failing [.fresh]] ∧
      replies arrivalD [obs arrivalD .exit, ask arrivalD .clear clean] =
        [met, failing [.fresh]] := by
  decide +kernel

/-- After a misalignment and the information to the pilot, the pilot's report of going around is
no control instruction: the control duty stays, and the visit ends inconclusive. -/
def misalignedIntent : List Record :=
  [obs arrivalD .misaligned, obs arrivalD .inform, obs arrivalD .intent, obs arrivalD .left]

theorem intent_is_no_control :
    ¬ AlignInform misalignedIntent arrivalD ∧ AlignControl misalignedIntent arrivalD ∧
      Inconclusive misalignedIntent arrivalD := by
  decide +kernel

/-- 2-4-3: an incorrect read back of a clearance fails `readback` and leaves the acknowledgment
due.  The controller corrects the clearance, and a correct read back meets it. -/
def wrongReadback : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .readback ack, obs arrivalD .clear clean,
    obs arrivalD .readback readbackOk]

/-- After an incorrect read back, an acknowledgment is no correction: it fails `readback`, and the
read back stays due with the request. -/
def rogerAfterWrong : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .readback ack, obs arrivalD .acknowledge ack]

theorem incorrect_readback_keeps_ack :
    replies arrivalD wrongReadback = [met, failing [.readback], met, met] ∧
      AckDue (wrongReadback.take 2) arrivalD ∧ ReadbackDue (wrongReadback.take 2) arrivalD ∧
      RequestDue (wrongReadback.take 2) arrivalD ∧
      ¬ AckDue wrongReadback arrivalD ∧ ¬ ReadbackDue wrongReadback arrivalD ∧
      Failed wrongReadback arrivalD .readback ∧
      replies arrivalD rogerAfterWrong = [met, failing [.readback], failing [.readback]] ∧
      ReadbackDue rogerAfterWrong arrivalD ∧ RequestDue rogerAfterWrong arrivalD := by
  decide +kernel

/-- An aircraft that overflies the threshold after a go-around instruction needs no landing
clearance there: the threshold passage is occupancy, and only a passage without separation is a
finding. -/
def overflight : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge ack, obs arrivalD .goAround,
    obs arrivalD .acknowledge ack, obs arrivalD .threshold separatedAtThreshold,
    obs arrivalD .left]

theorem goAround_overflight :
    replies arrivalD overflight = [met, met, met, met, met, met] ∧
      Occupied (overflight.take 5) arrivalD ∧ Released overflight arrivalD ∧
      ¬ Evidence overflight arrivalD ∧
      replies arrivalD (overflight.take 4 ++ [obs arrivalD .threshold]) =
        [met, met, met, met, failing [.threshold]] := by
  decide +kernel

/-- A runway change after a go-around.  A's next approach to runway 4 is a new visit, A2, which
is changed to runway 31 and released once A no longer approaches runway 4.  The clearance for
runway 31 is recorded on the visit of runway 31, which keeps its authority. -/
def changeAfterGoAround : List Record :=
  [obs arrivalA .clear clean, obs arrivalA .acknowledge ack, obs arrivalA .goAround,
    obs arrivalA .acknowledge ack, obs arrivalA .left, obs arrivalA2 .change,
    obs arrivalA2 .acknowledge ack, obs arrivalA2 .left, obs arrivalA31 .clear changeStated,
    obs arrivalA31 .acknowledge ack]

theorem change_after_goAround :
    replies arrivalA2 changeAfterGoAround = [met, met, met] ∧
      replies arrivalA31 changeAfterGoAround = [met, met] ∧
      Released changeAfterGoAround arrivalA ∧ Released changeAfterGoAround arrivalA2 ∧
      Cleared changeAfterGoAround arrivalA31 ∧ ¬ Evidence changeAfterGoAround arrivalA31 := by
  decide +kernel

/-- An instruction without an identified reply leaves the acknowledgment due: a reply without
the identification fails `ident` and meets nothing. -/
def unidentified : List Record :=
  [obs arrivalD .clear clean, obs arrivalD .acknowledge, obs arrivalD .acknowledge ack]

theorem acknowledgment_needs_ident :
    replies arrivalD unidentified = [met, failing [.ident], met] ∧
      AckDue (unidentified.take 2) arrivalD ∧ ¬ AckDue unidentified arrivalD ∧
      Failed unidentified arrivalD .ident := by
  decide +kernel

/-! The same records as raw words. -/

/-- The key words of each visit. -/
def kA : Key := ⟨1, 4, 10, 1, 1⟩
def kB : Key := ⟨1, 4, 11, 1, 2⟩
def kC : Key := ⟨1, 4, 12, 1, 3⟩
def kD : Key := ⟨1, 4, 13, 1, 5⟩

/-- The words of a record: its visit's key, mode, act, and masks. -/
def toCall (r : Record) : Call :=
  ⟨⟨r.visit.runway.airport.key.toUInt64, r.visit.runway.strip.key.toUInt64,
    r.visit.aircraft.key.toUInt64, r.visit.controller.key.toUInt64, r.visit.key.key.toUInt64⟩,
    if r.mode = .observe then 1 else 0, r.act.code, r.judgment.needs.word, r.judgment.says.word,
    r.judgment.checks.word⟩

/-- The calls of one visit's records, in order. -/
def callsOf (v : Visit) (h : List Record) : List Call :=
  (h.filter fun r => decide (r.visit = v)).map toCall

/-- The four result words of a call. -/
def results (o : Out) : List UInt64 := [o.state, o.code, o.failed, o.status]

/-- B's records as words: each call's mode, act, and masks, then its state word, code, failure
word, and status word.  The acknowledgment of the hold short fails `readback`, bit 20 of the
failure word, and sets evidence bit 42 of the state word.  The last status word, 48, is release
with evidence. -/
theorem words_of_B :
    (callsOf arrivalB runway4Sequence).map (fun c => [c.mode, c.act, c.needs, c.says, c.checks]) =
        [[1, 0, 0, 3, 29], [1, 13, 0, 128, 0], [1, 17, 0, 0, 32], [1, 18, 0, 0, 0],
          [1, 20, 0, 0, 0], [1, 21, 0, 0, 0], [1, 9, 496, 0, 0], [1, 5, 0, 64, 0],
          [1, 13, 0, 128, 0], [1, 7, 0, 0, 0], [1, 12, 0, 384, 0], [1, 6, 0, 512, 0],
          [1, 13, 0, 128, 0], [1, 10, 0, 0, 0], [1, 11, 0, 0, 0], [1, 22, 0, 0, 0],
          [1, 24, 0, 0, 0], [1, 13, 0, 128, 0]] ∧
      (outputs kB (callsOf arrivalB runway4Sequence)).map results =
        [[2097153, 3, 0, 9], [1, 3, 0, 1], [137, 3, 0, 3], [157, 3, 0, 3], [189, 3, 0, 3],
          [253, 3, 0, 3], [516349, 3, 0, 11], [3113213, 3, 0, 11],
          [4398048575741, 4, 1048576, 43], [4398049624317, 3, 0, 43],
          [4398047002877, 3, 0, 43], [4398049001725, 3, 0, 43], [4398046904573, 3, 0, 43],
          [4398046773501, 3, 0, 43], [4398046511357, 3, 0, 35], [4398046511676, 3, 0, 48],
          [4398048608828, 3, 0, 40], [4398046511676, 3, 0, 48]] := by
  decide +kernel

/-- A's records as words.  The proposed clearance fails `separation`, bit 8 of the failure word,
and changes no state word.  A's final state word 1542 holds the go-around, the end of the
approach, the observed departure, and the re-evaluation in bit 10, and its status word 8 is a
duty outstanding without release: the inconclusive visit. -/
theorem words_of_A :
    (outputs kA (callsOf arrivalA runway4Sequence)).map results =
      [[2098176, 3, 0, 8], [1024, 3, 0, 8], [1024, 2, 256, 8], [2098182, 3, 0, 8],
        [1030, 3, 0, 8], [1542, 3, 0, 8]] := by
  decide +kernel

/-- B's word over the whole interleaved stream: each record of another visit returns code 5 and
leaves the word, and the final word equals the word after B's own calls. -/
theorem interleaved_words :
    (outputs kB (runway4Sequence.map toCall)).map (·.code) =
        [3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 3, 3, 4, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5,
          5, 5, 5, 5] ∧
      final kB (runway4Sequence.map toCall) = final kB (callsOf arrivalB runway4Sequence) := by
  decide +kernel

/-- The uncleared landing as words.  The threshold passage fails `thresholdAuthority` (failure
bit 12), the touchdown fails `authority` (bit 14), and the later clearance fails `fresh` (bit
0); the status after the exit, 48, is release with evidence. -/
theorem words_of_D :
    (outputs kD (callsOf arrivalD unclearedLanding)).map results =
      [[17179869320, 4, 4096, 34], [85899346332, 4, 16384, 38], [85905637788, 4, 1, 46],
        [85903540636, 3, 0, 38], [85903540764, 3, 0, 48]] := by
  decide +kernel

/-- The transfer to ground control before the (b)(1) taxi directions fails `transfer`, failure
bit 22, and sets evidence bit 44 of the state word, which the later directions leave. -/
theorem words_of_lateTaxi :
    (outputs kD (callsOf arrivalD lateTaxi)).map results =
      [[2097153, 3, 0, 9], [1, 3, 0, 1], [137, 3, 0, 3], [157, 3, 0, 3], [32925, 3, 0, 11],
        [33308, 3, 0, 8], [17592188174876, 4, 4194304, 40], [17592186077724, 3, 0, 40],
        [17592188142108, 3, 0, 40], [17592186044956, 3, 0, 48]] := by
  decide +kernel

/-- The read backs as words: act 25 is the observed missing reply, and the read back without the
identification fails `ident`, failure bit 19. -/
theorem words_of_readbacks :
    (callsOf arrivalD readbacks).map (fun c => [c.mode, c.act, c.needs, c.says, c.checks]) =
        [[1, 0, 0, 3, 29], [1, 13, 0, 128, 0], [1, 17, 0, 0, 32], [1, 18, 0, 0, 0],
          [1, 5, 0, 64, 0], [1, 25, 0, 0, 0], [1, 7, 0, 0, 0], [1, 12, 0, 256, 0],
          [1, 7, 0, 0, 0], [1, 12, 0, 384, 0], [1, 22, 0, 0, 0]] ∧
      (outputs kD (callsOf arrivalD readbacks)).map results =
        [[2097153, 3, 0, 9], [1, 3, 0, 1], [137, 3, 0, 3], [157, 3, 0, 3], [2621597, 3, 0, 11],
          [3670173, 3, 0, 11], [2621597, 3, 0, 11], [2199026925725, 4, 524288, 43],
          [2199025877149, 3, 0, 43], [2199023255709, 3, 0, 35], [2199023256092, 3, 0, 48]] := by
  decide +kernel

/-- The words after each scenario's calls are the words of the typed monitor's flags. -/
theorem words_agree :
    final kA (callsOf arrivalA runway4Sequence) = pack (run arrivalA runway4Sequence) ∧
      final kB (callsOf arrivalB runway4Sequence) = pack (run arrivalB runway4Sequence) ∧
      final kC (callsOf arrivalC runway4Sequence) = pack (run arrivalC runway4Sequence) ∧
      final kD (callsOf arrivalD unclearedLanding) = pack (run arrivalD unclearedLanding) ∧
      final kD (callsOf arrivalD readbacks) = pack (run arrivalD readbacks) ∧
      final kD (callsOf arrivalD lateTaxi) = pack (run arrivalD lateTaxi) := by
  decide +kernel

/-- The largest word. -/
def top : UInt64 := 18446744073709551615

/-- Keys.  A record with another operation word returns code 5, and one with this visit's
operation word and another airport, strip, aircraft, or controller word returns code 6.  Both
leave the state word and return the visit's status word, here 1, a clearance in force.  Keys at
the top of the word range compare word by word. -/
theorem key_words :
    approach kD 1 ⟨1, 4, 13, 1, 6⟩ 1 22 0 0 0 = ⟨1, 5, 0, 1⟩ ∧
      approach kD 1 ⟨2, 4, 13, 1, 5⟩ 1 22 0 0 0 = ⟨1, 6, 0, 1⟩ ∧
      approach kD 1 ⟨1, 31, 13, 1, 5⟩ 1 22 0 0 0 = ⟨1, 6, 0, 1⟩ ∧
      approach kD 1 ⟨1, 4, 10, 1, 5⟩ 1 22 0 0 0 = ⟨1, 6, 0, 1⟩ ∧
      approach kD 1 ⟨1, 4, 13, 2, 5⟩ 1 22 0 0 0 = ⟨1, 6, 0, 1⟩ ∧
      approach ⟨top, top, top, top, top⟩ 0 ⟨top, top, top, top, top⟩ 1 0 0 3 29 =
        ⟨2097153, 3, 0, 9⟩ ∧
      approach ⟨top, top, top, top, top⟩ 0 ⟨top, top, top, top, 0⟩ 1 0 0 3 29 = ⟨0, 5, 0, 0⟩ := by
  decide +kernel

/-- Each malformed word returns the state word as received with code 0 and zero results, and a
malformed call inside a series records nothing. -/
theorem malformed_words :
    approach kD 35184372088832 kD 1 0 0 3 29 = ⟨35184372088832, 0, 0, 0⟩ ∧
      approach kD 0 kD 2 0 0 3 29 = ⟨0, 0, 0, 0⟩ ∧
      approach kD 0 kD 1 26 0 3 29 = ⟨0, 0, 0, 0⟩ ∧
      approach kD 0 kD 1 0 512 3 29 = ⟨0, 0, 0, 0⟩ ∧
      approach kD 0 kD 1 0 0 1024 29 = ⟨0, 0, 0, 0⟩ ∧
      approach kD 0 kD 1 0 0 3 64 = ⟨0, 0, 0, 0⟩ ∧
      approach kD 18446744073709551615 ⟨1, 4, 13, 1, 6⟩ 1 0 0 3 29 =
        ⟨18446744073709551615, 0, 0, 0⟩ ∧
      (outputs kD [⟨kD, 1, 0, 0, 3, 29⟩, ⟨kD, 1, 26, 0, 0, 0⟩, ⟨kD, 2, 13, 0, 128, 0⟩,
          ⟨kD, 1, 13, 0, 128, 0⟩]).map results =
        [[2097153, 3, 0, 9], [2097153, 0, 0, 0], [2097153, 0, 0, 0], [1, 3, 0, 1]] := by
  decide +kernel

/-- Well-formed state words that no history produces are inputs like any other.  With every one
of its 45 bits set, a proposed clearance fails `fresh` and `alignment` and returns the word.  An
observed clearance leaves every bit set, the re-evaluation in bit 10 included, since the
approach is over, and an observed exit fails `exitDuties`.  A touchdown on the word 0 fails
`authority` and `crossed`. -/
theorem unreachable_words :
    approach kD 35184372088831 kD 0 0 0 3 29 = ⟨35184372088831, 2, 129, 47⟩ ∧
      approach kD 35184372088831 kD 1 0 0 3 29 = ⟨35184372088831, 4, 129, 47⟩ ∧
      approach kD 35184372088831 kD 1 22 0 0 0 = ⟨35184372088382, 4, 2097152, 40⟩ ∧
      approach kD 0 kD 1 18 0 0 0 = ⟨343597384084, 4, 81920, 38⟩ := by
  decide +kernel

def noStatus : Status := ⟨false, false, false, false, false, false⟩

/-- The layout of every word: the code of each act in the order of `Act`, the index and the
failure bit of each test in the order of `Test.all`, the state bit of each flag, and the bit of
each flag of the record masks and the status word. -/
theorem layout :
    [Act.clear, .withhold, .goAround, .inform, .verify, .turnOff, .taxi, .request, .change,
        .require, .protectGround, .protectLocal, .readback, .acknowledge, .intent, .misaligned,
        .aligned, .threshold, .touchdown, .wrongSurface, .decelerate, .blocked, .exit, .left,
        .transfer, .noReply].map Act.code = (List.range 26).map UInt64.ofNat ∧
      Test.all.map Test.index = (List.range 23).map UInt64.ofNat ∧
      Test.all.map (fun t => failedWord (failing [t])) =
        (List.range 23).map (fun i => UInt64.ofNat (2 ^ i)) ∧
      Test.all.map (fun t => pack { initial with evidence := (failing [t]).not }) =
        (List.range 23).map (fun i => UInt64.ofNat (2 ^ (22 + i))) ∧
      (let a := initial.authority
       [{ a with cleared := true }, { a with goAround := true }, { a with spent := true }].map
         (fun x => pack { initial with authority := x }) = [1, 2, 4]) ∧
      (let p := initial.physical
       [{ p with crossed := true }, { p with landed := true }, { p with rolled := true },
           { p with blocked := true }, { p with occupied := true }, { p with incursion := true },
           { p with ended := true }].map (fun x => pack { initial with physical := x }) =
         [8, 16, 32, 64, 128, 256, 512]) ∧
      (let d := initial.duties
       [{ d with reevaluate := true }, { d with inform := true }, { d with control := true },
           { d with turn := true }, { d with hold := true }, { d with taxi := true },
           { d with enter := true }, { d with ground := true }, { d with tower := true },
           { d with readback := true }, { d with request := true }, { d with ack := true }].map
         (fun x => pack { initial with duties := x }) =
         (List.range 12).map (fun i => UInt64.ofNat (2 ^ (10 + i)))) ∧
      [{ noNeeds with shortened := true }, { noNeeds with change := true },
          { noNeeds with unseen := true }, { noNeeds with traffic := true },
          { noNeeds with turn := true }, { noNeeds with hold := true },
          { noNeeds with taxi := true }, { noNeeds with enter := true },
          { noNeeds with intersection := true }].map Needs.word =
        (List.range 9).map (fun i => UInt64.ofNat (2 ^ i)) ∧
      [{ saysNothing with runwayFirst := true }, { saysNothing with runway := true },
          { saysNothing with shortened := true }, { saysNothing with change := true },
          { saysNothing with unseen := true }, { saysNothing with traffic := true },
          { saysNothing with hold := true }, { saysNothing with ident := true },
          { saysNothing with correct := true }, { saysNothing with enter := true }].map Says.word =
        (List.range 10).map (fun i => UInt64.ofNat (2 ^ i)) ∧
      [{ noChecks with separated := true }, { noChecks with anticipated := true },
          { noChecks with luaw := true }, { noChecks with wake := true },
          { noChecks with geometry := true }, { noChecks with threshold := true }].map
          Checks.word = [1, 2, 4, 8, 16, 32] ∧
      [{ noStatus with cleared := true }, { noStatus with occupied := true },
          { noStatus with incursion := true }, { noStatus with duty := true },
          { noStatus with released := true }, { noStatus with evidence := true }].map
          Status.word = [1, 2, 4, 8, 16, 32] := by
  decide +kernel

end Demos.ATC.Approach.Cases
