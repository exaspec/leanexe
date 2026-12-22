module

public import Demos.ATC.ConditionsProof

@[expose] public section

/-! Kernel tests on a winter airport.  Runway 4L closes for snow removal, the active runway
configuration changes, surveillance is lost and recovered, a pilot reports poor braking, an
advisory becomes overdue, and 4L reopens.  Closing, reopening, and reclosing 4L are changes of
its closure condition and of the dependency of the pilot requests for 4L.  Times are clock
readings, such as 1159 for 11:59.  Each test states the expected answer for the
specification's predicate and for the checker. -/

namespace Demos.ATC.Conditions.Cases

/-- Operations on runway 4L, the active runway configuration, surveillance, and the aggregate
dependency of the pilot requests for 4L, which the host changes with every material change. -/
def operations : Nat := 1
def configuration : Nat := 2
def surveillance : Nat := 3
def dependency4L : Nat := 4

def usable : Row Nat := ⟨10, operations⟩
def vehicles : Row Nat := ⟨11, operations⟩
def braking : Row Nat := ⟨12, configuration⟩
def position : Row Nat := ⟨13, surveillance⟩

/-- A takeoff from 4L requires a position determination, the runway's usability, a runway clear
of vehicles, and adequate braking. -/
def takeoff : Authorization Nat := ⟨position, [usable, vehicles, braking]⟩

/-- Airport operations report the closure; a pilot reports braking. -/
def closureNotice : Notice Nat := ⟨20, true, false⟩
def brakingNotice : Notice Nat := ⟨21, false, false⟩
def brakingAdvisory : Advisory Nat := ⟨30, 1300⟩

/-- Two pilot requests to use 4L while it is closed. -/
def first : Request Nat := ⟨40, dependency4L⟩
def second : Request Nat := ⟨41, dependency4L⟩

abbrev History := List (Event Nat)

def status (h : History) (ρ : Row Nat) (t : UInt64) : Status := (run h).status ρ t

def dues (h : History) (n : Notice Nat) : Dues := ((run h).notices n).dues n

/-- The answers for the specification and for the checker. -/
abbrev Both (h : History) (ρ : Row Nat) (t : UInt64) (st : Status) : Prop :=
  Holds h ρ t st ∧ status h ρ t = st

abbrev Decided (h : History) (a : Authorization Nat) (t : UInt64) (d : Decision) : Prop :=
  Decides h a t d ∧ (run h).decision a t = d

/-- The outstanding copy, confirmation, relay, and NOTAM of a notice. -/
abbrev NoticeBoth (h : History) (n : Notice Nat) (d : Dues) : Prop :=
  d = ⟨decide (CopyDue h n), decide (ConfirmDue h n), decide (RelayDue h n),
    decide (NotamDue h n)⟩ ∧ dues h n = d

/-- The checker's duties and permissions of a pilot request: inform, deny, may advise, improper
advisory, and own-risk advisory. -/
def pilotFlags (h : History) (p : Request Nat) : List Bool :=
  [((run h).pilots p).informDue, ((run h).pilots p).denyDue, (run h).mayAdvise p,
   ((run h).pilots p).improper, ((run h).pilots p).ownRisk]

abbrev PilotBoth (h : History) (p : Request Nat) (f : List Bool) : Prop :=
  f = [decide (InformDue h p), decide (DenyDue h p), decide (MayAdvise h p),
    decide (Improper h p), decide (OwnRisk h p)] ∧ pilotFlags h p = f

abbrev AdvisoryBoth (h : History) (a : Advisory Nat) (t : UInt64) (st : AdvisoryStatus) : Prop :=
  AdvisoryHolds h a t st ∧ ((run h).advisories a).status a.deadline t = st

/-- Before the closure: braking good on the current configuration, vehicles clear, position
determined, and 4L usable until 1159. -/
def morning : History :=
  [.report braking ⟨1, 0, .positive, 1100, 1300, 1100⟩,
   .report vehicles ⟨1, 0, .positive, 1000, 2000, 1000⟩,
   .report position ⟨1, 0, .positive, 1100, 1300, 1100⟩,
   .report usable ⟨1, 0, .positive, 600, 1159, 600⟩]

theorem morning_eligible : Decided morning takeoff 1150 .eligible := by
  decide +kernel

/-- 4L closes for snow removal until 20:00 with vehicles on it: a change of the closure condition
and of the requests' dependency, the observed recovery of the closed state, and reports for it.
Airport operations report the closure, and the tower receives and copies the report. -/
def closed : History :=
  morning ++
  [.change operations 1, .change dependency4L 1, .recover operations 1,
   .report usable ⟨2, 1, .negative, 1200, 2000, 1200⟩,
   .report vehicles ⟨2, 1, .negative, 1200, 2000, 1200⟩,
   .notice closureNotice .received, .notice closureNotice .copied]

theorem closed_runway :
    Both closed usable 1210 .failed ∧ Both closed vehicles 1210 .failed ∧
      Both closed braking 1210 .met ∧ Decided closed takeoff 1210 .refused ∧
      NoticeBoth closed closureNotice ⟨false, false, true, false⟩ := by
  decide +kernel

/-- A copy recorded before the receipt does not discharge the copy. -/
theorem copy_before_receipt :
    NoticeBoth (morning ++ [.notice brakingNotice .copied, .notice brakingNotice .received])
      brakingNotice ⟨true, true, true, false⟩ := by
  decide +kernel

/-! Pilot requests for 4L while it is closed. -/

def pilotAt (steps : List PilotStep) : History := closed ++ steps.map (Event.pilot first)

theorem requests :
    PilotBoth (pilotAt [.requested]) first [true, false, false, false, false] ∧
      PilotBoth (pilotAt [.requested, .informed, .persisted]) first
        [false, true, false, false, false] ∧
      PilotBoth (pilotAt [.requested, .informed, .persisted, .denied]) first
        [false, false, false, false, false] ∧
      PilotBoth (pilotAt [.requested, .informed, .persisted, .denied, .insisted]) first
        [false, false, false, false, false] ∧
      PilotBoth (pilotAt [.requested, .informed, .persisted, .denied, .insisted, .judged]) first
        [false, false, true, false, false] ∧
      PilotBoth (pilotAt [.requested, .informed, .persisted, .judged]) first
        [false, true, false, false, false] ∧
      PilotBoth (pilotAt [.requested, .informed, .persisted, .denied, .insisted, .advised]) first
        [false, false, false, true, false] := by
  decide +kernel

def advised : History :=
  pilotAt [.requested, .informed, .persisted, .denied, .insisted, .judged, .advised]

/-- An own-risk advisory leaves the closure and the refusal in place. -/
theorem own_risk :
    Both advised usable 1220 .failed ∧ Decided advised takeoff 1220 .refused ∧
      PilotBoth advised first [false, false, true, false, true] := by
  decide +kernel

def judgedOnce : History :=
  pilotAt [.requested, .informed, .persisted, .denied, .insisted, .judged]

/-! Restart of the exchange after a material change. -/

/-- A new exchange after the pilot's standing request. -/
def fresh : History :=
  [.informed, .persisted, .denied, .insisted, .judged].map (Event.pilot first)

/-- Reopening 4L changes its closure condition and the requests' dependency. -/
def reopenedEarly : History := judgedOnce ++ [.change operations 2, .change dependency4L 2]

/-- Reopening withdraws the permission and makes the information due again.  An advisory before a
new exchange is improper; the new information and persistence make the denial due; a complete
new exchange permits the advisory again. -/
theorem restart_on_reopening :
    PilotBoth reopenedEarly first [true, false, false, false, false] ∧
      PilotBoth (reopenedEarly ++ [.pilot first .advised]) first
        [true, false, false, true, false] ∧
      PilotBoth (reopenedEarly ++ [.pilot first .informed, .pilot first .persisted]) first
        [false, true, false, false, false] ∧
      PilotBoth (reopenedEarly ++ fresh) first [false, false, true, false, false] ∧
      PilotBoth (reopenedEarly ++ fresh ++ [.pilot first .advised]) first
        [false, false, true, false, true] := by
  decide +kernel

/-- Reclosing after a complete new exchange withdraws the permission again. -/
theorem restart_on_reclosing :
    PilotBoth (reopenedEarly ++ fresh ++ [.change operations 3, .change dependency4L 3]) first
      [true, false, false, false, false] := by
  decide +kernel

/-- A change of the active runway configuration reaches the request through its dependency.
Without the aggregate change, which the host assumption requires, the permission would stand. -/
theorem restart_on_configuration :
    PilotBoth (judgedOnce ++ [.change configuration 1, .change dependency4L 2]) first
        [true, false, false, false, false] ∧
      PilotBoth (judgedOnce ++ [.change configuration 1]) first
        [false, false, true, false, false] := by
  decide +kernel

/-- A change of the dependency that does not raise its version restarts the exchange and leaves
the dependency disordered.  A complete new exchange gains no permission until a change with a
greater version, after which a further exchange does. -/
theorem restart_out_of_order :
    PilotBoth (judgedOnce ++ [.change dependency4L 1]) first
        [true, false, false, false, false] ∧
      PilotBoth (judgedOnce ++ [.change dependency4L 1] ++ fresh) first
        [false, false, false, false, false] ∧
      PilotBoth (judgedOnce ++ [.change dependency4L 1] ++ fresh ++ [.change dependency4L 2] ++
        fresh) first [false, false, true, false, false] := by
  decide +kernel

/-- A judgment after a change, without new information, persistence, denial, and insistence,
permits nothing.  A request that was never made owes nothing after a change.  A change keeps the
record of an advisory already issued. -/
theorem restart_details :
    PilotBoth (judgedOnce ++ [.change operations 2, .change dependency4L 2, .pilot first .judged,
      .pilot first .advised]) first [true, false, false, true, false] ∧
      PilotBoth closed first [false, false, false, false, false] ∧
      PilotBoth (advised ++ [.change dependency4L 2]) first [true, false, false, false, true] := by
  decide +kernel

/-- A closure supplied as a report alone, which the host assumption excludes, would leave the
permission in place. -/
theorem closure_as_report :
    PilotBoth (judgedOnce ++ [.report usable ⟨3, 1, .negative, 1230, 2000, 1230⟩]) first
      [false, false, true, false, false] := by
  decide +kernel

/-! The active runway changes and surveillance is lost while duties remain. -/

def changed : History :=
  pilotAt [.requested, .informed] ++
  [.change configuration 1, .change dependency4L 2, .change surveillance 1]

/-- The configuration and surveillance changes invalidate braking and position, leave the
closure and its notice duty, and make the information to the pilot due again. -/
theorem change_with_duties :
    Both changed braking 1230 .unknown ∧ Both changed position 1230 .unknown ∧
      Both changed usable 1230 .failed ∧ Decided changed takeoff 1230 .refused ∧
      NoticeBoth changed closureNotice ⟨false, false, true, false⟩ ∧
      PilotBoth changed first [true, false, false, false, false] := by
  decide +kernel

/-! Stale reports, and the recovery that a new report completes. -/

/-- The recovery of the configuration, an exact repeat of the morning's braking report, a positive
report for the new version with revision 0, and a position report for the new version before
surveillance recovers. -/
def stale : History :=
  changed ++
  [.recover configuration 1,
   .report braking ⟨1, 0, .positive, 1100, 1300, 1100⟩,
   .report braking ⟨0, 1, .positive, 1100, 1300, 1235⟩,
   .report position ⟨2, 1, .positive, 1240, 1400, 1240⟩]

/-- The repeat and the report with revision 0 change nothing, so braking waits for a report,
which a fresh revision then supplies.  A report with revision 0 on an empty row is not
accepted either. -/
theorem stale_reports :
    Both stale braking 1240 .pending ∧ Both stale position 1245 .unknown ∧
      Both (stale ++ [.report braking ⟨2, 1, .positive, 1240, 1400, 1240⟩]) braking 1245 .met ∧
      Both [.report usable ⟨0, 0, .positive, 0, 2000, 0⟩] usable 10 .pending :=
  by decide +kernel

/-- A report for the new version that arrived before the recovery does not count after it, and
its retransmission after the recovery does not make it count. -/
theorem report_before_recovery :
    Both (changed ++ [.report braking ⟨2, 1, .positive, 1240, 1400, 1240⟩,
      .recover configuration 1]) braking 1245 .pending ∧
      Both (changed ++ [.report braking ⟨2, 1, .positive, 1240, 1400, 1240⟩,
        .recover configuration 1, .report braking ⟨2, 1, .positive, 1240, 1400, 1242⟩]) braking
        1245 .pending := by
  decide +kernel

def recovered : History :=
  stale ++
  [.report braking ⟨2, 1, .positive, 1240, 1400, 1240⟩,
   .recover surveillance 1,
   .report position ⟨3, 1, .positive, 1250, 1400, 1250⟩]

/-- After recovery and new reports both rows are met.  An older revision changes nothing, and a
fresh report for the superseded version leaves the row pending. -/
theorem stale_and_recovered :
    Both recovered braking 1255 .met ∧ Both recovered position 1255 .met ∧
      Both (recovered ++ [.report position ⟨1, 1, .negative, 1250, 1400, 1256⟩]) position 1257
        .met ∧
      Both (recovered ++ [.report braking ⟨5, 0, .positive, 1250, 1400, 1256⟩]) braking 1257
        .pending := by
  decide +kernel

/-- A report for a version not yet announced, a report with an empty lifetime, and a change that
does not raise the version each make the row inconsistent.  After the change that does not raise
the version, the row stays inconsistent through a greater version and its recovery until a fresh
report for that version. -/
theorem inconsistent_records :
    Both (recovered ++ [.report braking ⟨3, 2, .positive, 1250, 1400, 1250⟩]) braking 1255
        .inconsistent ∧
      Both (recovered ++ [.report braking ⟨3, 1, .positive, 1400, 1300, 1250⟩]) braking 1255
        .inconsistent ∧
      Both (recovered ++ [.change configuration 1]) braking 1255 .inconsistent ∧
      Both (recovered ++ [.change configuration 1, .change configuration 2]) braking 1255
        .inconsistent ∧
      Both (recovered ++ [.change configuration 1, .change configuration 2,
        .recover configuration 2]) braking 1255 .inconsistent ∧
      Both (recovered ++ [.change configuration 1, .change configuration 2,
        .recover configuration 2, .report braking ⟨3, 2, .positive, 1250, 1400, 1250⟩]) braking
        1255 .met := by
  decide +kernel

/-- A delayed change with a lower version after a settled greater one makes the row inconsistent.
It stays so while the condition is disordered, even after a recovery and a report for the
current version, and after a greater version and its recovery, until a fresh report for that
version settles it. -/
def delayed : History :=
  recovered ++
  [.change configuration 2, .recover configuration 2,
   .report braking ⟨3, 2, .positive, 1250, 1400, 1250⟩, .change configuration 1]

theorem delayed_change :
    Both (recovered ++ [.change configuration 2, .recover configuration 2,
      .report braking ⟨3, 2, .positive, 1250, 1400, 1250⟩]) braking 1255 .met ∧
      Both delayed braking 1255 .inconsistent ∧
      Both (delayed ++ [.recover configuration 2, .report braking ⟨4, 2, .positive, 1250, 1400,
        1251⟩]) braking 1255 .inconsistent ∧
      Both (delayed ++ [.change configuration 3]) braking 1255 .inconsistent ∧
      Both (delayed ++ [.change configuration 3, .recover configuration 3]) braking 1255
        .inconsistent ∧
      Both (delayed ++ [.change configuration 3, .recover configuration 3,
        .report braking ⟨4, 3, .positive, 1250, 1400, 1252⟩]) braking 1255 .met := by
  decide +kernel

/-! Settlement of a disorder, on a condition and two rows of their own. -/

def ramp : Nat := 9
def rampA : Row Nat := ⟨90, ramp⟩
def rampB : Row Nat := ⟨91, ramp⟩

/-- A settling report must have a fresh revision, follow a recovery, name the version current on
its arrival, and arrive while the condition is not disordered.  A negative report settles as well
as a positive one, settlement is per row, and a row without a report is disturbed too. -/
theorem settlement_rules :
    Both [.change ramp 2, .change ramp 1, .recover ramp 2,
      .report rampA ⟨1, 2, .positive, 0, 100, 0⟩, .change ramp 3] rampA 50 .inconsistent ∧
      Both [.change ramp 1, .change ramp 1, .change ramp 2,
        .report rampA ⟨1, 2, .positive, 0, 100, 0⟩] rampA 50 .inconsistent ∧
      Both [.change ramp 1, .change ramp 1, .change ramp 3, .recover ramp 3,
        .report rampA ⟨1, 2, .positive, 0, 100, 0⟩] rampA 50 .inconsistent ∧
      Both [.change ramp 1, .change ramp 1, .change ramp 2,
        .report rampA ⟨1, 2, .positive, 0, 100, 0⟩, .recover ramp 2,
        .report rampA ⟨1, 2, .positive, 0, 100, 0⟩] rampA 50 .inconsistent ∧
      Both [.change ramp 1, .change ramp 1, .change ramp 3, .recover ramp 3,
        .report rampA ⟨2, 3, .negative, 0, 100, 0⟩] rampA 50 .failed ∧
      Both [.change ramp 1, .change ramp 1, .change ramp 2, .recover ramp 2,
        .report rampA ⟨1, 2, .positive, 0, 100, 0⟩] rampA 50 .met ∧
      Both [.change ramp 1, .change ramp 1, .change ramp 2, .recover ramp 2,
        .report rampA ⟨1, 2, .positive, 0, 100, 0⟩] rampB 50 .inconsistent ∧
      Both [.change ramp 1, .change ramp 1, .change ramp 2] rampB 50 .inconsistent ∧
      Both [.change ramp 1, .change ramp 1, .change ramp 2, .recover ramp 2] rampB 50
        .inconsistent ∧
      Both [.change configuration 0] rampB 50 .pending := by
  decide +kernel

/-- A strictly lower version of the dependency restarts the exchange as well. -/
theorem lower_dependency :
    PilotBoth (judgedOnce ++ [.change dependency4L 0]) first
      [true, false, false, false, false] := by
  decide +kernel

/-! A new braking report from a pilot, received late, and its duties. -/

/-- The braking report arrives at 1260.  Its notice is received and copied, management cannot be
reached, the advisory opens, and a second pilot persists in a request for 4L. -/
def poor : History :=
  recovered ++
  [.report braking ⟨3, 1, .negative, 1240, 1340, 1260⟩,
   .notice brakingNotice .received, .notice brakingNotice .copied,
   .notice brakingNotice .unreachable,
   .advisory brakingAdvisory .opened,
   .pilot second .requested, .pilot second .informed, .pilot second .persisted]

/-- A query before the latest receipt answers unknown: the history holds a report that covers
1250 but was not yet received then. -/
theorem late_report :
    Both poor braking 1250 .unknown ∧ Both poor braking 1265 .failed ∧
      NoticeBoth poor brakingNotice ⟨false, true, true, true⟩ ∧
      AdvisoryBoth poor brakingAdvisory 1265 .due ∧
      AdvisoryBoth poor brakingAdvisory 1310 .overdue ∧
      PilotBoth poor second [false, true, false, false, false] := by
  decide +kernel

/-- An issue recorded before the advisory opened does not count. -/
theorem issue_before_opening :
    AdvisoryBoth (recovered ++ [.advisory brakingAdvisory (.issued 1250),
      .advisory brakingAdvisory .opened]) brakingAdvisory 1265 .due := by
  decide +kernel

/-- A query before the late report keeps its answer after the report arrives. -/
theorem answer_kept :
    (run (recovered ++ [.query braking 1250])).answers = [.met] ∧
      (run (recovered ++ [.query braking 1250] ++
        [.report braking ⟨3, 1, .negative, 1240, 1340, 1260⟩, .query braking 1265])).answers =
        [.met, .failed] := by
  decide +kernel

/-- A second report with the same revision and other contents makes the row inconsistent.  A
retransmission with the same contents changes nothing, whatever its receipt time. -/
theorem conflicting_revision :
    Both (poor ++ [.report braking ⟨3, 1, .positive, 1240, 1340, 1260⟩]) braking 1265
        .inconsistent ∧
      Both (poor ++ [.report braking ⟨3, 1, .negative, 1240, 1340, 1260⟩]) braking 1265
        .failed ∧
      Both (poor ++ [.report braking ⟨3, 1, .negative, 1240, 1340, 1290⟩]) braking 1265
        .failed := by
  decide +kernel

/-! Reopening. -/

/-- The NOTAM follows the unsuccessful attempt to reach management, the late advisory is issued,
and 4L reopens: a change of its closure condition and of the requests' dependency, the observed
recovery of the open state, and a positive report for it. -/
def reopened : History :=
  poor ++
  [.notice brakingNotice .notam, .advisory brakingAdvisory (.issued 1320),
   .change operations 2, .change dependency4L 3, .recover operations 2,
   .report usable ⟨3, 2, .positive, 1400, 1800, 1400⟩]

/-- The report makes 4L usable; without it the reopening change alone leaves usability pending.
The vehicles' report for the closed state no longer counts, the braking report has expired, the
relays and the confirmation and the late advisory remain, and the second pilot must be told the
new condition.  The takeoff is withheld. -/
theorem reopening :
    Both reopened usable 1410 .met ∧
      Both (poor ++ [.notice brakingNotice .notam, .advisory brakingAdvisory (.issued 1320),
        .change operations 2, .change dependency4L 3, .recover operations 2]) usable 1410
        .pending ∧
      Both reopened vehicles 1410 .pending ∧ Both reopened braking 1410 .unknown ∧
      Decided reopened takeoff 1410 .withheld ∧
      NoticeBoth reopened closureNotice ⟨false, false, true, false⟩ ∧
      NoticeBoth reopened brakingNotice ⟨false, true, true, false⟩ ∧
      AdvisoryBoth reopened brakingAdvisory 1310 .overdue ∧
      AdvisoryBoth reopened brakingAdvisory 1410 .late ∧
      PilotBoth (poor ++ [.notice brakingNotice .notam]) second
        [false, true, false, false, false] ∧
      PilotBoth reopened second [true, false, false, false, false] := by
  decide +kernel

def vehiclesClear : History :=
  reopened ++ [.report vehicles ⟨3, 2, .positive, 1405, 2000, 1405⟩]

/-- No required row has failed, but braking and position are unknown: the takeoff is
withheld. -/
theorem withheld : Decided vehiclesClear takeoff 1410 .withheld := by
  decide +kernel

def cleared : History :=
  vehiclesClear ++
  [.report braking ⟨4, 1, .positive, 1405, 1600, 1405⟩,
   .report position ⟨4, 1, .positive, 1405, 1600, 1405⟩]

/-- New braking and position reports make every required row met. -/
theorem all_clear : Decided cleared takeoff 1410 .eligible := by
  decide +kernel

/-- The second pilot completes a new exchange after the reopening. -/
def secondAgain : History :=
  cleared ++ [.informed, .persisted, .denied, .insisted, .judged].map (Event.pilot second)

/-- Reclosing 4L after the reopening withdraws usability until new evidence and withdraws the
second pilot's permission; the outstanding notice duties remain. -/
theorem reclosing :
    PilotBoth secondAgain second [false, false, true, false, false] ∧
      Both (secondAgain ++ [.change operations 3, .change dependency4L 4]) usable 1410
        .unknown ∧
      Decided (secondAgain ++ [.change operations 3, .change dependency4L 4]) takeoff 1410
        .withheld ∧
      NoticeBoth (secondAgain ++ [.change operations 3, .change dependency4L 4]) brakingNotice
        ⟨false, true, true, false⟩ ∧
      PilotBoth (secondAgain ++ [.change operations 3, .change dependency4L 4]) second
        [true, false, false, false, false] := by
  decide +kernel

end Demos.ATC.Conditions.Cases
