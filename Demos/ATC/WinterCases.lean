module

public import Demos.ATC.Winter

@[expose] public section

/-! Kernel examples of the winter runway evidence.  Runway 4L's plan is condition 1, whose
version 1 and version 2 have advisory deadlines 1300 and 1400, and the position determination
depends on surveillance, condition 3.  Usability and braking action are bound to the plan.  Each
example decides the specification's `Evidence`, and the computed test on the words of the host
that processed the history where it states one, with `decide +kernel`. -/

namespace Demos.ATC.Winter.Cases

open Conditions

def scenario : Scenario := ⟨1, fun v => 1200 + 100 * v⟩

def usable : Row UInt64 := ⟨10, 1⟩
def braking : Row UInt64 := ⟨11, 1⟩
def position : Row UInt64 := ⟨13, 3⟩

/-- A takeoff of the one aircraft visit: the position row, usability, and braking action. -/
def takeoff : Authorization UInt64 := ⟨position, [usable, braking]⟩

/-- An authorization without a plan row, to isolate the plan condition's own requirements. -/
def positionOnly : Authorization UInt64 := ⟨position, []⟩

abbrev History := List (Conditions.Event UInt64)

/-- The specification's evidence and the computed test agree on the stated answer. -/
abbrev Answer (h : History) (v : UInt64) (a : Authorization UInt64) (t : UInt64) (b : Bool) :
    Prop :=
  (Evidence scenario h v a t ↔ b = true) ∧ review (Host.ofHistory h) scenario v a t = b

def surveyed : History := [.report position ⟨1, 0, .positive, 1000, 1600, 1000⟩]

/-- The plan changes to version 1, its recovery is observed, and usability and braking action
are reported for it. -/
def plan1 : History :=
  surveyed ++ [.change 1 1, .recover 1 1, .report usable ⟨1, 1, .positive, 1100, 1500, 1100⟩,
    .report braking ⟨1, 1, .positive, 1100, 1500, 1100⟩]

/-- Version 1's report is received, copied, and relayed, and its advisory issued at 1150. -/
def done1 : History := plan1 ++ actions scenario 1 [.receipt, .copy, .relay, .issue 1150]

theorem version_one :
    Answer done1 1 takeoff 1200 true ∧ Answer plan1 1 takeoff 1200 false := by
  decide +kernel

/-! Prior notification and issue are insufficient for a new version. -/

/-- The plan changes to version 2, its recovery is observed, and fresh reports for it arrive. -/
def plan2 : History :=
  done1 ++ [.change 1 2, .recover 1 2, .report usable ⟨2, 2, .positive, 1210, 1500, 1210⟩,
    .report braking ⟨2, 2, .positive, 1210, 1500, 1210⟩]

/-- Right after the change, version 1 is not current, and version 2 lacks its recovery, fresh
rows, receipt, and issue.  After the recovery and fresh reports, the decision is eligible and
version 1's notice and advisory are complete and timely, and version 2 still lacks its own
receipt, copy, relay, and issue, which version 1's notification and issue do not supply. -/
theorem prior_insufficient :
    Answer (done1 ++ [.change 1 2]) 1 takeoff 1200 false ∧
    Answer (done1 ++ [.change 1 2]) 2 takeoff 1200 false ∧
    Answer plan2 1 takeoff 1230 false ∧ Answer plan2 2 takeoff 1230 false ∧
    Decides plan2 takeoff 1230 .eligible ∧ AdvisoryHolds plan2 (scenario.advisory 1) 1230 .timely ∧
    ¬ RelayDue plan2 (noticeOf 1) := by
  decide +kernel

/-! A timely issue at the deadline. -/

def atDeadline : History := plan2 ++ actions scenario 2 [.receipt, .copy, .relay, .issue 1400]

def afterDeadline : History := plan2 ++ actions scenario 2 [.receipt, .copy, .relay, .issue 1401]

/-- Version 2's deadline is 1400.  An issue at 1400 is timely from 1400 on, and before 1400 it has
not yet happened.  An issue at 1401 is late. -/
theorem deadline_inclusive :
    Answer atDeadline 2 takeoff 1400 true ∧ Answer atDeadline 2 takeoff 1399 false ∧
    AdvisoryHolds atDeadline (scenario.advisory 2) 1400 .timely ∧
    Answer afterDeadline 2 takeoff 1450 false ∧
    AdvisoryHolds afterDeadline (scenario.advisory 2) 1450 .late := by
  decide +kernel

/-! A late issue stays late after a timely issue for another version. -/

/-- Version 1's advisory is issued at 1350, after its deadline 1300.  Version 2's reports arrive
at 1360, and its advisory is issued at 1390. -/
def lateThenTimely : History :=
  plan1 ++ actions scenario 1 [.receipt, .copy, .relay, .issue 1350] ++
    [.change 1 2, .recover 1 2, .report usable ⟨2, 2, .positive, 1360, 1500, 1360⟩,
      .report braking ⟨2, 2, .positive, 1360, 1500, 1360⟩] ++
    actions scenario 2 [.receipt, .copy, .relay, .issue 1390]

/-- The record of version 1 keeps its late issue (status word 5) while version 2 passes the
current review.  Version 1 fails the review because it is not current. -/
theorem late_stays_late :
    AdvisoryHolds lateThenTimely (scenario.advisory 1) 1450 .late ∧
    record (Host.ofHistory lateThenTimely) scenario 1 1450 = [1, 0, 0, 0, 0, 5] ∧
    record (Host.ofHistory lateThenTimely) scenario 2 1450 = [1, 0, 0, 0, 0, 4] ∧
    Answer lateThenTimely 2 takeoff 1450 true ∧ Answer lateThenTimely 1 takeoff 1450 false := by
  decide +kernel

/-! Each blocking cause alone. -/

/-- The advisory is opened and issued, and copy and relay steps are recorded, but no receipt of
the notice: no duty is outstanding, and the evidence still fails. -/
def unreceived : History :=
  plan1 ++ [.notice (noticeOf 1) .copied, .notice (noticeOf 1) .relayed,
    .advisory (scenario.advisory 1) .opened, .advisory (scenario.advisory 1) (.issued 1150)]

/-- A relay before the receipt earns no credit. -/
def relayFirst : History := plan1 ++ actions scenario 1 [.relay, .receipt, .copy, .issue 1150]

def noRelay : History := plan1 ++ actions scenario 1 [.receipt, .copy, .issue 1150]

/-- No issue, and an issue before the opening. -/
def noIssue : History := plan1 ++ actions scenario 1 [.receipt, .copy, .relay]

def issueFirst : History :=
  plan1 ++ [.advisory (scenario.advisory 1) (.issued 1150)] ++
    actions scenario 1 [.receipt, .copy, .relay]

/-- Management could not be reached after the receipt.  A NOTAM and a later relay end the
duties of 3-3-1(d), and a NOTAM of version 2 ends nothing for version 1. -/
def unreachable : History :=
  plan1 ++ actions scenario 1 [.receipt, .copy, .unreachable, .issue 1150]

theorem blocks :
    Answer unreceived 1 takeoff 1200 false ∧ ¬ Received unreceived (noticeOf 1) ∧
    ¬ CopyDue unreceived (noticeOf 1) ∧ ¬ RelayDue unreceived (noticeOf 1) ∧
    ¬ NotamDue unreceived (noticeOf 1) ∧
    AdvisoryHolds unreceived (scenario.advisory 1) 1200 .timely ∧
    Answer relayFirst 1 takeoff 1200 false ∧ RelayDue relayFirst (noticeOf 1) ∧
    Answer noRelay 1 takeoff 1200 false ∧
    Answer noIssue 1 takeoff 1200 false ∧ AdvisoryHolds noIssue (scenario.advisory 1) 1200 .due ∧
    Answer issueFirst 1 takeoff 1200 false ∧
    Answer unreachable 1 takeoff 1200 false ∧ NotamDue unreachable (noticeOf 1) ∧
    RelayDue unreachable (noticeOf 1) ∧
    Answer (unreachable ++ actions scenario 1 [.notam]) 1 takeoff 1200 false ∧
    ¬ NotamDue (unreachable ++ actions scenario 1 [.notam]) (noticeOf 1) ∧
    Answer (unreachable ++ actions scenario 1 [.notam, .relay]) 1 takeoff 1200 true ∧
    Answer (unreachable ++ actions scenario 2 [.notam] ++ actions scenario 1 [.relay]) 1 takeoff
      1200 false := by
  decide +kernel

/-- A repeated change of the plan to version 1 disorders it, and a change without its observed
recovery leaves it unrecovered.  With only the position row required, each alone blocks. -/
theorem plan_blocks :
    Answer (done1 ++ [.change 1 1]) 1 positionOnly 1200 false ∧
    Disordered (done1 ++ [.change 1 1]) 1 ∧
    Decides (done1 ++ [.change 1 1]) positionOnly 1200 .eligible ∧
    Answer (surveyed ++ .change 1 1 :: actions scenario 1 [.receipt, .copy, .relay, .issue 1150])
      1 positionOnly 1200 false ∧
    Answer (surveyed ++ .change 1 1 :: .recover 1 1 ::
      actions scenario 1 [.receipt, .copy, .relay, .issue 1150]) 1 positionOnly 1200 true := by
  decide +kernel

/-- A notice with key 1 from a nonauthoritative source, an advisory with key 1 and another
deadline, and the actions of version 2 earn nothing for version 1. -/
theorem other_keys :
    Answer (plan1 ++ [.notice ⟨1, false, false⟩ .received, .notice ⟨1, false, false⟩ .copied,
      .notice ⟨1, false, false⟩ .relayed] ++ actions scenario 1 [.issue 1150] ++
      [.advisory (scenario.advisory 1) .opened, .advisory (scenario.advisory 1) (.issued 1150)])
      1 takeoff 1200 false ∧
    Answer (plan1 ++ actions scenario 1 [.receipt, .copy, .relay] ++
      [.advisory ⟨1, 1350⟩ .opened, .advisory ⟨1, 1350⟩ (.issued 1150)]) 1 takeoff 1200 false ∧
    Answer (plan1 ++ actions scenario 2 [.receipt, .copy, .relay, .issue 1150]) 1 takeoff 1200
      false := by
  decide +kernel

/-- After the change to version 2 and its observed recovery, with version 2's receipt, copy,
relay, and timely issue, the rows bound to the plan still hold version 1's reports, which are
stale: usability is pending, and the evidence fails for the takeoff and holds for an
authorization without plan rows. -/
def staleRows : History :=
  done1 ++ [.change 1 2, .recover 1 2] ++ actions scenario 2 [.receipt, .copy, .relay, .issue 1250]

theorem stale_rows :
    Answer staleRows 2 takeoff 1300 false ∧ Holds staleRows usable 1300 .pending ∧
    Answer staleRows 2 positionOnly 1300 true := by
  decide +kernel

/-! Plan changes and reports out of order. -/

/-- Change 2 arrives before change 1, which disorders the plan until change 3. -/
def swapped : History :=
  surveyed ++ [.change 1 2, .change 1 1, .recover 1 2,
    .report usable ⟨1, 2, .positive, 1210, 1500, 1210⟩,
    .report braking ⟨1, 2, .positive, 1210, 1500, 1210⟩] ++
    actions scenario 2 [.receipt, .copy, .relay, .issue 1250]

def settled : History :=
  swapped ++ [.change 1 3, .recover 1 3, .report usable ⟨2, 3, .positive, 1310, 1500, 1310⟩,
    .report braking ⟨2, 3, .positive, 1310, 1500, 1310⟩] ++
    actions scenario 3 [.receipt, .copy, .relay, .issue 1350]

/-- A report made for version 2 arrives before change 2: it is inconsistent until a fresh
revision replaces it. -/
def forward : History :=
  surveyed ++ [.report usable ⟨1, 2, .positive, 1100, 1500, 1100⟩, .change 1 2, .recover 1 2,
    .report braking ⟨1, 2, .positive, 1110, 1500, 1110⟩] ++
    actions scenario 2 [.receipt, .copy, .relay, .issue 1250]

/-- Reports made for version 2 arrive before its observed recovery: they do not count. -/
def early : History :=
  surveyed ++ [.change 1 2, .report usable ⟨1, 2, .positive, 1110, 1500, 1110⟩,
    .report braking ⟨1, 2, .positive, 1110, 1500, 1110⟩, .recover 1 2] ++
    actions scenario 2 [.receipt, .copy, .relay, .issue 1250]

theorem out_of_order :
    Answer swapped 2 takeoff 1300 false ∧ Disordered swapped 1 ∧
    Answer settled 3 takeoff 1400 true ∧ Answer settled 2 takeoff 1400 false ∧
    Answer forward 2 takeoff 1300 false ∧ Holds forward usable 1300 .inconsistent ∧
    Answer (forward ++ [.report usable ⟨2, 2, .positive, 1260, 1500, 1260⟩]) 2 takeoff 1300
      true ∧
    Answer early 2 takeoff 1300 false ∧ Holds early usable 1300 .pending := by
  decide +kernel

/-! An earlier missed deadline in the query of an earlier version. -/

/-- Version 1's report is received, copied, and relayed, and its advisory is never issued.
Version 2 is complete, with reports at 1310 and an issue at 1350. -/
def overdue1 : History :=
  plan1 ++ actions scenario 1 [.receipt, .copy, .relay] ++
    [.change 1 2, .recover 1 2, .report usable ⟨2, 2, .positive, 1310, 1500, 1310⟩,
      .report braking ⟨2, 2, .positive, 1310, 1500, 1310⟩] ++
    actions scenario 2 [.receipt, .copy, .relay, .issue 1350]

/-- The query of version 1 at 1400 reports its advisory overdue (status word 3), while version 2
passes the current review. -/
theorem earlier_overdue :
    AdvisoryHolds overdue1 (scenario.advisory 1) 1400 .overdue ∧
    record (Host.ofHistory overdue1) scenario 1 1400 = [1, 0, 0, 0, 0, 3] ∧
    Answer overdue1 2 takeoff 1400 true ∧ Answer overdue1 1 takeoff 1400 false := by
  decide +kernel

/-- Version 2's actions after version 1's evidence leave it unchanged at the same query time. -/
theorem later_other :
    Answer (done1 ++ actions scenario 2 [.receipt, .unreachable, .issue 9999]) 1 takeoff 1200
      true := by
  decide +kernel

end Demos.ATC.Winter.Cases
