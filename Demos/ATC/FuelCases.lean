module

public import Demos.ATC.FuelProof

@[expose] public section

/-! Cases of the duties of 139.321, checked by kernel evaluation.  Times are day numbers on a scale
that the caller chooses, with day 0 the first day of a calendar month, and every deadline is the
caller's: the last day of 3 consecutive months, of 12 or 24 consecutive calendar months, of 90
days, or of an immediate action.  Each case states the words that the calls return and the
specification's findings.  Two tenant fueling agents, A and B, operate on the airport. -/

namespace Demos.ATC.Fuel.Cases

/-- The words of a chain of calls from the chain words `s`. -/
def chainCalls (now : UInt64) : UInt64 × UInt64 × UInt64 → List Interval →
    List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
  | _, [] => []
  | (e, k, w), i :: is =>
    let r := interval e k w i.duty.code i.start i.deadline i.act.status i.act.time
      i.trainer.code now
    r :: chainCalls now (r.1, r.2.1, r.2.2.1) is

/-- Agent A's inspections under (d): the first 3 consecutive months end on day 89, an inspection
on day 80, the next 3 months end on day 170 and the inspection falls on that day, and the third
interval is open on day 250. -/
def inspectionsA : List Interval :=
  [⟨.inspection, 0, 89, .done 80, .unknown⟩, ⟨.inspection, 80, 170, .done 170, .unknown⟩,
    ⟨.inspection, 170, 261, .outstanding, .unknown⟩]

/-- Agent B's inspections: the first inspection on day 95, after its deadline of day 89, then an
inspection in time, and an open interval whose deadline of day 260 has not passed. -/
def inspectionsB : List Interval :=
  [⟨.inspection, 0, 89, .done 95, .unknown⟩, ⟨.inspection, 95, 185, .done 150, .unknown⟩,
    ⟨.inspection, 150, 260, .outstanding, .unknown⟩]

/-- Agent A is up to date with an open interval, and agent B's late first inspection leaves its
chain failed although the later inspection is in time and the current interval is pending. -/
theorem inspections :
    chainCalls 250 (0, 1, 0) inspectionsA =
        [(80, 1, 1, 1, 0), (170, 1, 1, 1, 0), (0, 0, 2, 2, 0)] ∧
      (Chain.run ⟨some 0, none⟩ inspectionsA 250).worst = some .pending ∧
      chainCalls 250 (0, 1, 0) inspectionsB =
        [(95, 1, 4, 4, 0), (150, 1, 4, 1, 0), (0, 0, 4, 2, 0)] ∧
      (Chain.run ⟨some 0, none⟩ inspectionsB 250).worst = some .failed := by
  decide +kernel

/-- An action on its deadline is met and one a day later fails; an outstanding action is pending
on the deadline and fails a day later; for every recurring duty. -/
theorem deadline_boundaries :
    [Duty.inspection, .confirmation, .supervisorRecurrent, .employeeInitial,
      .employeeRecurrent].all (fun d =>
      let train : Evidence := if decide d.Training then .yes else .unknown
      decide ((⟨d, 0, 89, .done 89, train⟩ : Interval).call ⟨some 0, none⟩ 100 =
          (89, 1, 1, 1, if decide d.Training then 1 else 0) ∧
        (⟨d, 0, 89, .done 90, train⟩ : Interval).call ⟨some 0, none⟩ 100 =
          (90, 1, 4, 4, if decide d.Training then 1 else 0) ∧
        (⟨d, 0, 89, .outstanding, .unknown⟩ : Interval).call ⟨some 0, none⟩ 89 = (0, 0, 2, 2, 0) ∧
        (⟨d, 0, 89, .outstanding, .unknown⟩ : Interval).call ⟨some 0, none⟩ 90 =
          (0, 0, 4, 4, 0))) := by
  decide +kernel

/-- Three consecutive months from July 1 end on September 30, 91 days later: an inspection on day
91 meets the caller's deadline, although it is more than 90 days after the start. -/
theorem three_months_not_ninety_days :
    (⟨.inspection, 0, 91, .done 91, .unknown⟩ : Interval).finding ⟨some 0, none⟩ 100 = .met ∧
      (⟨.inspection, 0, 91, .done 91, .unknown⟩ : Interval).call ⟨some 0, none⟩ 100 =
        (91, 1, 1, 1, 0) := by
  decide +kernel

/-- An interval that does not start at the previous action is inconsistent evidence, and so is a
contradictory action or record holding. -/
theorem broken_chain :
    (⟨.inspection, 81, 170, .done 150, .unknown⟩ : Interval).call ⟨some 80, some .met⟩ 200 =
      (150, 1, 6, 6, 0) ∧
    (⟨.inspection, 0, 89, .inconsistent, .unknown⟩ : Interval).call ⟨some 0, none⟩ 100 =
      (0, 0, 6, 6, 0) ∧
    (⟨.inspection, 444, .inconsistent⟩ : Record).call 500 = 6 := by
  decide +kernel

/-- Agent A's written confirmations under (f), with an unknown second confirmation, and records
kept until day 444: held on the last day is pending and held a day later is met; disposed of on
the last day fails and a day later is met.  A record that was never made is reported as disposed
of at the time of its action. -/
theorem confirmations_and_records :
    chainCalls 500 (0, 1, 0)
        [⟨.confirmation, 0, 364, .done 300, .unknown⟩, ⟨.confirmation, 300, 664, .unknown,
          .unknown⟩] = [(300, 1, 1, 1, 0), (0, 0, 5, 5, 0)] ∧
      (⟨.inspection, 444, .held⟩ : Record).call 444 = 2 ∧
      (⟨.inspection, 444, .held⟩ : Record).call 445 = 1 ∧
      (⟨.confirmation, 444, .disposed 444⟩ : Record).call 500 = 4 ∧
      (⟨.confirmation, 444, .disposed 445⟩ : Record).call 500 = 1 ∧
      (⟨.inspection, 444, .unknown⟩ : Record).call 500 = 5 := by
  decide +kernel

/-- Supervisors who start duties on day 100, with the 90 days ending on day 189.  S1 completed the
course on day 90, before initial duty; S2 was enrolled when duties began and is still in the
course on day 150; S3 was not enrolled and has not completed it. -/
def s1 : Supervisor := ⟨100, 189, .unknown, .done 90⟩
def s2 : Supervisor := ⟨100, 189, .yes, .outstanding⟩
def s3 : Supervisor := ⟨100, 189, .no, .outstanding⟩

/-- Agent A's supervisors S1 and S2 give completion met; agent B's only supervisor S2 gives
enrolled only, with S2's provision pending; S3 alone gives failed.  The calls fold the
completion finding from 4. -/
theorem supervisors :
    s1.call .failed 150 = (1, 1) ∧ s2.call .met 150 = (2, 1) ∧
      completion [s1, s2] 150 = .met ∧
      s2.call .failed 150 = (2, 3) ∧ completion [s2] 150 = .enrolledOnly ∧
      s2.provision 150 = .pending ∧
      s3.call .failed 150 = (4, 4) ∧ completion [s3] 150 = .failed ∧
      completion [s2, s3] 150 = .enrolledOnly := by
  decide +kernel

/-- The 90 days: completion on day 189 meets the provision of an enrolled supervisor and on day
190 fails it; an outstanding course is pending on day 189 and fails on day 190; before duties
begin it is pending whatever the enrollment; completion within the 90 days without enrollment
fails the provision, while the supervisor counts as completed for the agent.  After the 90 days an
outstanding or late course fails whatever the enrollment, which is then not read; completion on the
day duties begin counts as before them; one day after the start an enrolled supervisor counts as
enrolled only.  Missing and contradictory evidence of completion or enrollment give unknown and
inconsistent findings, and a completed supervisor already counted keeps the agent's finding met. -/
theorem ninety_days :
    (⟨100, 189, .yes, .done 189⟩ : Supervisor).provision 200 = .met ∧
      (⟨100, 189, .yes, .done 190⟩ : Supervisor).provision 200 = .failed ∧
      (⟨100, 189, .yes, .outstanding⟩ : Supervisor).provision 189 = .pending ∧
      (⟨100, 189, .yes, .outstanding⟩ : Supervisor).provision 190 = .failed ∧
      (⟨100, 189, .unknown, .outstanding⟩ : Supervisor).provision 100 = .pending ∧
      (⟨100, 189, .no, .done 150⟩ : Supervisor).provision 200 = .failed ∧
      (⟨100, 189, .no, .done 150⟩ : Supervisor).call .failed 200 = (4, 1) ∧
      (⟨100, 189, .unknown, .outstanding⟩ : Supervisor).call .failed 150 = (5, 5) ∧
      (⟨100, 189, .unknown, .outstanding⟩ : Supervisor).call .failed 300 = (4, 4) ∧
      (⟨100, 189, .unknown, .done 250⟩ : Supervisor).call .failed 300 = (4, 1) ∧
      (⟨100, 189, .unknown, .done 100⟩ : Supervisor).call .failed 300 = (1, 1) ∧
      (⟨100, 189, .yes, .done 101⟩ : Supervisor).call .failed 300 = (1, 1) ∧
      (⟨100, 189, .unknown, .outstanding⟩ : Supervisor).call .failed 100 = (2, 4) ∧
      (⟨100, 189, .yes, .outstanding⟩ : Supervisor).call .failed 101 = (2, 3) ∧
      (⟨100, 189, .unknown, .unknown⟩ : Supervisor).call .met 150 = (5, 1) ∧
      (⟨100, 189, .yes, .unknown⟩ : Supervisor).call .failed 150 = (5, 5) ∧
      (⟨100, 189, .unknown, .inconsistent⟩ : Supervisor).call .failed 150 = (6, 6) ∧
      (⟨100, 189, .inconsistent, .outstanding⟩ : Supervisor).call .failed 150 = (6, 6) := by
  decide +kernel

/-- S1's recurrent instruction under (e)(1) from the completion on day 90, with 24 consecutive
calendar months ending on day 819, given on day 800, and the next interval open. -/
theorem supervisor_recurrent :
    chainCalls 900 (90, 1, 0)
        [⟨.supervisorRecurrent, 90, 819, .done 800, .unknown⟩,
          ⟨.supervisorRecurrent, 800, 1529, .outstanding, .unknown⟩] =
      [(800, 1, 1, 1, 0), (0, 0, 2, 2, 0)] := by
  decide +kernel

/-- Employees under (e)(2), assigned on day 0 with initial training due by day 10.  E1 was trained
on day 9 by a qualified supervisor and is due for recurrent instruction by day 739.  E2 was trained
on day 9 by a trainer who was not qualified, which does not count: on day 300 the initial training
has failed, and on day 5 it is still pending. -/
theorem employees :
    chainCalls 300 (0, 1, 0)
        [⟨.employeeInitial, 0, 10, .done 9, .yes⟩,
          ⟨.employeeRecurrent, 9, 739, .outstanding, .unknown⟩] =
      [(9, 1, 1, 1, 1), (0, 0, 2, 2, 0)] ∧
      chainCalls 300 (0, 1, 0) [⟨.employeeInitial, 0, 10, .done 9, .no⟩] = [(0, 0, 4, 4, 4)] ∧
      chainCalls 5 (0, 1, 0) [⟨.employeeInitial, 0, 10, .done 3, .no⟩] = [(0, 0, 2, 2, 4)] := by
  decide +kernel

/-- E3's trainer is unknown, and E4's trainer evidence is contradictory, for trainings in time. -/
theorem employee_evidence :
    chainCalls 300 (0, 1, 0) [⟨.employeeInitial, 0, 10, .done 9, .unknown⟩] =
        [(0, 0, 5, 5, 5)] ∧
      chainCalls 100 (0, 1, 0) [⟨.employeeInitial, 0, 89, .done 50, .inconsistent⟩] =
        [(0, 0, 6, 6, 6)] := by
  decide +kernel

/-- A training on day 20, after its deadline of day 10, fails whatever the trainer evidence, and
the same training in an interval that does not start where the chain expects is inconsistent. -/
theorem late_training :
    chainCalls 300 (0, 1, 0) [⟨.employeeInitial, 0, 10, .done 20, .unknown⟩] =
        [(0, 0, 4, 4, 5)] ∧
      chainCalls 300 (0, 1, 0) [⟨.employeeInitial, 0, 10, .done 20, .inconsistent⟩] =
        [(0, 0, 4, 4, 6)] ∧
      chainCalls 300 (5, 1, 0) [⟨.employeeInitial, 0, 10, .done 20, .unknown⟩] =
        [(0, 0, 6, 6, 5)] := by
  decide +kernel

/-- Recurrent instruction of an employee by a trainer who was not qualified does not count: it
fails after the deadline of day 739 and is pending before it. -/
theorem recurrent_trainer :
    chainCalls 800 (9, 1, 1) [⟨.employeeRecurrent, 9, 739, .done 700, .no⟩] =
        [(0, 0, 4, 4, 4)] ∧
      chainCalls 700 (9, 1, 1) [⟨.employeeRecurrent, 9, 739, .done 600, .no⟩] =
        [(0, 0, 2, 2, 4)] := by
  decide +kernel

/-- The ranks of a chain: an unknown interval after a met one leaves the chain unknown, an
unknown interval after an inconsistent one leaves it inconsistent, and an unknown interval after
a pending one makes it unknown. -/
theorem chain_ranks :
    chainCalls 100 (0, 1, 0) [⟨.inspection, 0, 89, .done 50, .unknown⟩,
        ⟨.inspection, 50, 140, .unknown, .unknown⟩] = [(50, 1, 1, 1, 0), (0, 0, 5, 5, 0)] ∧
      chainCalls 100 (0, 1, 0) [⟨.inspection, 0, 89, .inconsistent, .unknown⟩,
        ⟨.inspection, 60, 150, .unknown, .unknown⟩] = [(0, 0, 6, 6, 0), (0, 0, 6, 5, 0)] ∧
      chainCalls 100 (0, 1, 0) [⟨.inspection, 0, 189, .outstanding, .unknown⟩,
        ⟨.inspection, 60, 150, .unknown, .unknown⟩] = [(0, 0, 2, 2, 0), (0, 0, 5, 5, 0)] := by
  decide +kernel

/-- Incidents under (g) on day 130.  I1: corrective action required on day 110 by its deadline of
day 120, correctable, so no notice is due.  I2: not correctable within a reasonable time, and the
notice due by day 125 is still outstanding.  I3: correctability unknown, the corrective action
outstanding after its deadline, and notice given in time.  I4: an exception to corrective action leaves the notice due.  Further incidents give unknown and contradictory correctability, and a
notice given two days late, and a notice in time with contradictory correctability. -/
theorem incidents :
    (⟨false, ⟨120, .done 110⟩, .yes, ⟨0, .unknown⟩⟩ : Incident).call 130 = (1, 0) ∧
      (⟨false, ⟨120, .done 110⟩, .no, ⟨125, .outstanding⟩⟩ : Incident).call 130 = (1, 4) ∧
      (⟨false, ⟨120, .outstanding⟩, .unknown, ⟨125, .done 121⟩⟩ : Incident).call 130 = (4, 1) ∧
      (⟨true, ⟨0, .unknown⟩, .no, ⟨125, .outstanding⟩⟩ : Incident).call 130 = (0, 4) ∧
      (⟨true, ⟨0, .unknown⟩, .yes, ⟨0, .unknown⟩⟩ : Incident).call 130 = (0, 0) ∧
      (⟨false, ⟨120, .done 110⟩, .unknown, ⟨125, .outstanding⟩⟩ : Incident).call 124 = (1, 5) ∧
      (⟨false, ⟨120, .done 110⟩, .inconsistent, ⟨125, .outstanding⟩⟩ : Incident).call 130 =
        (1, 6) ∧
      (⟨false, ⟨120, .done 110⟩, .no, ⟨125, .done 127⟩⟩ : Incident).call 130 = (1, 4) ∧
      (⟨false, ⟨120, .done 110⟩, .inconsistent, ⟨125, .done 121⟩⟩ : Incident).call 130 =
        (1, 1) := by
  decide +kernel

def allYes : Program :=
  ⟨⟨true, true, true, true⟩, ⟨.yes, .yes, .yes, .yes⟩,
    ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩, ⟨.yes, .yes, .yes⟩⟩

/-- Every item met but fire safety in mobile fuelers, which is unknown. -/
def oneUnknown : Program :=
  ⟨⟨true, true, true, true⟩, ⟨.yes, .yes, .yes, .yes⟩,
    ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .unknown, .yes, .yes⟩, ⟨.yes, .yes, .yes⟩⟩

/-- Cargo without fuel: only the items of (a) apply. -/
def fuelOff : Program :=
  ⟨⟨true, false, false, false⟩, ⟨.yes, .no, .unknown, .inconsistent⟩,
    ⟨.unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown,
      .unknown, .unknown⟩, ⟨.unknown, .unknown, .unknown⟩⟩

/-- Fuel with the holder acting as the only fueling agent: the requirement on other agents does
not apply, and the holder's own compliance fails. -/
def holderOnly : Program :=
  ⟨⟨false, true, true, false⟩, ⟨.unknown, .unknown, .unknown, .unknown⟩,
    ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩, ⟨.no, .unknown, .yes⟩⟩

def noCargo : Program :=
  ⟨⟨false, true, false, true⟩, ⟨.unknown, .unknown, .unknown, .unknown⟩,
    ⟨.yes, .yes, .yes, .yes, .no, .yes, .yes, .unknown, .yes, .yes, .inconsistent⟩,
    ⟨.unknown, .yes, .yes⟩⟩

/-- A holder that handles regulated cargo and fuel and acts as a fueling agent beside other agents,
with every item met, and with one item unknown; and a holder without cargo that does not act as an
agent, with bonding failed, fire safety in fuel farms unknown, and the fire code inconsistent. -/
theorem programs :
    allYes.call = (2573485501354569, 8) ∧ allYes.AllMet ∧ oneUnknown.call.2 = 2 ∧
      ¬ oneUnknown.AllMet ∧ oneUnknown.finding .mobileFireSafety = .unknown ∧
      noCargo.call = (2560325771890688, 7) ∧ noCargo.finding .bonding = .failed ∧
      noCargo.finding .farmFireSafety = .unknown ∧ noCargo.finding .fireCode = .inconsistent ∧
      noCargo.finding .cargoProcedures = .notApplicable ∧
      noCargo.finding .holderCompliance = .notApplicable ∧
      fuelOff.call = (3425, 7) ∧ fuelOff.finding .surveillance = .notApplicable ∧
      holderOnly.call = (2397563640909824, 1) ∧
      holderOnly.finding .agentRequirement = .notApplicable ∧
      holderOnly.finding .holderCompliance = .failed := by
  decide +kernel

/-- Malformed words: a holder acting as an agent without fuel, evidence for an item that does not
apply, a state word 7 after a malformed interval, a duty word 6, an action before its interval, a
trainer word for an inspection, a completion word 2, an unknown enrollment tag,
an excepted corrective requirement with an action, notice words for a correctable incident, a record kind
3, and a record disposed of after `now`. -/
theorem malformed :
    program 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = (0, 0) ∧
      program 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = (0, 0) ∧
      interval 0 0 7 1 0 89 2 80 0 100 = (0, 0, 7, 7, 7) ∧
      interval 0 1 0 6 0 89 2 80 0 100 = (0, 0, 7, 7, 7) ∧
      interval 10 1 0 1 10 89 2 9 0 100 = (0, 0, 7, 7, 7) ∧
      interval 0 1 0 1 0 89 2 80 1 100 = (0, 0, 7, 7, 7) ∧
      supervisor 2 100 189 1 1 0 150 = (7, 7) ∧ supervisor 4 100 189 4 2 90 150 = (7, 7) ∧
      incident 1 0 120 2 110 0 0 0 130 = (7, 7) ∧ incident 0 1 120 2 110 125 1 0 130 = (7, 7) ∧
      record 3 444 1 0 500 = 7 ∧ record 1 444 2 501 500 = 7 := by
  decide +kernel

end Demos.ATC.Fuel.Cases
