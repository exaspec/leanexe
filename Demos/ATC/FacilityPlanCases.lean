module

public import Demos.ATC.FacilityPlan

@[expose] public section

/-! Kernel cases that separate the actors and the timing of the findings.  Each case decides the
word functions with `decide`, and the `_spec` theorems of `Demos.ATC.FacilityPlan` make each code
the `verdict` of its proposition. -/

namespace Demos.ATC.FacilityPlan.Cases

/-- The tower supervisor selects the active runway (met), a delegated position needs the
delegation directive, and another person fails.  The same supervisor, as air traffic control
(actor 3), has no authority to open or reopen a runway, while airport management (1) and the
military operations office (2) do.  An aircraft or pilot report (4), no named actor (0), and
another party (5) fail, and actor word 6 is malformed. -/
theorem actors :
    (selection 1 1 0 0 0 0 0 1).a = 1 ∧ (selection 2 2 1 0 0 0 0 1).a = 1 ∧
    (selection 3 2 0 0 0 0 0 1).a = 2 ∧ (selection 4 3 1 0 0 0 0 1).a = 2 ∧
    (authority 5 3).a = 2 ∧ (authority 6 1).a = 1 ∧ (authority 7 2).a = 1 ∧
    (authority 8 4).a = 2 ∧ (authority 9 0).a = 2 ∧ (authority 10 5).a = 2 ∧
    (authority 11 6).a = 0 := by
  decide

/-- For a covered area of nonvisibility, coordination with airport management without a letter to
airmen fails the letter finding, and a letter without prior coordination fails the coordination
finding.  Both are met when the manager coordinated and then issued the letter, and outside a
covered area, and an issued word 2 is malformed also there.  A refresher (training kind 2) that was
not delivered before this winter fails, a training program (kind 1) delivered in time with every
subject is met, and a refresher that leaves out icing conditions fails.  A facility that did not
revert to strips at a loss of backup while a waiver is in effect fails, and a loss of backup
without a waiver requires nothing.  A waiver by someone other than the facility manager fails. -/
theorem timing :
    nonvisibility 1 1 1 1 = ⟨1, 1, 1⟩ ∧ nonvisibility 2 1 1 0 = ⟨2, 1, 2⟩ ∧
    nonvisibility 3 1 0 1 = ⟨3, 2, 1⟩ ∧ nonvisibility 4 0 0 0 = ⟨4, 1, 1⟩ ∧
    nonvisibility 5 0 0 2 = ⟨5, 0, 0⟩ ∧
    (deiceTraining 6 1 2 1 1 1 1).a = 1 ∧ (deiceTraining 7 1 2 0 1 1 1).a = 2 ∧
    (deiceTraining 8 1 1 1 1 1 1).a = 1 ∧ (deiceTraining 9 1 2 1 1 0 1).a = 2 ∧
    (reversion 10 1 1 0).a = 2 ∧ (reversion 11 1 1 1).a = 1 ∧ (reversion 12 0 1 0).a = 1 ∧
    (waiver 13 1 0 1 1 1 1 1).a = 2 ∧ (waiver 14 1 1 1 1 1 1 1).a = 1 := by
  decide

/-- Under an operator's request, traffic management must release a treated aircraft unless an
applicable ground stop is in effect.  During a stop the finding is met whether or not the
aircraft was released: it requires no release then and grants none.  The operator's compliance
with an expected departure clearance time is a separate finding, and without a request neither
applies. -/
theorem release :
    (deiceRelease 1 1 0 0 1 0 1 0 0).b = 1 ∧ (deiceRelease 2 1 0 0 1 0 0 0 0).b = 2 ∧
    (deiceRelease 3 1 0 0 1 1 0 0 0).b = 1 ∧ (deiceRelease 4 1 0 0 1 1 1 0 0).b = 1 ∧
    (deiceRelease 5 1 1 0 1 0 1 0 0).a = 2 ∧ (deiceRelease 5 1 1 0 1 0 1 0 0).b = 1 ∧
    (deiceRelease 6 0 1 0 1 0 0 0 0).a = 1 ∧ (deiceRelease 6 0 1 0 1 0 0 0 0).b = 1 := by
  decide

/-- A report for airport 10, runway 4, change 7, action open is ready with airport management as
actor.  A wrong airport, runway, change number, or action fails the match, an air traffic control
actor fails the authority, and an action word 3 is malformed. -/
theorem readiness :
    (report 1 10 4 7 1 10 4 7 1).a = 1 ∧ (authority 1 1).a = 1 ∧
    (report 2 10 4 7 1 11 4 7 1).a = 2 ∧ (report 3 10 4 7 1 10 5 7 1).a = 2 ∧
    (report 4 10 4 7 1 10 4 8 1).a = 2 ∧ (report 5 10 4 7 1 10 4 7 2).a = 2 ∧
    (authority 6 3).a = 2 ∧ (report 7 10 4 7 1 10 4 7 3).a = 0 := by
  decide

/-- A relevant suggested item left out is a recommendation not followed (code 2), while a missing
opening and closing checklist fails a requirement.  The agreement items 9 to 11 (barriers or
visual aids, usable portions, NOTAM information) and the other content of item 12 are advisory
like the checklist items, and item tags 0 and 13 are malformed.  A Boolean word 2 in a position
that is irrelevant at the other words is malformed. -/
theorem recommendations :
    (suggestion 1 2 1 0).a = 2 ∧ (suggestion 2 9 0 0).a = 1 ∧ (suggestion 7 9 1 0).a = 2 ∧
    (suggestion 8 10 1 1).a = 1 ∧ (suggestion 9 11 1 0).a = 2 ∧ (suggestion 10 12 1 0).a = 2 ∧
    (suggestion 11 0 0 0).a = 0 ∧ (suggestion 12 13 0 0).a = 0 ∧
    (opening 3 1 1 1 1 0 1 1 1).b = 2 ∧ (opening 4 1 1 1 1 1 1 1 1).b = 1 ∧
    (deiceAdvice 5 1 0 0 0 0).a = 2 ∧ (deicePlan 6 0 0 0 0 0 0 0 2).a = 0 := by
  decide

/-- An exemption from traffic initiatives granted because of deicing alone fails with or without
a request, a plan in which air traffic control is the trigger must be submitted for approval, and
the items of 10-1-12(c), the gate hold advice included, hold without a request.  The facility
manager's and the center manager's participation, the annual review, and the plan's content are
separate findings.  The briefing and directive of a surface movement plan apply only where a local
plan exists, and the hold lines only where the zone applies. -/
theorem scope :
    (deiceCapacity 1 0 0 0 1).b = 2 ∧ (deiceCapacity 13 1 0 0 1).b = 2 ∧
    (deiceCapacity 2 1 1 0 0).a = 2 ∧ (deiceCapacity 3 0 1 0 0).a = 1 ∧
    (deicePlan 4 1 1 1 1 1 1 1 0).e = 2 ∧ (deicePlan 5 1 1 1 1 1 1 0 0).e = 1 ∧
    (deicePlan 14 1 0 1 1 1 1 0 0).a = 2 ∧ (deicePlan 14 1 0 1 1 1 1 0 0).b = 1 ∧
    (deicePlan 15 1 1 0 1 1 1 0 0).a = 1 ∧ (deicePlan 15 1 1 0 1 1 1 0 0).b = 2 ∧
    deicePlan 6 0 0 0 0 0 0 0 0 = ⟨6, 1, 1, 1, 1, 1⟩ ∧
    (deicePlan 16 1 1 1 0 1 1 0 0).c = 2 ∧ (deicePlan 16 1 1 1 0 1 1 0 0).d = 1 ∧
    (deicePlan 17 1 1 1 1 0 1 0 0).c = 1 ∧ (deicePlan 17 1 1 1 1 0 1 0 0).d = 2 ∧
    (deiceAdvice 18 0 0 0 1 0).b = 1 ∧ (deiceAdvice 19 0 0 1 1 0).b = 2 ∧
    deiceEvent 7 0 1 0 0 1 0 = ⟨7, 1, 1, 1⟩ ∧ deiceEvent 8 1 1 0 0 1 0 = ⟨8, 2, 2, 2⟩ ∧
    (smgcs 9 0 0 0 0 0).b = 1 ∧ (smgcs 10 0 0 1 0 0).b = 2 ∧ (smgcs 10 0 0 1 0 0).c = 2 ∧
    (pofz 11 0 0 0 1 0).b = 1 ∧ (pofz 12 1 1 1 1 0).b = 2 := by
  decide

/-- Under a request, the facility's coordination of an event's time with the en route center's
traffic management unit and that unit's forwarding to the command center are separate findings,
for the expected start (event 1), the actual start (2), and the end (3).  The rate balance is the
third finding.  Event tags 0 and 4 are malformed, and so is a forwarded word 2 without a
request. -/
theorem notices :
    deiceEvent 1 1 1 1 0 0 0 = ⟨1, 1, 2, 1⟩ ∧ deiceEvent 2 1 1 0 1 0 0 = ⟨2, 2, 1, 1⟩ ∧
    deiceEvent 3 1 2 1 0 0 0 = ⟨3, 1, 2, 1⟩ ∧ deiceEvent 4 1 2 0 1 0 0 = ⟨4, 2, 1, 1⟩ ∧
    deiceEvent 5 1 3 1 0 0 0 = ⟨5, 1, 2, 1⟩ ∧ deiceEvent 6 1 3 0 1 0 0 = ⟨6, 2, 1, 1⟩ ∧
    deiceEvent 7 1 3 1 1 1 1 = ⟨7, 1, 1, 1⟩ ∧ deiceEvent 8 1 1 1 1 1 0 = ⟨8, 1, 1, 2⟩ ∧
    deiceEvent 9 1 0 1 1 0 0 = ⟨9, 0, 0, 0⟩ ∧ deiceEvent 10 1 4 1 1 0 0 = ⟨10, 0, 0, 0⟩ ∧
    deiceEvent 11 0 1 0 2 0 0 = ⟨11, 0, 0, 0⟩ := by
  decide

#print axioms actors
#print axioms timing
#print axioms release
#print axioms readiness
#print axioms recommendations
#print axioms scope
#print axioms notices
#print axioms Demos.ATC.FacilityPlan.nonvisibility_spec
#print axioms Demos.ATC.FacilityPlan.selection_spec
#print axioms Demos.ATC.FacilityPlan.factor_spec
#print axioms Demos.ATC.FacilityPlan.authority_spec
#print axioms Demos.ATC.FacilityPlan.opening_spec
#print axioms Demos.ATC.FacilityPlan.suggestion_spec
#print axioms Demos.ATC.FacilityPlan.report_spec
#print axioms Demos.ATC.FacilityPlan.waiver_spec
#print axioms Demos.ATC.FacilityPlan.reversion_spec
#print axioms Demos.ATC.FacilityPlan.smgcs_spec
#print axioms Demos.ATC.FacilityPlan.pofz_spec
#print axioms Demos.ATC.FacilityPlan.deicePlan_spec
#print axioms Demos.ATC.FacilityPlan.deiceContent_spec
#print axioms Demos.ATC.FacilityPlan.deiceTraining_spec
#print axioms Demos.ATC.FacilityPlan.deiceEvent_spec
#print axioms Demos.ATC.FacilityPlan.deiceRelease_spec
#print axioms Demos.ATC.FacilityPlan.deiceCapacity_spec
#print axioms Demos.ATC.FacilityPlan.deiceAdvice_spec
#print axioms Demos.ATC.FacilityPlan.ready_iff
#print axioms Demos.ATC.FacilityPlan.factors_iff

end Demos.ATC.FacilityPlan.Cases
