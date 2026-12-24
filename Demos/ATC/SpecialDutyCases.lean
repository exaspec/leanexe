module

public import Demos.ATC.SpecialDuty

@[expose] public section

/-! Kernel cases of the three checks.  Each case decides the check with `decide +kernel`, and
`judge_iff`, `weigh_iff`, and `monitor_iff` make it the specification's answer. -/

namespace Demos.ATC.SpecialDuty.Cases

open Fact

/-- Facts in the order applicable, addressed, first, second, closed, complete. -/
def facts (a m i j c k : Fact) : Delivery Fact := ⟨a, m, i, j, c, k⟩

/-- A hold without its reason fails once the opportunity closes on a complete record, is pending
while it is open, and at closure is unknown on an incomplete record.  With the reason it is met.
A bare land and a bare contact fail the land-and-contact duty in the same way, and land with
contact is met on an open opportunity whatever the completeness. -/
theorem missing_reason :
    judge .holdReason (facts yes yes yes no yes yes) = .failed ∧
    judge .holdReason (facts yes yes yes no no yes) = .pending ∧
    judge .holdReason (facts yes yes yes no yes no) = .unknown ∧
    judge .holdReason (facts yes yes yes yes yes yes) = .met ∧
    judge .landContact (facts yes yes yes no yes yes) = .failed ∧
    judge .landContact (facts yes yes no yes yes yes) = .failed ∧
    judge .landContact (facts yes yes yes yes no unknown) = .met := by
  decide +kernel

/-- Content for another aircraft, visit, or instruction supplies nothing: an altitude limit
observed with a wrong addressee fails at closure on a complete record and is pending while the
opportunity is open, an unknown addressee leaves it unknown, and a hold with its reason delivered
to a wrong addressee fails at closure on a complete record. -/
theorem wrong_addressee :
    judge .altitude (facts yes no yes unknown yes yes) = .failed ∧
    judge .altitude (facts yes no yes unknown no yes) = .pending ∧
    judge .altitude (facts yes unknown yes unknown yes yes) = .unknown ∧
    judge .holdReason (facts yes no yes yes yes yes) = .failed := by
  decide +kernel

/-- An applicable caution that was omitted fails at closure on a complete record, is unknown on
an incomplete one or when closure is unknown, and is pending while the opportunity is open.  A
caution that was delivered is met. -/
theorem omitted_caution :
    judge .caution (facts yes yes no unknown yes yes) = .failed ∧
    judge .caution (facts yes yes no unknown yes no) = .unknown ∧
    judge .caution (facts yes yes no unknown unknown yes) = .unknown ∧
    judge .caution (facts yes yes no unknown no unknown) = .pending ∧
    judge .caution (facts yes yes yes unknown no unknown) = .met := by
  decide +kernel

/-- An inapplicable duty is outside scope, including the terminal option that the host did not
select, and unknown applicability gives unknown.  A conflict in any fact that the duty reads gives
inconsistent, also beside an inapplicable duty, and a conflict in the second item of a one-part
duty counts for nothing. -/
theorem scope :
    judge .landContact (facts no unknown unknown unknown unknown unknown) = .outside ∧
    judge .ground (facts unknown yes yes unknown yes yes) = .unknown ∧
    judge .avoid (facts conflict yes yes yes yes yes) = .inconsistent ∧
    judge .avoid (facts no yes yes yes conflict yes) = .inconsistent ∧
    judge .avoid (facts yes yes yes conflict yes yes) = .met ∧
    judge .landContact (facts yes yes yes conflict yes yes) = .inconsistent := by
  decide +kernel

/-- Facts in the order context, extended, feasible, issued. -/
def choice (x e p i : Fact) : Choice Fact := ⟨x, e, p, i⟩

/-- The preference is met by a feasible clearance issued in lieu of extended taxi and failed
without it.  Excluded feasibility, context, or extended taxi gives outside scope.  Unknown
feasibility gives unknown and never failed, an unknown issue gives unknown, and a conflict gives
inconsistent. -/
theorem preference :
    weigh (choice yes yes yes yes) = .met ∧
    weigh (choice yes yes yes no) = .failed ∧
    weigh (choice yes yes no no) = .outside ∧
    weigh (choice no yes yes no) = .outside ∧
    weigh (choice yes no yes no) = .outside ∧
    weigh (choice yes yes unknown no) = .unknown ∧
    weigh (choice yes yes unknown yes) = .unknown ∧
    weigh (choice yes yes yes unknown) = .unknown ∧
    weigh (choice yes yes yes conflict) = .inconsistent := by
  decide +kernel

/-! Follow-up after line up and wait: floatplane 41, visit 2, lane 7, instruction 900. -/

def luaw : Luaw := ⟨41, 2, 7, 900⟩

/-- A reminder, another instruction for the same visit, closures for another plane, visit, lane,
and instruction, and clearances for the wrong plane, visit, lane, and instruction. -/
def before : List Note :=
  [⟨.reminder, luaw⟩, ⟨.message, luaw⟩, ⟨.closure, ⟨42, 2, 7, 900⟩⟩, ⟨.closure, ⟨41, 3, 7, 900⟩⟩,
    ⟨.closure, ⟨41, 2, 8, 900⟩⟩, ⟨.closure, ⟨41, 2, 7, 901⟩⟩,
    ⟨.takeoff, ⟨42, 2, 7, 900⟩⟩, ⟨.takeoff, ⟨41, 3, 7, 900⟩⟩, ⟨.clearance, ⟨41, 2, 8, 900⟩⟩,
    ⟨.takeoff, ⟨41, 2, 7, 901⟩⟩]

def closing : Note := ⟨.closure, luaw⟩

def lateTakeoff : Note := ⟨.takeoff, luaw⟩

/-- None of `before` counts, so the follow-up is pending.  The matching closure makes it failed
for a complete record and unknown for an incomplete one, and a later takeoff clearance changes
neither. -/
theorem before_and_after :
    monitor luaw before true = .pending ∧
    monitor luaw (before ++ [closing]) true = .failed ∧
    monitor luaw (before ++ [closing]) false = .unknown ∧
    monitor luaw (before ++ [closing, lateTakeoff]) true = .failed ∧
    monitor luaw (before ++ [closing, lateTakeoff]) false = .unknown := by
  decide +kernel

/-- A matching clearance other than takeoff before the closure meets the follow-up, later
observations keep it met, and the empty record is pending. -/
theorem cleared :
    monitor luaw (before ++ [⟨.clearance, luaw⟩]) true = .met ∧
    monitor luaw (before ++ [⟨.clearance, luaw⟩, closing, ⟨.reminder, luaw⟩]) false = .met ∧
    monitor luaw [] false = .pending := by
  decide +kernel

/-- The findings by the rule of the records of `before_and_after` and `cleared`. -/
theorem findings :
    Finding luaw before true .pending ∧
    Finding luaw (before ++ [closing]) true .failed ∧
    Finding luaw (before ++ [closing]) false .unknown ∧
    Finding luaw (before ++ [closing, lateTakeoff]) true .failed ∧
    Finding luaw (before ++ [closing, lateTakeoff]) false .unknown ∧
    Finding luaw (before ++ [⟨.clearance, luaw⟩]) true .met ∧
    Finding luaw (before ++ [⟨.clearance, luaw⟩, closing, ⟨.reminder, luaw⟩]) false .met ∧
    Finding luaw [] false .pending := by
  refine ⟨(monitor_iff _ _ _ _).mp ?_, (monitor_iff _ _ _ _).mp ?_, (monitor_iff _ _ _ _).mp ?_,
    (monitor_iff _ _ _ _).mp ?_, (monitor_iff _ _ _ _).mp ?_, (monitor_iff _ _ _ _).mp ?_,
    (monitor_iff _ _ _ _).mp ?_, (monitor_iff _ _ _ _).mp ?_⟩ <;> decide +kernel

#print axioms missing_reason
#print axioms wrong_addressee
#print axioms omitted_caution
#print axioms scope
#print axioms preference
#print axioms before_and_after
#print axioms cleared
#print axioms findings
#print axioms Demos.ATC.SpecialDuty.answer_iff
#print axioms Demos.ATC.SpecialDuty.judge_iff
#print axioms Demos.ATC.SpecialDuty.weigh_iff
#print axioms Demos.ATC.SpecialDuty.judge_met
#print axioms Demos.ATC.SpecialDuty.weigh_met
#print axioms Demos.ATC.SpecialDuty.weigh_failed
#print axioms Demos.ATC.SpecialDuty.phase_iff
#print axioms Demos.ATC.SpecialDuty.monitor_iff
#print axioms Demos.ATC.SpecialDuty.monitor_met
#print axioms Demos.ATC.SpecialDuty.stable

end Demos.ATC.SpecialDuty.Cases
