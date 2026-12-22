module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Icing

/-! Selected Part 121 checks for icing.  The host establishes applicability, time bounds,
which conditions the pilot or dispatcher judged unsafe, current program terms, the complete list
of affected people, and evidence about critical surfaces.  The maximum-time test addresses one
restriction.  It cannot establish that fluid remains effective or that a takeoff may proceed. -/

/-- 14 CFR 121.629(a).  Dispatch, release, continued operation en route, or landing.  An adverse opinion
    includes expected conditions. -/
def Hazard (domesticFlag pilotAdverse dispatcherAdverse : Prop) : Prop :=
  ¬pilotAdverse ∧ (domesticFlag → ¬dispatcherAdverse)

/-- 121.629(b).  Separate frost under the wing in the fuel tank area from all other prohibited
    contamination. -/
def Adhering (other tankFrost authorized : Prop) : Prop :=
  ¬other ∧ (tankFrost → authorized)

/-- 121.629(c,d).  Dispatch, release, or takeoff under an approved program or the outside inspection
    provision in operations specifications.  Check the inspection separately at takeoff. -/
def Route (expected usesProgram opsApproval compliant outsideClause : Prop) : Prop :=
  expected → (usesProgram ∧ opsApproval ∧ compliant) ∨ (¬usesProgram ∧ outsideClause)

/-- 121.629(c)(1,3,4).  Reported contents of the program.  Personnel requirements are separate. -/
def Program (criteria responsible activation duties timetable support adjustments options treatment
    regular contamination : Prop) : Prop :=
  criteria ∧ responsible ∧ activation ∧ duties ∧ timetable ∧ support ∧ adjustments ∧ options ∧ treatment
    ∧ regular ∧ contamination

/-- 121.629(c)(2).  One affected person.  Initial and annual training with testing for flight crews,
    qualification for others. -/
def Personnel (flightCrew initial annual qualified times procedures communications effects fluids
    preflight recognition : Prop) : Prop :=
  (flightCrew → initial ∧ annual) ∧ (¬flightCrew → qualified) ∧ times ∧ procedures ∧ communications ∧
    effects ∧ fluids ∧ preflight ∧ recognition

/-- 121.629(c)(4).  Classify a pretakeoff check during protection.  The host supplies the adjusted
    interval and evidence of continuing effectiveness. -/
def Ordinary (wings representative forContaminants withinTime effective : Prop) : Prop :=
  (wings ∨ representative) ∧ forContaminants ∧ withinTime ∧ effective

/-- 121.629(c)(4),(d).  Exact age in seconds.  Separate evidence establishes precedence even when the
    clock readings coincide. -/
def Inspection (usesProgram preceding : Prop) (age : Nat) (outside permittedInside complete clean : Prop)
    : Prop :=
  preceding ∧ age ≤ 300 ∧ (outside ∨ (usesProgram ∧ permittedInside)) ∧ complete ∧ clean

/-- 121.629(c)(3).  One application.  Elapsed time since commencement and current maximum in seconds.  A
    new application has its own clock. -/
def Maximum (elapsed limit : Nat) (inspected approvedAlternate clearAlternate treatedAgain newTime :
    Prop) : Prop :=
  limit < elapsed → inspected ∨ (approvedAlternate ∧ clearAlternate) ∨ (treatedAgain ∧ newTime)

end Demos.ATC.Icing
