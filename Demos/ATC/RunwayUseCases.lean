module

public import Demos.ATC.RunwayUseProof

@[expose] public section

/-! Kernel examples of the runway use tests: the combination table, the boundaries of the
numbers, malformed words in positions that a provision does not read, and the cases that
distinguish each provision's conditions.  Replies: 1 met, 2 failed, 0 malformed. -/

namespace Demos.ATC.RunwayUse.Cases

open Demos.ATC.RunwayUse

def top : UInt64 := 18446744073709551615

/-- 10-3-8(a)(4) and (a)(6): the table of combinations with an established Class B or helicopter
position with defined airspace and a malformed code, the exception without either fact, a
malformed flag where the combination does not read it, and the watch supervision position apart
from local control, with a malformed flag. -/
theorem positions :
    [0, 1, 2, 3, 4, 5, 6, 7].map (fun k => combination k 1 1) = [1, 1, 1, 1, 1, 2, 2, 0] ∧
      combination 4 1 0 = 2 ∧ combination 4 0 1 = 2 ∧ combination 0 0 0 = 1 ∧
      combination 0 2 0 = 0 ∧
      supervision 1 0 = 1 ∧ supervision 1 1 = 2 ∧ supervision 0 0 = 2 ∧
      supervision 2 0 = 0 := by
  decide +kernel

/-- 10-3-8(a)(5): one aircraft, two by day without and with local monitor, two by night, the
largest count, and a malformed flag. -/
theorem assisted :
    simultaneous 1 1 0 0 = 1 ∧ simultaneous 2 1 0 0 = 2 ∧ simultaneous 2 1 0 1 = 1 ∧
      simultaneous 2 0 0 0 = 1 ∧ simultaneous top 1 1 0 = 1 ∧ simultaneous 2 1 0 2 = 0 := by
  decide +kernel

/-- 10-3-8(a)(3): the directive's ceiling and visibility at the boundaries, a directive without the
core alert configuration, one that does not permit landing clearance with an aircraft holding in
position, also with a malformed flag that it does not read, and the items of (e) to (i):
applicable and missing, applicable and included, not applicable, and a malformed item. -/
theorem directive :
    landing 1 1 800 200 = 1 ∧ landing 1 1 799 200 = 2 ∧ landing 1 1 800 199 = 2 ∧
      landing 1 0 800 200 = 2 ∧ landing 0 0 0 0 = 1 ∧
      landing 0 2 0 0 = 0 ∧
      directiveItem 0 1 0 = 2 ∧ directiveItem 2 1 1 = 1 ∧ directiveItem 4 0 0 = 1 ∧
      directiveItem 5 0 0 = 0 := by
  decide +kernel

/-- 10-3-8(a)(8): the night intersection, the daily record with a malformed change, and the 90-day
submission at its boundary, reversed, at the largest days, unsubmitted, and to another director. -/
theorem nightOperation :
    nightIntersection 1 1 1 0 = 1 ∧ nightIntersection 1 1 1 1 = 2 ∧
      nightIntersection 1 1 0 0 = 2 ∧ nightIntersection 1 0 0 1 = 1 ∧
      dailyEntry 0 0 = 1 ∧ dailyEntry 1 1 = 1 ∧ dailyEntry 0 1 = 2 ∧ dailyEntry 1 2 = 2 ∧
      dailyEntry 2 0 = 0 ∧
      submission 1 1 10 100 = 1 ∧ submission 1 1 11 100 = 2 ∧ submission 1 1 100 10 = 2 ∧
      submission 1 1 (top - 90) top = 1 ∧ submission 1 1 top 89 = 2 ∧
      submission 0 1 10 100 = 2 ∧ submission 1 0 10 100 = 2 := by
  decide +kernel

/-- 10-1-7(a) and (d): a crossing, direct authorization on local, on ground after coordination for
a described operation, on ground without coordination, without direct communication, on another
frequency, and a malformed frequency. -/
theorem authorizations :
    authorization 1 0 2 0 0 = 1 ∧ authorization 0 1 0 0 0 = 1 ∧ authorization 0 1 1 1 1 = 1 ∧
      authorization 0 1 1 0 1 = 2 ∧ authorization 0 1 1 1 0 = 2 ∧
      authorization 0 0 0 1 1 = 2 ∧ authorization 0 1 2 1 1 = 2 ∧
      authorization 1 0 3 0 0 = 0 := by
  decide +kernel

/-- 10-1-7(b), (c), and (e): an aid from the toolbox, one approved outside it, one without the
coordination with Runway Safety, an aid whose use is not prescribed, a malformed aid; the cab
coordinator in front of an aircraft awaiting takeoff without and with coordination, and as a
relay only; the operation at performance, timely, with a necessary prevention not done, and
untimely; and the exception with and without safeguards that rely solely on sight. -/
theorem aidsAndCoordinators :
    memoryAid 4 1 1 0 0 0 = 1 ∧ memoryAid 4 1 0 1 1 1 = 1 ∧ memoryAid 4 1 0 1 1 0 = 2 ∧
      memoryAid 4 0 1 0 0 0 = 2 ∧ memoryAid 6 1 1 0 0 0 = 0 ∧
      coordinator 1 0 0 1 1 1 0 = 1 ∧ coordinator 1 1 0 1 1 1 0 = 2 ∧
      coordinator 1 1 1 1 1 1 0 = 1 ∧ coordinator 1 0 0 1 1 1 1 = 2 ∧
      performance 1 0 0 = 1 ∧ performance 1 1 0 = 2 ∧ performance 0 0 0 = 2 ∧
      exception 1 1 1 1 1 0 = 1 ∧ exception 1 1 1 1 1 1 = 2 := by
  decide +kernel

/-- The reviews and directives: the annual review not due, done, and not archived; the diagrams
at an airport without instruments, not due, reviewed, and without the compatibility review; the
exit directive; the separate notice of a change; the approval without retained correspondence;
the basis of (a)(1) to (3) complete and without operational need; the supervisor's review; and
the runway directive without ground position awareness. -/
theorem reviews :
    annualReview 0 0 0 0 = 1 ∧ annualReview 1 1 1 1 = 1 ∧ annualReview 1 1 1 0 = 2 ∧
      diagrams 0 1 0 0 = 1 ∧ diagrams 1 0 0 0 = 1 ∧ diagrams 1 1 1 1 = 1 ∧
      diagrams 1 1 1 0 = 2 ∧
      exitDirective 1 0 = 2 ∧ exitDirective 0 0 = 1 ∧ changeNotice 1 0 = 2 ∧
      changeNotice 0 0 = 1 ∧ approval 1 1 1 1 0 = 2 ∧ basis 1 1 1 1 1 = 1 ∧
      basis 0 1 1 1 1 = 2 ∧
      osReview 1 1 0 = 2 ∧ runwayDirective 1 1 1 0 = 2 := by
  decide +kernel

end Demos.ATC.RunwayUse.Cases
