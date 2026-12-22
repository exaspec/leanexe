module

public import Demos.ATC.IcingSpec

@[expose] public section

namespace Demos.ATC.Icing

def hazard (domesticFlag pilotAdverse dispatcherAdverse : UInt64) : UInt64 :=
  if domesticFlag ≤ 1 ∧ pilotAdverse ≤ 1 ∧ dispatcherAdverse ≤ 1 then
    if pilotAdverse = 0 ∧ (domesticFlag = 0 ∨ dispatcherAdverse = 0) then 1 else 2
  else 0

def adhering (other tankFrost authorized : UInt64) : UInt64 :=
  if other ≤ 1 ∧ tankFrost ≤ 1 ∧ authorized ≤ 1 then
    if other = 0 ∧ (tankFrost = 0 ∨ authorized = 1) then 1 else 2
  else 0

def route (expected usesProgram opsApproval compliant outsideClause : UInt64) : UInt64 :=
  if expected ≤ 1 ∧ usesProgram ≤ 1 ∧ opsApproval ≤ 1 ∧ compliant ≤ 1 ∧ outsideClause ≤ 1 then
    if expected = 0 ∨ (usesProgram = 1 ∧ opsApproval = 1 ∧ compliant = 1) ∨ (usesProgram = 0 ∧
      outsideClause = 1) then 1 else 2
  else 0

def program (criteria responsible activation duties timetable support adjustments options treatment
      regular contamination : UInt64) : UInt64 :=
  if criteria ≤ 1 ∧ responsible ≤ 1 ∧ activation ≤ 1 ∧ duties ≤ 1 ∧ timetable ≤ 1 ∧ support ≤ 1 ∧
      adjustments ≤ 1 ∧ options ≤ 1 ∧ treatment ≤ 1 ∧ regular ≤ 1 ∧ contamination ≤ 1 then
    if criteria = 1 ∧ responsible = 1 ∧ activation = 1 ∧ duties = 1 ∧ timetable = 1 ∧ support = 1 ∧
      adjustments = 1 ∧ options = 1 ∧ treatment = 1 ∧ regular = 1 ∧ contamination = 1 then 1 else 2
  else 0

def personnel (flightCrew initial annual qualified times procedures communications effects fluids
      preflight recognition : UInt64) : UInt64 :=
  if flightCrew ≤ 1 ∧ initial ≤ 1 ∧ annual ≤ 1 ∧ qualified ≤ 1 ∧ times ≤ 1 ∧ procedures ≤ 1 ∧
      communications ≤ 1 ∧ effects ≤ 1 ∧ fluids ≤ 1 ∧ preflight ≤ 1 ∧ recognition ≤ 1 then
    if ((flightCrew = 1 ∧ initial = 1 ∧ annual = 1) ∨ (flightCrew = 0 ∧ qualified = 1)) ∧ times = 1 ∧
      procedures = 1 ∧ communications = 1 ∧ effects = 1 ∧ fluids = 1 ∧ preflight = 1 ∧ recognition = 1
      then 1 else 2
  else 0

def ordinary (wings representative forContaminants withinTime effective : UInt64) : UInt64 :=
  if wings ≤ 1 ∧ representative ≤ 1 ∧ forContaminants ≤ 1 ∧ withinTime ≤ 1 ∧ effective ≤ 1 then
    if (wings = 1 ∨ representative = 1) ∧ forContaminants = 1 ∧ withinTime = 1 ∧ effective = 1 then 1
      else 2
  else 0

def inspection (usesProgram preceding age outside permittedInside complete clean : UInt64) : UInt64 :=
  if usesProgram ≤ 1 ∧ preceding ≤ 1 ∧ outside ≤ 1 ∧ permittedInside ≤ 1 ∧ complete ≤ 1 ∧ clean ≤ 1 then
    if preceding = 1 ∧ age ≤ 300 ∧ (outside = 1 ∨ (usesProgram = 1 ∧ permittedInside = 1)) ∧ complete = 1
      ∧ clean = 1 then 1 else 2
  else 0

def maximum (elapsed limit inspected approvedAlternate clearAlternate treatedAgain newTime : UInt64) :
      UInt64 :=
  if inspected ≤ 1 ∧ approvedAlternate ≤ 1 ∧ clearAlternate ≤ 1 ∧ treatedAgain ≤ 1 ∧ newTime ≤ 1 then
    if elapsed ≤ limit ∨ inspected = 1 ∨ (approvedAlternate = 1 ∧ clearAlternate = 1) ∨ (treatedAgain = 1
      ∧ newTime = 1) then 1 else 2
  else 0

end Demos.ATC.Icing
