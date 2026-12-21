module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Equipment

/-! FAA JO 7110.65BB change 3, 3-3-6 and 3-3-7.  The caller checks local authority and
equipment applicability.  The far field monitor tests take the delayed alarm and ordered
marker times, or their prescribed substitutes, on one clock.  The caller supplies evidence
of an immediate advisory.  No fixed interval substitutes for that determination. -/

/-- 3-3-6(a,b).  ATC-operated equipment.  The caller establishes the military exception and permission to
    leave the system raised. -/
def Raised (normal requested jetLanding failure indication exempt mayRemain up : Prop) : Prop :=
  ((requested ∨ (jetLanding ∧ (failure ∨ indication) ∧ ¬exempt)) → up) ∧
    ((normal ∧ ¬requested ∧ ¬(jetLanding ∧ (failure ∨ indication) ∧ ¬exempt) ∧
      ¬mayRemain) → ¬up)

/-- 3-3-6(a) note.  An unspecified request denotes the departure end. -/
def EndChoice (approachRequested approachSelected : Prop) : Prop :=
  approachRequested ↔ approachSelected

/-- 3-3-6(b)(2) note and (c).  Authority to keep the equipment raised. -/
def Remain (usaf senior departure transient military freezing malfunction advised : Prop) : Prop :=
  (usaf ∧ senior ∧ departure ∧ (transient → advised)) ∨
    (military ∧ (freezing ∨ malfunction) ∧ advised)

/-- 3-3-6(d).  Rubber-supported approach-end cable.  Publication in a qualifying reference permits
    omission. -/
def Cable (civil army published informed distance : Prop) : Prop :=
  (civil ∨ army) ∧ ¬published → informed ∧ distance

/-- 3-3-6(e).  Pilot notification of indicated position on request for operation. -/
def Indication (requested pilotTold : Prop) : Prop :=
  requested → pilotTold

/-- 3-3-6(f).  All systems available on the runway in question. -/
def Availability (requested timePermits advised : Prop) : Prop :=
  requested ∧ timePermits → advised

/-- 3-3-6(g,h).  Engagement of a raised system.  Only preplanned practice with prior notifications under
    local military procedures can excuse immediate activation. -/
def Alarm (practice emergency notifications localProcedure immediate : Prop) : Prop :=
  ¬ (practice ∧ ¬emergency ∧ notifications ∧ localProcedure) → immediate

/-- 3-3-7(d).  Far field monitor below CAT II ILS minima. -/
def Monitor (below operational : Prop) : Prop :=
  below → operational

/-- 3-3-7(e)(1).  Check visible portions for encroachment after an alarm outside the middle marker or its
    substitute position. -/
def Visible (whenAlarm middle : Nat) (checked : Prop) : Prop :=
  whenAlarm < middle → checked

/-- 3-3-7(e)(1–3).  Evaluate at the alarm or passage of the middle marker, whichever comes later.  The
    aircraft has passed the inner marker strictly after its timestamp. -/
def Unreliable (whenAlarm middle inner : Nat) (resolved : Prop) (clearedAt : Nat) (advised immediate :
    Prop) : Prop :=
  ((whenAlarm < middle ∧ ¬ (resolved ∧ clearedAt < middle)) ∨
      (middle ≤ whenAlarm ∧ whenAlarm ≤ inner)) → advised ∧ immediate

end Demos.ATC.Equipment
