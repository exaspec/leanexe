module

public import Demos.ATC.Assessment
public import Demos.ATC.Spacing

@[expose] public section

namespace Demos.ATC.Landing

/-! JO 7110.65BB Change 3.  Spacing concerns the instant of threshold or path crossing.
The separate tests for a proposed clearance may use an expectation about that later instant. -/

def Enough (lead following feet : Nat) : Prop :=
  ∃ m, Spacing.Minimum lead following m ∧ ∀ d : Nat, feet ≤ d → m ≤ d

/-- 3-10-3(a). Height-restricted low approaches use a separate test. -/
def Threshold (lead following feet : Nat) (arriving landed airborne clear beyond day landmarks rotor
    visual : Prop) : Prop :=
  (arriving ∧ landed ∧ (clear ∨ rotor ∧ visual ∨ day ∧ lead ≠ 3 ∧ following ≠ 3 ∧
    landmarks ∧ Enough lead following feet)) ∨
  (¬arriving ∧ airborne ∧ (beyond ∨ rotor ∧ visual ∨ landmarks ∧ Enough lead following feet))

/-- 3-10-4(a). Test at the threshold or flight path, as applicable. -/
def Intersecting (arriving departed past airborne turning clear roll willHold : Prop) : Prop :=
  (¬arriving ∧ (departed ∧ past ∨ airborne ∧ turning)) ∨
  (arriving ∧ (clear ∨ roll ∧ willHold ∨ past))

/-- 3-10-6. Full alert includes the weather requirement from 3-10-5(e)(2). -/
def Anticipate (separated observed expected lineup exceptionMet : Prop) : Prop :=
  ¬separated → observed ∧ expected ∧ (lineup → exceptionMet)

/-- 3-10-6(a,b). The caller determines the applicable traffic. -/
def Inform (priorUnreported departureBefore lineup announced : Prop) : Prop :=
  priorUnreported ∨ departureBefore ∨ lineup → announced

/-- 3-10-5(d). Control instructions include an instruction to go around. -/
def Alignment (wrong notified instruction timePermits verified needed : Prop) : Prop :=
  wrong → notified ∧ (instruction ∨ timePermits ∧ verified ∧ (needed → instruction))

/-- 3-10-7. The first flag identifies a report to which the provision applies. -/
def Unseen (applicable notified restated : Prop) : Prop :=
  applicable → notified ∧ restated

/-- 3-10-9(a). Separate turn and hold requirements. -/
def Turnoff (appropriate issued conflict hold : Prop) : Prop :=
  (appropriate → issued) ∧ (conflict → hold)

/-- 3-10-9(b). Entry refers to another active runway. -/
def LocalTaxi (beforeHandoff entry instructions : Prop) : Prop :=
  beforeHandoff ∨ entry → instructions

/-- 3-10-9(c). The intersection is needed to clear the landing runway. -/
def Junction (required ground tower : Prop) : Prop :=
  required → ground ∧ tower

/-- 3-10-9(d), 3-10-5(b). The hold-short instruction addresses a runway. -/
def Request (issued readback requested : Prop) : Prop :=
  issued ∧ ¬readback → requested

/-- 3-10-10. Height above the airport in feet. -/
def Low (height : Nat) (holding departing people advised : Prop) : Prop :=
  500 ≤ height ∧ ¬holding ∧ ¬departing ∧ (people → advised)

end Demos.ATC.Landing
