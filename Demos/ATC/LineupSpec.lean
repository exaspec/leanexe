module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Lineup

/-! JO 7110.65BB Change 3.  All predicates concern one candidate or recorded instruction.
Applicability and the facts available at that point come from the caller. -/

/-- 3-9-4(c), 3-10-5(e). Visibility in thousandths of a mile. -/
def Coexist (conflict full : Prop) (ceiling visibility : Nat) : Prop :=
  conflict → full ∧ 800 ≤ ceiling ∧ 2000 ≤ visibility

/-- 3-9-4(e,g). The intersection must be visible even with surveillance. -/
def Point (intersection visible verified departures : Prop) : Prop :=
  (visible ∨ verified ∨ departures) ∧ (intersection → visible)

/-- 3-9-4(f)(1–4). The daily record is a separate duty. -/
def AfterDark (night intersection approved directive departures sole : Prop) : Prop :=
  night ∧ intersection → approved ∧ directive ∧ departures ∧ sole

/-- 3-9-4(h). Staffing for simultaneous use between sunrise and sunset. -/
def Concurrent (day another staffed : Prop) : Prop :=
  day ∧ another → staffed

/-- 3-9-4(i). The USN restriction concerns simultaneous LUAW. -/
def Intersect (navy across : Prop) : Prop :=
  ¬(navy ∧ across)

/-- 3-9-4(a). The exception covers visible landing or departing traffic. -/
def Traffic (issued landed takingOff visible : Prop) : Prop :=
  ¬issued → visible ∧ (landed ∨ takingOff)

/-- 3-9-4(d). Distance to the closest requesting aircraft in thousandths of a flying mile. -/
def Closest (present : Prop) (flying : Nat) (departingInformed : Prop) : Prop :=
  present ∧ flying ≤ 6000 → departingInformed

/-- 3-10-5(f). No six-mile condition applies to this notice. -/
def AdviseArrival (present lineup informed : Prop) : Prop :=
  present ∧ lineup → informed

/-- 3-9-4(k). Positions are 0 elsewhere, 1 holding short, 2 holding in position. -/
def Amend (position : Nat) (delivery holdShort holdPosition : Prop) : Prop :=
  (delivery ∧ position = 1 → holdShort) ∧ (delivery ∧ position = 2 → holdPosition)

/-- 3-9-4(l). Extra instructions to a USAF or USN aircraft in position. -/
def Additional (inPosition military cleared continueHold taxiOff : Prop) : Prop :=
  military ∧ inPosition ∧ ¬cleared → continueHold ∨ taxiOff

/-- 3-9-4(m,n), 3-9-10(b,c). The caller verifies the stated position. -/
def Location (intersection mixed intersectionNamed endNamed : Prop) : Prop :=
  (intersection → intersectionNamed) ∧ (¬intersection ∧ mixed → endNamed)

/-- 3-9-4(o,p), 3-9-10(f,g), 3-10-5(h,i). The last flag refers to the prescribed word order. -/
def LengthWords (temporary permanent published fullLength shortenedAfter : Prop) : Prop :=
  temporary ∨ (permanent ∧ ¬published) → ¬fullLength ∧ shortenedAfter

/-- 3-9-10(d,e). Test each required crossing on the route. -/
def PriorCrossing (complete noRoom noMarks cannotFinish named : Prop) : Prop :=
  ¬complete → (noRoom ∨ noMarks) ∧ cannotFinish ∧ named

/-- 3-9-4(a), note. This is guidance. The caller measures seconds since LUAW. -/
def Delay (age : Nat) (additional : Prop) : Prop :=
  90 < age → additional

/-- 3-9-6(c). The caller establishes the separate volcanic ash exception. -/
def Rolling (heavy impliesRolling ashException : Prop) : Prop :=
  heavy ∧ impliesRolling → ashException

/-- 3-9-6(d). The restriction concerns using the wait to apply a wake interval. -/
def HoldForWake (small same heavy delayForWake : Prop) : Prop :=
  ¬(small ∧ same ∧ heavy ∧ delayForWake)

end Demos.ATC.Lineup
