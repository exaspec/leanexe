module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Protection

/-! FAA JO 7110.65BB change 3, section 7.  The caller supplies official observations,
site geometry, approach and traffic classifications, timing and any exception authority.
Ceiling and runway visual range use feet.  Visibility is in thousandths of a statute mile.
Approach distances are in thousandths of a nautical mile. -/

/-- 3-7-3(a).  Avoid imposing above-normal taxiing power on super or heavy aircraft. -/
def Power (superHeavy abnormal : Prop) : Prop :=
  superHeavy → ¬abnormal

/-- 3-7-4(a,b).  Instruction to hold clear by named runway or specified point. -/
def Hold (runway point : Prop) : Prop :=
  runway ∨ point

/-- 3-7-4(c).  Additional traffic information. -/
def Traffic (needed issued : Prop) : Prop :=
  needed → issued

/-- 3-7-5(a).  Control of ILS critical area access under the official weather observation. -/
def Integrity (ceiling vis : Nat) (controlled : Prop) : Prop :=
  ceiling < 800 ∨ vis < 2000 → controlled

/-- 3-7-5(a)(2).  Proposal to operate in or over the glideslope critical area.  Outer includes the
    substitute fix. -/
def Glide (ceiling vis : Nat) (outer sight circle : Prop) : Prop :=
  (ceiling < 800 ∨ vis < 2000) ∧ outer → sight ∨ circle

/-- 3-7-5(a)(1)(a).  Access with the arrival inside the outer marker or substitute fix.  Exceptions 1, 2,
    and 3 denote a preceding landing or exiting aircraft, a preceding departure, and a missed approach
    that passes through or over the area.  Zero denotes any other movement.  The caller resolves the
    scope of the general sight or circling exception. -/
def Localizer (ceiling vis : Nat) (outer : Prop) (preceding : Nat) (generalApplies : Prop) : Prop :=
  outer ∧ (ceiling < 800 ∨ vis < 2000) → generalApplies ∨ preceding = 1 ∨ preceding = 2 ∨ preceding = 3

/-- 3-7-5(a)(1)(b).  Additional localizer restriction inside the middle marker or its substitute.  The
    caller supplies whether equality at 2000 feet satisfies the RVR trigger. -/
def Inner (ceiling rvr : Nat) (atLimit marker inside : Prop) (distance : Nat) : Prop :=
  (ceiling < 200 ∨ rvr < 2000 ∨ (rvr = 2000 ∧ atLimit)) → ¬ ((marker ∧ inside) ∨ (¬marker ∧ distance <
    500))

/-- 3-7-5(b).  Unprotected ILS for an announced coupled, CAT III, autoland, or similar approach. -/
def Advisory (ceiling vis : Nat) (announced protectedArea prompt : Prop) : Prop :=
  announced ∧ ¬protectedArea ∧ (800 ≤ ceiling ∨ 2000 ≤ vis) → prompt

/-- 3-7-5 note.  Aircraft holding at an ILS hold line.  The caller bounds the furthest point on the
    longitudinal axis and supplies the line location in the same coordinates. -/
def Axis (bounded : Prop) (furthest line : Nat) : Prop :=
  bounded ∧ ¬line < furthest

/-- 3-7-6(a).  Penetration by a vehicle or a vertical aircraft surface.  A horizontal aircraft surface
    alone may penetrate. -/
def Pofz (verticalApproach : Prop) (distance ceiling vis : Nat) (vehicle vertical : Prop) : Prop :=
  verticalApproach ∧ distance ≤ 2000 ∧ (ceiling < 300 ∨ vis < 750) → ¬vehicle ∧ ¬vertical

/-- 3-7-6(b).  Obstacle clearance surface.  Height in tenths of a foot.  The vehicle exception requires
    necessary maintenance outside the movement area. -/
def Ocs (verticalApproach : Prop) (distance ceiling vis : Nat) (penetrates vehicle : Prop) (height : Nat)
    (maintenance outside : Prop) : Prop :=
  verticalApproach ∧ distance ≤ 2000 ∧ (ceiling < 800 ∨ vis < 2000) ∧ penetrates → vehicle ∧ height < 100
    ∧ maintenance ∧ outside

/-- 3-7-6(c).  Traffic information before the two-mile point when the respective areas cannot be cleared
    in time.  This leaves the clearance duties in effect. -/
def Missed (verticalApproach : Prop) (ceiling vis : Nat) (zoneBlocked ocsBlocked issued : Prop) : Prop :=
  verticalApproach → ((zoneBlocked ∧ (ceiling < 300 ∨ vis < 750)) ∨ (ocsBlocked ∧ (ceiling < 800 ∨ vis <
    2000))) → issued

end Demos.ATC.Protection
