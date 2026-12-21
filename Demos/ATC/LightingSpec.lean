module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Lighting

/-! FAA JO 7110.65BB Change 3.  The caller supplies one applicable duty, phase of flight, and facts on a common clock.  Default settings exclude the stated exceptions. -/

/-- 3-4-1.  Action when a present or impending emergency is known. -/
def Emergency (known action : Prop) : Prop :=
  known → action

/-- 10-4-2(b).  Unreported aircraft at a terminal.  Times in minutes on a common extended clock, start at
    least thirty minutes before ETA.  End at location or thirty minutes after estimated exhaustion.
    Check each required system separately. -/
def Missing (start eta finish fuel : Nat) (found : Prop) (located : Nat) (uninterrupted : Prop) : Prop :=
  start + 30 ≤ eta ∧ start ≤ finish ∧ uninterrupted ∧
    ((found ∧ located ≤ finish) ∨ fuel + 30 ≤ finish)

/-- 3-4-2(a).  Default separate controls.  Landing, departure from the pattern, or no further use ends
    the service for this pilot. -/
def Reil (lit landed leftPattern finished operating : Prop) : Prop :=
  operating ↔ lit ∧ ¬landed ∧ ¬leftPattern ∧ ¬finished

/-- 3-4-3 and 3-4-4.  Default remote switching of VASI or PAPI. -/
def Slope (inUse operating : Prop) : Prop :=
  inUse → operating

/-- 3-4-5.  The applicable landing runway or approach is served by the system.  Daytime requires an
    approach to the airport.  Ceiling in feet, prevailing visibility in thousandths of a mile. -/
def Approach (night landing toServed approachMade : Prop) (ceiling vis : Nat) (requested judged contrary
    operating : Prop) : Prop :=
  ((night ∧ (landing ∨ toServed)) ∨
    (¬night ∧ (ceiling < 1000 ∨ vis ≤ 5000) ∧ (toServed ∨ (approachMade ∧ landing))) ∨
    requested ∨ (judged ∧ ¬contrary)) → operating

/-- 3-4-7.  Sequenced flashing lights depend on the associated approach lights. -/
def Flash (vis : Nat) (instrument requested judged contrary approachOn operating : Prop) : Prop :=
  ((vis < 3000 ∧ instrument) ∨ requested ∨ (judged ∧ ¬contrary) → operating) ∧
    (operating → approachOn)

/-- 3-4-9.  Switch between ALSF-2 and SSALR.  The host supplies whether an RVR applies, in feet.  A
    request or compatible judgment for ALSF-2 applies in the low range. -/
def Changeover (vis : Nat) (hasRvr : Prop) (rvr : Nat) (requested judged contrary alsf ssalr : Prop) :
    Prop :=
  let low := vis ≤ 750 ∨ (hasRvr ∧ rvr ≤ 4000)
  (low → ((requested ∨ (judged ∧ ¬contrary)) → alsf)) ∧ (¬low → ssalr)

/-- 3-4-10(a,b).  Default edge lighting for a runway in use.  The caller supplies the applicable
    milestone for the aircraft before arrival or departure. -/
def Edge (night : Prop) (vis : Nat) (due ended operating : Prop) : Prop :=
  ((night ∨ vis < 2000) ∧ due ∧ ¬ended) → operating

/-- 3-4-10(e).  A request to switch on edge lights during a closure.  The exception concerns other
    purposes on unaffected portions. -/
def Closure (notam flight unaffected : Prop) : Prop :=
  notam → ¬flight ∧ unaffected

/-- 3-4-10(c,d).  Authority to use a different setting.  Test the closure prohibition separately. -/
def EdgeChange (directive necessary requested adverse : Prop) : Prop :=
  directive ∨ necessary ∨ (requested ∧ ¬adverse)

/-- 3-4-13.  HIRL change affecting runway visual range. -/
def Inform (possible told advance : Prop) : Prop :=
  told ∧ (possible → advance)

/-- 3-4-15.  An arrival using the associated lights, or a separate directive or request. -/
def Turnoff (arrival taxiway beyond directive requested operating : Prop) : Prop :=
  ((arrival ∧ ¬taxiway ∧ ¬beyond) ∨ directive ∨ requested) → operating

/-- 3-4-17 and 3-4-18.  Obstruction or beacon lighting under tower control. -/
def Fixed (beacon night below operating : Prop) : Prop :=
  (night ∨ (beacon ∧ below)) → operating

end Demos.ATC.Lighting
