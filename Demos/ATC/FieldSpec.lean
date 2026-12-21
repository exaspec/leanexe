module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Field

/-! FAA JO 7110.65BB change 3, chapter 3.  Runway reports and braking action.
The caller supplies the directed runway, subjects, applicable notices, and the current report.
The caller separately checks its origin, availability, and each recipient. -/

/-- 3-3-1(e), 3-9-1(h,i), 3-10-1(k,l), and AIM 4-3-9.  Proposed dissemination of operator codes for three
    runway thirds.  A deliberate reversal requires an opposite-direction verbal report from the field
    condition notice.  Broadcasts retain operator order even for equal end values. -/
def Codes (first middle last sentFirst sentMiddle sentLast : Nat) (reversed opposite notice atis : Prop)
    : Prop :=
  (first < 6 ∨ middle < 6 ∨ last < 6) ∧ sentMiddle = middle ∧
    (reversed → opposite ∧ notice ∧ ¬atis ∧ sentFirst = last ∧ sentLast = first) ∧
    (¬reversed → sentFirst = first ∧ sentLast = last)

/-- 3-3-1(e)(1)(a).  The caller checks the ordered codes separately. -/
def Broadcast (onAir runway reportTime : Prop) : Prop :=
  onAir ∧ runway ∧ reportTime

/-- 3-3-1(e)(1)(b).  A new set of runway condition codes, per aircraft. -/
def Update (currentAtis verbal : Prop) : Prop :=
  ¬currentAtis → verbal

/-- 3-3-1(e)(2).  Field condition notice requested by the pilot. -/
def Ficon (requested workload issued : Prop) : Prop :=
  requested ∧ workload → issued

/-- 3-3-1(f).  Runway condition information in the absence of codes. -/
def Accumulation (operatorSource pilotSource factual depthReport : Prop) : Prop :=
  (operatorSource ∨ pilotSource) ∧ factual ∧ depthReport

/-- 3-3-2(c).  Parallel runways with separate systems.  One runway is closed.  Check the guidance on use
    of its ILS. -/
def ClosedIls (used stepAllowed loss : Prop) : Prop :=
  used → stepAllowed ∨ loss

/-- 3-3-4(a).  Codes 1–6 denote good, good to medium, medium, medium to poor, poor, and nil.  Zero
    denotes a nonstandard description. -/
def Classify (quality : Nat) (asked : Prop) : Prop :=
  quality = 0 → asked

/-- 3-3-4(a–c).  Relay of a categorized pilot report. -/
def Braking (quality issued : Nat) (aircraftType portion described : Prop) : Prop :=
  issued = quality ∧ aircraftType ∧ (portion → described)

/-- 3-3-4(d).  Report a supplied runway condition reading to USAF and ANG aircraft and to others on
    request. -/
def Reading (service requested sent : Prop) : Prop :=
  service ∨ requested → sent

/-- 3-3-5(a).  Zero denotes no categorized report.  The compound flag determines whether either of the
    two compound terms triggers the advisory. -/
def BrakeAtis (quality : Nat) (compound weather announced : Prop) : Prop :=
  weather ∨ quality = 3 ∨ quality = 5 ∨ quality = 6 ∨
    (compound ∧ (quality = 2 ∨ quality = 4)) → announced

/-- 3-3-5(b)(1,2).  During advisories, for each departing or arriving aircraft on the runway of intended
    use. -/
def Latest (report latestSent timely absenceSent : Prop) : Prop :=
  (report → latestSent ∧ timely) ∧ (¬report → absenceSent)

/-- 3-3-5(b)(1).  Inclusion of reports from super or heavy aircraft when possible. -/
def Weight (superHeavy possible included : Prop) : Prop :=
  superHeavy ∧ possible → included

/-- 3-3-5(b)(3).  During advisories, inform the airport operator of each applicable report. -/
def OperatorNotice (quality : Nat) (notified : Prop) : Prop :=
  2 ≤ quality → notified

end Demos.ATC.Field
