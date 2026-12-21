module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Wind

/-! FAA JO 7110.65BB Change 3, §3-1-8.  Each call tests one applicable requirement.  The host supplies current observations and the identity of the aircraft, alert, facility, and display line. -/

/-- 3-1-8(a,b).  Latest indication and query time in seconds.  ATIS statement or broadcast to all
    arrivals and departures at a facility without ATIS. -/
def Bulletin (last now : Nat) (atis onAir toAll : Prop) : Prop :=
  last ≤ now ∧ (now < last + 1200 → (atis → onAir) ∧ (¬atis → toAll))

/-- 3-1-8(a).  One arrival or departure at a facility with ATIS, while the alert applies.  The crew
    indicates receipt of the code for the broadcast containing this alert. -/
def Direct (sent broadcast received : Prop) : Prop :=
  ¬(broadcast ∧ received) → sent

/-- 3-1-8(c)(1).  Legacy LLWAS with one or several alerts.  For several, the boundary wind is the most
    appropriate one.  The order is advisory, airport wind, boundary wind. -/
def Boundary (multiple quadrants airport displayed ordered : Prop) : Prop :=
  airport ∧ displayed ∧ (multiple → quadrants ∧ ordered)

/-- 3-1-8(c)(1)(c).  A specific boundary wind request applies even without an alert. -/
def Specific (requested supplied : Prop) : Prop :=
  requested → supplied

/-- 3-1-8(c)(2)(a,c,d).  A single displayed alert or the most appropriate information after a multiple
    alert advisory.  The caller establishes relevance and compares the transmitted content to the
    display. -/
def Ribbon (multiple advisory follows appropriate exact edge outsideMsg : Prop) : Prop :=
  (¬multiple → exact) ∧ (multiple → advisory ∧ follows ∧ appropriate) ∧ (edge → outsideMsg)

/-- 3-1-8(c)(2)(b).  Wind displayed for the threshold or departure end. -/
def Oriented (requested judged issued : Prop) : Prop :=
  (requested ∨ judged) → issued

/-- 3-1-8(c)(2)(e).  One LLWAS NE++ or LLWAS-RS display line.  The count concerns the three designated
    remote sensors. -/
def Line (faults : Nat) (withdrawn : Prop) : Prop :=
  faults = 3 → withdrawn

/-- 3-1-8(c)(2)(e).  A line can also be inoperative for other reasons.  The ATIS statement identifies the
    runway and direction of use. -/
def Outage (faults : Nat) (inop likely stated : Prop) : Prop :=
  ((faults = 3 ∨ inop) ∧ likely) → stated

/-- 3-1-8(d)(1).  A crew under control reports performing an escape.  Consider a proposed instruction. -/
def Instruction (contrary : Prop) : Prop :=
  ¬contrary

/-- 3-1-8(d)(2).  For another aircraft without an escape report, require applicable services. -/
def Other (assumed control alert traffic : Prop) : Prop :=
  ¬assumed ∧ control ∧ alert ∧ traffic

/-- 3-1-8(d)(3).  After an initiated escape, test a claim that approved separation responsibility has
    resumed for this aircraft.  Completion and departure route resumption come from the crew. -/
def Resume (departure complete observed resumed alternate asked : Prop) : Prop :=
  complete ∧ (departure → observed ∨ resumed) ∧ (¬departure → alternate ∨ asked)

end Demos.ATC.Wind
