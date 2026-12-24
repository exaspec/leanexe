module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Display

/-! JO 7110.65BB Change 3 with Notice JO 7110.807 effective October 18, 2026.  The host supplies the applicable mode, corroboration, alert category, and assessment.  Tests concern one proposed action or observed response. -/

/-- JO 7110.807, 3-9-4(c) and 3-10-5(e).  Same-runway pair before roll or exit, in either order.
    Alerting codes 0 unavailable or limited, 1 full core normal or rain, 2 full core cooperative-only.
    Visibility in thousandths of a mile. -/
def Overlap (conflict : Prop) (mode ceiling visibility : Nat) : Prop :=
  conflict → ((mode = 1 ∧ 800 ≤ ceiling ∧ 2000 ≤ visibility) ∨
    (mode = 2 ∧ 1000 ≤ ceiling ∧ 3000 ≤ visibility))

/-- JO 7110.807, 3-1-9(d) and 5-14-5(d).  Each workstation of a position responsible for approach
    traffic.  Enabling the indicator and being able to see it are different facts. -/
def Indicator (outage cooperative enabled : Prop) : Prop :=
  (outage ∨ cooperative) → enabled

/-- 3-1-9(a–c).  Proposed local use.  Code 0 visual locating or geographic relationship, 1 identification
    or relative position, 2 radar traffic advisory, 3 direction for VFR identification or navigation
    advice, 4 information or instructions for traffic in the assigned area, 5 additional authorized
    function. -/
def Purpose (certified : Prop) (use : Nat) (reviewed authorized : Prop) : Prop :=
  use = 0 ∨ (certified ∧ (use < 5 ∨ (reviewed ∧ authorized)))

/-- 3-6-1(a).  Status determination at the relief briefing or as soon as possible after assuming
    responsibility. -/
def Brief (during promptly : Prop) : Prop :=
  during ∨ promptly

/-- 3-6-1(b).  When observing the relevant traffic. -/
def Augment (used : Prop) : Prop :=
  used

/-- JO 7110.807, 3-6-1(c).  Check operation independently of weather and safety logic mode. -/
def Continuous (running : Prop) : Prop :=
  running

/-- 3-6-2(a).  Proposed identification of an observed ASDE track by positional correlation. -/
def Identify (reported visual identified : Prop) : Prop :=
  reported ∨ visual ∨ identified

/-- 3-6-2(b).  Visual identification of a false target.  Outside observations refer to airport operations
    personnel or pilots operating in that area. -/
def Spurious (visible tower vehicle pilot : Prop) : Prop :=
  (visible ∧ tower) ∨ (¬visible ∧ (vehicle ∨ pilot))

/-- 3-6-2(c).  Positive verification before temporary removal.  Position reports and observations refer
    to that track. -/
def Suppress (reported visual verified : Prop) : Prop :=
  verified ∧ (reported ∨ visual)

/-- 3-6-2(c).  A temporary drop requires a daily record entry. -/
def Recorded (dropped entry : Prop) : Prop :=
  dropped → entry

/-- 3-6-3(a,b).  An exact heading requires an emergency or mutual agreement.  Other directions are
    limited to applicable taxi information. -/
def Heading (exact emergency agreed : Prop) : Prop :=
  exact → emergency ∨ agreed

/-- 3-6-3(c).  Test the start of departure roll or crossing the landing threshold for this runway. -/
def Unidentified (unknownTarget : Prop) : Prop :=
  ¬unknownTarget

/-- 3-6-4.  On any safety logic alert. -/
def Assess (immediate visual display : Prop) : Prop :=
  immediate ∧ visual ∧ display

/-- 3-6-4(a).  Arrival warning on a runway approach.  Diversion denotes a side-step or circle to a
    different runway.  The formation exception applies as the formation crosses the threshold. -/
def Airborne (formation crossing acceptable goAround diversion : Prop) : Prop :=
  (formation ∧ crossing ∧ acceptable) ∨ goAround ∨ diversion

/-- 3-6-4(b).  Arrival warning to a taxiway. -/
def Taxiway (goAround : Prop) : Prop :=
  goAround

/-- 3-6-4(c).  Alert involving two arrivals or an arrival and departure.  Check any applicable warning
    separately. -/
def Paired (goAround separated : Prop) : Prop :=
  goAround ∨ separated

/-- 3-6-4(d).  Other alerts.  The controller supplies the judgment of appropriateness. -/
def Response (issued judged : Prop) : Prop :=
  issued ∧ judged

end Demos.ATC.Display
