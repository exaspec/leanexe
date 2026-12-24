module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Pattern

/-! JO 7110.65BB, paragraphs 3-8-1 through 3-8-4 and 3-10-10 through 3-10-13.
The host binds an operation to one approach.  It supplies a complete observation history, current
communication, surveyed geometry, classifications, and operational judgments.
Wake separation and the authority to use the runway are separate requirements. -/

def Departing (kind : UInt64) (observations : List UInt64) : Prop :=
  ∃ x ∈ observations, x = kind

/-- 3-8-2.  Return 1 in the departure phase and 2 in the arrival phase.  Codes 1, 2, and 3 pair
    touch-and-go, stop-and-go, and low approach with touchdown, full stop, and threshold passage.
    Observation 0 is unrelated. -/
def Phase (kind : Nat) (prior : Prop) (observation : Nat) : Prop :=
  prior ∨ observation = kind

/-- 3-8-1.  Adjustment needed for spacing, and hold short in place of takeoff clearance. -/
def SequenceRule (needed adjusted hold readback : Prop) : Prop :=
  (needed → adjusted) ∧ (hold → readback)

/-- 3-8-1 note 1.  Authorization for an option at a functioning tower. -/
def OptionUse (tower approved : Prop) : Prop :=
  tower ∧ approved

/-- 3-8-3(a), 3-8-4(a).  Applied visual separation is an alternative only in the same direction. -/
def Weather (same vfr visual : Prop) : Prop :=
  vfr ∨ (same ∧ visual)

/-- 3-8-3(b), 3-8-4(b).  Two-way communication and traffic information for both aircraft. -/
def Communication (radioA radioB trafficA trafficB : Prop) : Prop :=
  radioA ∧ radioB ∧ trafficA ∧ trafficB

/-- Table 3-8-1.  Heavy takes precedence over category III.  A strip requires the distance between
    adjacent edges.  Otherwise use runway centerlines. -/
def SameDirection (heavy third strip : Prop) (feet : Nat) : Prop :=
  (heavy → (strip → 600 ≤ feet) ∧ (¬strip → 700 ≤ feet)) ∧ (third → (strip → 400 ≤ feet) ∧ (¬strip → 500
    ≤ feet)) ∧ (strip → 200 ≤ feet) ∧ (¬strip → 300 ≤ feet)

/-- Table 3-8-2.  No simultaneous opposite-direction operations involving a strip at night. -/
def Opposite (night strip : Prop) (feet : Nat) : Prop :=
  (night → ¬strip ∧ 2800 ≤ feet) ∧ (¬night → 1400 ≤ feet)

/-- 3-10-10.  Altitude-restricted low approach in feet above the airport. -/
def Restricted (height : Nat) (holding departing personnel warned traffic advised : Prop) : Prop :=
  500 ≤ height ∧ ¬holding ∧ ¬departing ∧ (personnel → warned) ∧ (traffic ∨ personnel → advised)

/-- 3-10-11.  Response to a pilot request for successive operations.  Apply the local traffic assessment
    when approving. -/
def ClosedTraffic (answered approved compatible : Prop) : Prop :=
  answered ∧ (approved → compatible)

/-- 3-10-12(a,b).  Apply the exceptions to altitude and direction independently.  Familiarity is with the
    applicable nonstandard procedure. -/
def Overhead (standardAltitude standardDirection familiar altitude direction initialReport : Prop) : Prop
    :=
  (standardAltitude ∨ familiar ∨ altitude) ∧ (standardDirection ∨ familiar ∨ direction) ∧ initialReport

/-- 3-10-12(c,e).  Specify only a nonstandard break point.  Require timely positive action on potential
    path conflicts. -/
def OverheadBreak (standard stated reportRequired requested pathConflict timely : Prop) : Prop :=
  (stated ↔ ¬standard) ∧ (reportRequired → requested) ∧ (pathConflict → timely)

/-- 3-10-12(d).  Initial point at a functioning tower on an overhead maneuver. -/
def OverheadFlight (ifrPlan cancelledAtInitial vfr : Prop) : Prop :=
  vfr ∧ (ifrPlan → cancelledAtInitial)

/-- 3-10-13(a).  Military practice only.  The host identifies the eligible aircraft, procedures, required
    information, and applicable altitudes. -/
def Practice (eligible procedure steps termination exchange traffic altitudeBefore : Prop) : Prop :=
  eligible ∧ procedure ∧ steps ∧ termination ∧ exchange ∧ traffic ∧ altitudeBefore

/-- 3-10-13(b,c).  For an overhead pattern request entry and low-key reports.  For straight-in SFO
    request a position report.  The host supplies the proper point for the instruction. -/
def Reports (overheadMode entry lowKey position appropriate instruction : Prop) : Prop :=
  (overheadMode → entry ∧ lowKey) ∧ (¬overheadMode → position) ∧ appropriate ∧ instruction

end Demos.ATC.Pattern
