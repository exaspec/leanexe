module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Signals

/-! Visual signals, position evidence, and runway selection under FAA JO 7110.65BB, change 3.
The caller selects each applicable criterion and supplies the observations and judgments.
An acknowledgment request and the observed response are separate evidence. -/

/-- TBL 3-2-1.  Audiences 1–3 are an aircraft on the ground, an aircraft in flight, and vehicles,
    equipment, or personnel.  Signals follow the table order.  Meanings 1–12 are takeoff, land, proceed,
    taxi, return for landing, stop, give way and circle, taxi clear, do not land, clear the taxiway or
    runway, return to start, and exercise extreme caution. -/
def MeaningOf (audience signal meaning : Nat) : Prop :=
  1 ≤ audience ∧ audience ≤ 3 ∧
    (audience = 1 → ((signal = 1 ∧ meaning = 1) ∨ (signal = 2 ∧ meaning = 4) ∨
      (signal = 3 ∧ meaning = 6) ∨ (signal = 4 ∧ meaning = 8) ∨
      (signal = 5 ∧ meaning = 11) ∨ (signal = 6 ∧ meaning = 12))) ∧
    (audience = 2 → ((signal = 1 ∧ meaning = 2) ∨ (signal = 2 ∧ meaning = 5) ∨
      (signal = 3 ∧ meaning = 7) ∨ (signal = 4 ∧ meaning = 9) ∨
      (signal = 6 ∧ meaning = 12))) ∧
    (audience = 3 → ((signal = 1 ∧ meaning = 3) ∨ (signal = 3 ∧ meaning = 6) ∨
      (signal = 4 ∧ meaning = 10) ∨ (signal = 5 ∧ meaning = 11) ∨
      (signal = 6 ∧ meaning = 12)))

/-- 3-2-1.  Movement area control when the radio cannot be used. -/
def Communication (noRadio byLight : Prop) : Prop :=
  noRadio → byLight

/-- 3-2-2.  A warning addresses an applicable hazard independently of the movement instruction. -/
def Warning (converging collision mechanical unaware other warned : Prop) : Prop :=
  (converging ∧ collision ∨ mechanical ∧ unaware ∨ other) → warned

/-- 3-2-3.  Receiver only.  Cases 1–4 are fixed-wing on ground or in flight, then helicopter hovering or
    in flight.  Gestures 1–8 are ailerons, rudder, rock wings, flash navigation, landing, or search
    light, rock tip path plane, and turn toward facility with flashing landing light. -/
def Acknowledge (kind : Nat) (night : Prop) (gesture : Nat) : Prop :=
  (¬night → ((kind = 1 → gesture = 1 ∨ gesture = 2) ∧
      (kind = 2 → gesture = 3) ∧ (kind = 3 → gesture = 7 ∨ gesture = 8) ∧
      (kind = 4 → gesture = 5 ∨ gesture = 7))) ∧
    (night → ((kind ≤ 2 → gesture = 4 ∨ gesture = 5) ∧ (kind > 2 → gesture = 5 ∨ gesture = 6)))

/-- 3-1-7.  Determine position before taxi instructions, takeoff clearance, or permission to proceed onto
    the movement area.  The caller qualifies surveillance evidence under section 6. -/
def Position (visual impossible operatorReport asde : Prop) : Prop :=
  visual ∨ (impossible ∧ operatorReport) ∨ asde

/-- 3-1-12.  Check the duties of local and ground control separately.  The local finding concerns the
    maximum possible extent. -/
def Scan (isLocal maxScan assisted : Prop) : Prop :=
  (isLocal → maxScan) ∧ (¬isLocal → assisted)

/-- 3-5-1(a).  Authority to designate the active runways. -/
def Designation (supervisor inCharge : Prop) : Prop :=
  supervisor ∨ inCharge

/-- 3-5-1(b).  Wind in tenths of a knot.  The caller establishes the closest alignment and any
    operational advantage or runway use program. -/
def Alignment (speed : Nat) (aligned calmRunway advantage program : Prop) : Prop :=
  ¬advantage ∧ ¬program → (50 ≤ speed → aligned) ∧ (speed < 50 → calmRunway)

/-- 3-5-1(c).  Tailwind and crosswind take precedence over capacity, delay, and noise policy. -/
def Priority (windYieldsToDelay windYieldsToCapacity windYieldsToNoise : Prop) : Prop :=
  ¬ (windYieldsToDelay ∨ windYieldsToCapacity ∨ windYieldsToNoise)

/-- 3-5-1(d).  A runway requested by the pilot.  Honor is discretionary when practicable. -/
def Preference (honored practicable sensitive advised : Prop) : Prop :=
  (honored → practicable) ∧ (sensitive → advised)

/-- 3-5-2(a).  Assignment of a designated short takeoff and landing runway. -/
def Stol (requested agreement : Prop) : Prop :=
  requested ∨ agreement

/-- 3-5-2(b).  Measured length of the designated short runway. -/
def LengthReport (requested issued : Prop) : Prop :=
  requested → issued

/-- 3-5-3.  Wind report with a tailwind component.  The caller qualifies any calm report. -/
def Tailwind (direction velocity calm : Prop) : Prop :=
  calm ∨ (direction ∧ velocity)

end Demos.ATC.Signals
