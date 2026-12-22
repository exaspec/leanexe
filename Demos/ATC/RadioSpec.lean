module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Radio

/-! Selected terminal communications and tower team responsibilities under JO 7110.65BB
Change 3.  The host establishes identity, interprets each transmission, and supplies the applicable
procedure.  These predicates test the resulting fields independently.  A permission to omit words
does not establish identity, a control transfer, or movement authority. -/

/-- 2-1-17(b)(1).  Terminal.  Same facility or tower and TRACON sharing the name.  Final guidance needs
    the facility name. -/
def Destination (same guidance named functionGiven : Prop) : Prop :=
  functionGiven ∧ (guidance → named) ∧ (¬guidance → (named ↔ ¬same))

/-- 2-1-17(b)(2).  1 full, 2 fractional part, 3 omitted.  Exceptions apply to the specified transfer
    only. -/
def Frequency (form : Nat) (ground121 fss departureKnown localKnown : Prop) : Prop :=
  (form = 2 → ground121) ∧ (form = 3 → fss ∨ departureKnown ∨ localKnown)

/-- 2-1-17(b)(3).  Time, fix, altitude, or another specific instruction. -/
def Timing (immediate trigger : Prop) : Prop :=
  ¬immediate → trigger

/-- 2-1-17(d).  ERAM after initial audio contact. -/
def Voice (eram audio indicationCurrent : Prop) : Prop :=
  eram ∧ audio → indicationCurrent

/-- 2-1-17(e).  Conditions for the ground monitor instruction. -/
def Monitor (onGround advantage coordinated : Prop) : Prop :=
  onGround ∧ advantage ∧ coordinated

/-- 2-1-17(f).  Multiple frequencies with jurisdiction retained. -/
def Retained (multiple stays identified myFrequency fullFrequency : Prop) : Prop :=
  multiple ∧ stays → identified ∧ myFrequency ∧ fullFrequency

/-- 2-1-17(g).  Guideline for a known single pilot helicopter in air taxi, hover, or low flight. -/
def Relay (single phase change needed possible relayed : Prop) : Prop :=
  single ∧ phase → ¬change ∧ (needed ∧ possible → relayed)

/-- 2-1-17(h).  If the pilot expects or may want a change. -/
def Remain (retain expects remainWords : Prop) : Prop :=
  retain ∧ expects → remainWords

/-- 2-4-3.  One clearance or instruction with an opportunity for the pilot to respond. -/
def Response (acknowledged hold readsBack correct identified : Prop) : Prop :=
  acknowledged ∧ (hold → readsBack) ∧ (readsBack → correct ∧ identified)

/-- 2-4-8, 2-4-9(c,e).  Ground transmission from one position with the stated elements in order. -/
def Message (initial aircraft unit inOrder overDue replyObvious overSent : Prop) : Prop :=
  aircraft ∧ (initial → unit) ∧ inOrder ∧ (overDue ∧ ¬replyObvious → overSent)

/-- 2-4-9(d).  Include the message in the callup without waiting. -/
def ImmediateMessage (short assured : Prop) : Prop :=
  short ∧ assured

/-- 2-4-9(a,b), 2-4-15(a).  Test permission to shorten a registration. -/
def Abbreviation (usCivilRegistration established similar prefixAndLastThree : Prop) : Prop :=
  usCivilRegistration ∧ established ∧ ¬similar ∧ prefixAndLastThree

/-- 2-4-14(b,c,e).  Terminal.  1 ordinary, 2 heavy, 3 super.  Special radio exception for Air Force One
    and Two. -/
def Weight (category : Nat) (exceptionApplies : Prop) (spoken : Nat) : Prop :=
  (exceptionApplies → spoken = 1) ∧ (¬exceptionApplies → spoken = category)

/-- 2-4-15(a-c), 2-4-20.  Similar identifications.  Repeat the call sign after the flight number if
    applicable. -/
def Distinguish (full emphasis callSigns repeated pilotsAdvised : Prop) : Prop :=
  full ∧ emphasis ∧ (callSigns → repeated) ∧ pilotsAdvised

/-- 2-4-15(d).  Duplicate or phonetically similar call signs in the same sector at the same time. -/
def Supervisor (duplicate similar simultaneous notified : Prop) : Prop :=
  (duplicate ∨ similar) ∧ simultaneous → notified

/-- 2-4-20.  Matching the initial call in reply before communication is established. -/
def Identity (established similar matchesInitial correct : Prop) : Prop :=
  ¬correct → ¬established ∧ ¬similar ∧ matchesInitial

/-- 2-4-20(a)(1).  U.S. civil registration.  1 November, 2 type, model or manufacturer, 3 other. -/
def Registration (prefixCode : Nat) (usedByPilot phonetic : Prop) : Prop :=
  phonetic ∧ (prefixCode = 1 ∨ (prefixCode = 2 ∧ usedByPilot))

/-- 2-4-20(a)(2),(b)(2).  Aircraft with a designator or authorized call sign.  1 group, 2 digits, 3
    other. -/
def Carrier (foreignFlight telephony correctNumber : Prop) (form : Nat) (clarity pilotDigits : Prop) :
    Prop :=
  telephony ∧ correctNumber ∧ (form = 1 ∨ (form = 2 ∧ ((foreignFlight ∧ pilotDigits) ∨ (¬foreignFlight ∧
    clarity))))

/-- 2-4-20(b)(1).  Use the full registration.  A filed Q placeholder is silent. -/
def ForeignRegistry (full placeholder mistakenPrefix : Prop) : Prop :=
  full ∧ (placeholder → ¬mistakenPrefix)

/-- 2-4-20(b)(3).  Foreign military.  Distinguish listed services from country and service
    identification. -/
def ForeignService (listed telephony flightDigits countryService separate : Prop) : Prop :=
  (listed → telephony ∧ flightDigits) ∧ (¬listed → countryService ∧ separate)

/-- 2-4-20(a)(3).  Air taxi or commercial without an authorized call sign.  Registration with conditional
    Tango. -/
def TaxiId (initial usedByPilot tango number : Prop) : Prop :=
  number ∧ (initial ∧ usedByPilot → tango)

/-- 2-4-20(a)(4,5).  Carrier or air taxi versus civilian air ambulance using a registration. -/
def Ambulance (carrierFlight usedByPilot medevac groupNumber registrationSpoken : Prop) : Prop :=
  (carrierFlight → groupNumber ∧ (usedByPilot → medevac)) ∧ (¬carrierFlight → medevac ∧
    registrationSpoken)

/-- 2-4-20(a)(11).  When a pilot name is used for identification. -/
def PilotName (special emergency : Prop) : Prop :=
  special ∨ emergency

/-- 2-10-3(a,c).  Separation and traffic flow assignments, with and without a coordinator. -/
def Assignment (coordinator towerSeparation towerFlows coordinatorFlows : Prop) : Prop :=
  towerSeparation ∧ (coordinator → coordinatorFlows) ∧ (¬coordinator → towerFlows)

/-- 2-10-3(c)(2)(f).  Associate actions must reach the tower position immediately. -/
def Associate (acted immediate : Prop) : Prop :=
  acted → immediate

/-- 2-10-3(c)(1,2).  Required computer entries and strip markings for one instruction. -/
def Markings (computerDue computerDone stripDue stripDone : Prop) : Prop :=
  (computerDue → computerDone) ∧ (stripDue → stripDone)

end Demos.ATC.Radio
