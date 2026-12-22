module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Briefing

/-! Terminal information duties from JO 7110.65BB Change 3.  The host supplies the applicable
flight and facility class, controlling minima, current information, and the evidence of each
transmission.  These checks concern individual duties.  Passing one does not establish clearance. -/

/-- 2-7-1(a,b).  Direct instrument or reporting station.  Millibar request to nearest station. -/
def Source (instrument station millibars askedNearest : Prop) : Prop :=
  (instrument ∨ station) ∧ (millibars → askedNearest)

/-- 2-7-1(c), 2-7-2(a).  USAF or USA estimate.  Terminal issuance for another airport. -/
def Altimeter (military estimated labeled otherAirport identified : Prop) : Prop :=
  (military ∧ estimated → labeled) ∧ (otherAirport → identified)

/-- 2-7-2(c)(2).  Terminal departure.  Written request by local operator, or scheduled air carrier. -/
def Outbound (specificRequest written scheduled givenSetting : Prop) : Prop :=
  ¬givenSetting → ¬specificRequest ∧ (written ∨ scheduled)

/-- 2-7-2(c)(3).  Tower omission requires sequencing or vectors by the responsible approach control. -/
def Inbound (tower sequenced vectors timely : Prop) : Prop :=
  ¬timely → tower ∧ (sequenced ∨ vectors)

/-- 2-7-2(c)(5).  Nonprecision approach with pressure falling rapidly in the weather remarks. -/
def Falling (nonprecision rapid changes practical : Prop) : Prop :=
  nonprecision ∧ rapid ∧ changes → practical

/-- 2-7-2(d).  Arriving pilot must obtain a setting from another source. -/
def Obtain (otherSource instructed : Prop) : Prop :=
  otherSource → instructed

/-- 3-9-1(b)(2).  Departure wind from a direct dial, wind shear system, or automated display. -/
def WindSource (dial shear automated : Prop) : Prop :=
  dial ∨ shear ∨ automated

/-- 3-9-1(c).  Time on request. -/
def TimeRequest (requested provided : Prop) : Prop :=
  requested → provided

/-- 3-9-1(d).  Below VFR conditions or, for IFR, below highest takeoff minima.  Before takeoff. -/
def OutWeather (official ifr belowVfr belowTakeoff ceiling visibility : Prop) : Prop :=
  official ∧ (belowVfr ∨ (ifr ∧ belowTakeoff)) → ceiling ∧ visibility

/-- 3-9-1(f).  Check density altitude where appropriate, except USAF. -/
def Density (usaf applicable advised : Prop) : Prop :=
  applicable ∧ ¬usaf → advised

/-- 3-9-1(e).  Movement area route for aircraft or vehicle. -/
def TaxiRoute (specific concise understandable : Prop) : Prop :=
  specific ∧ concise ∧ understandable

/-- 3-9-1(j), 3-10-1(m).  Departure depends on ATIS availability, arrival on the pilot's code. -/
def ShortNotice (arrival temporary permanent available reported numberAndWord : Prop) : Prop :=
  ((arrival ∧ (temporary ∨ permanent) ∧ ¬reported) ∨ (¬arrival ∧ temporary ∧ ¬available)) → numberAndWord

/-- 3-9-2(a).  Applicable gate hold.  Expected time of the engine startup advisory. -/
def GateTime (applicable expected : Prop) : Prop :=
  applicable → expected

/-- 3-9-2(b).  Advice on starting engines or reporting ready to taxi. -/
def Startup (applicable engines ready : Prop) : Prop :=
  applicable → engines ∨ ready

/-- 3-9-2(c).  Duty to approve a request when space and traffic permit. -/
def DelayArea (applicable request room traffic approved : Prop) : Prop :=
  applicable ∧ request ∧ room ∧ traffic → approved

/-- 3-9-2(d).  At termination, all aircraft on the applicable ground control and flight data frequencies.
    -/
def Ended (applicable allNotified : Prop) : Prop :=
  applicable → allNotified

/-- 3-9-3(a)(1).  Covered flight before takeoff.  Published frequency on an assigned or planned SID. -/
def Frequency (sid published issued beacon : Prop) : Prop :=
  (issued ∨ (sid ∧ published)) ∧ beacon

/-- 3-9-3(a)(2).  IFR military turboprop or turbojet other than transport or cargo. -/
def MilChange (ifr militaryTurbine transportCargo change : Prop) : Prop :=
  ifr ∧ militaryTurbine ∧ ¬transportCargo → change

/-- 3-9-3(a)(2).  Channel for urgent instructions to the affected military flight. -/
def Urgent (canOverride departure emergency : Prop) : Prop :=
  (canOverride → departure) ∧ (¬canOverride → emergency)

/-- 3-9-3(a)(3).  Applicability of the permission for transport or cargo before takeoff. -/
def Formation (usafTower ifr military transportCargo inFormation : Prop) : Prop :=
  usafTower ∧ ifr ∧ military ∧ transportCargo ∧ inFormation

/-- 3-9-3(b)(1).  Host judges about half a mile beyond the runway end for a covered flight. -/
def Contact (civil militaryTransportCargo aboutHalf further directed : Prop) : Prop :=
  (civil ∨ militaryTransportCargo) ∧ aboutHalf ∧ ¬further → directed

/-- 3-9-3(b)(2).  Covered military turbine after takeoff.  Altitude in feet above the surface. -/
def Radio (transportCargo : Prop) (height : Nat) (radioChange beaconChange : Prop) : Prop :=
  ¬transportCargo ∧ height < 2500 → ¬radioChange ∧ ¬beaconChange

/-- 3-9-10(a,i).  Runway preceding the takeoff clearance, with wind for USA, USN and USAF. -/
def Clearance (runwayFirst cleared military wind : Prop) : Prop :=
  runwayFirst ∧ cleared ∧ (military → wind)

/-- 3-9-10(h).  USAF, closest same-runway traffic on final within six miles. -/
def FinalTraffic (inRange differentFrequency departureAdvised arrivalAdvised : Prop) : Prop :=
  inRange → departureAdvised ∧ (differentFrequency → arrivalAdvised)

/-- 3-10-1(a).  Omission of pattern information for a left circle. -/
def Pattern (leftCircle specific : Prop) : Prop :=
  ¬specific → leftCircle

/-- 3-10-1(e,f,i).  One supplementary item, landing clearance, or available shear advisory when due. -/
def ExtraInfo (due supplied : Prop) : Prop :=
  due → supplied

/-- 3-10-1(g).  Requested position report at a pattern leg or a prominent, recognizable fix. -/
def Fix (leg prominent recognizable : Prop) : Prop :=
  ¬leg → prominent ∧ recognizable

/-- 3-10-1(h).  Either observation below basic VFR minima requires both items. -/
def InWeather (ceilingLow visibilityLow ceiling visibility : Prop) : Prop :=
  ceilingLow ∨ visibilityLow → ceiling ∧ visibility

/-- 3-10-2(a).  One applicable item to the facility with IFR jurisdiction. -/
def ForwardInfo (applicable agreement directive sent : Prop) : Prop :=
  applicable ∧ ¬agreement ∧ ¬directive → sent

/-- 3-10-2(b).  Instrument approach.  Ceiling in feet and visibility in thousandths of a mile. -/
def Changed (ceiling visibility : Nat) (belowCircling differsAtis differsForwarded currentIssued : Prop)
    : Prop :=
  (ceiling < 1000 ∨ visibility < 3000 ∨ belowCircling) ∧ (differsAtis ∨ differsForwarded) → currentIssued

end Demos.ATC.Briefing
