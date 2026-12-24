module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Atis

/-! JO 7110.65BB.  The caller supplies one linked broadcast sequence and a single pilot’s initial receipt, the content, whether an item remains current, and any later broadcast.  The numbers exception applies only to runway, wind, and altimeter.  A control instruction cannot be supplied by a broadcast. -/

/-- 2-9-1(a).  Letters numbered 1 through 26.  The authorized sequence is contiguous.  Use 0 for
    uninterrupted operation.  A previous letter in this sequence is assumed. -/
def Letter (first last previous gap proposed : Nat) : Prop :=
  first ≤ previous ∧ previous ≤ last ∧ ((43200 < gap ∨ previous = last) → proposed = first) ∧ (gap ≤
    43200 ∧ previous ≠ last → proposed = previous + 1)

/-- 2-9-1(a,b).  Reported opening and closing codes and a complete review before transmission. -/
def Recording (starts ends exceptionApplies checked : Prop) : Prop :=
  ((starts ∧ ends) ∨ exceptionApplies) ∧ checked

/-- 2-9-2(a).  New official weather includes a new report with unchanged values. -/
def ReplaceMessage (newWeather worseBraking relevantChange replaced : Prop) : Prop :=
  newWeather ∨ worseBraking ∨ relevantChange → replaced

/-- 2-9-2(d).  An ATIS code change requires a broadcast and known pertinent changes on all appropriate
    frequencies. -/
def Update (allFrequencies known included : Prop) : Prop :=
  allFrequencies ∧ (known → included)

/-- 2-9-2(c)(1).  Initial contact at a facility using ATIS. -/
def Confirm (correctCode asked : Prop) : Prop :=
  ¬correctCode → asked

/-- 2-9-2(c)(2).  The pilot cannot receive ATIS.  All items refer to pertinent current information. -/
def Direct (weather runway procedures notices conditions : Prop) : Prop :=
  weather ∧ runway ∧ procedures ∧ notices ∧ conditions

/-- 2-9-2(b,d), 3-9-1(a,b), 3-10-1.  Test one pertinent information item at a time.  Only runway, wind,
    and altimeter qualify under the numbers exception.  Acknowledgment refers to the original message. -/
def Item (directly rapid basic numbers acknowledged contained current changedBroadcast : Prop) : Prop :=
  directly ∨ (¬rapid ∧ ((basic ∧ numbers) ∨ (acknowledged ∧ ((contained ∧ current) ∨ changedBroadcast))))

/-- 2-9-2(b).  Rapid change requires a statement identifying where the latest information will be issued.
    -/
def RapidChange (rapid announced : Prop) : Prop :=
  rapid → announced

/-- 2-9-3(d).  Ceiling in feet and visibility in thousandths of a statute mile. -/
def Sky (ceiling visibility : Nat) (included : Prop) : Prop :=
  ¬included → 5000 < ceiling ∧ 5000 < visibility

/-- 2-9-3(e,f).  The host selects an arrival, departure, or combined message. -/
def Runways (arrival instrumentMatches landingNamed departureOnly differs departureNamed : Prop) : Prop
    :=
  (arrival ∧ ¬instrumentMatches → landingNamed) ∧ (departureNamed ↔ (departureOnly ∨ differs))

/-- 2-9-3(h).  Completed days since a permanent shortening.  Temporary means construction remains in
    progress. -/
def Shortened (temporary permanent : Prop) (days : Nat) (published warning word lengthFromNotice : Prop)
    : Prop :=
  temporary ∨ (permanent ∧ (days < 30 ∨ ¬published)) → warning ∧ word ∧ lengthFromNotice

/-- 2-9-3(o,p).  Hold-short readback reminder and initial contact instruction.  Days since
    implementation. -/
def Reminder (days : Nat) (manager noIncrease holdReminder acknowledgment : Prop) : Prop :=
  (holdReminder ∨ (60 ≤ days ∧ manager ∧ noIncrease)) ∧ acknowledgment

/-- 2-9-3(a,g,n).  The caller selects the applicable elements for this operation and evaluates each group
    against the current report. -/
def IssueInfo (identification utc wind weather remarks approach closures notices hazards shear : Prop) :
    Prop :=
  identification ∧ utc ∧ wind ∧ weather ∧ remarks ∧ approach ∧ closures ∧ notices ∧ hazards ∧ shear

/-- 2-9-3(c).  Completed seconds after the last report.  Contents as reported. -/
def Illumination (elapsed : Nat) (timeAndPlace altitude color direction : Prop) : Prop :=
  elapsed < 3600 → timeAndPlace ∧ altitude ∧ color ∧ direction

/-- 2-9-3(b).  Required contents of an applicable safety alert. -/
def Alert (nature location source timeKnown timeGiven diversion : Prop) : Prop :=
  nature ∧ location ∧ source ∧ (timeKnown → timeGiven) ∧ diversion

end Demos.ATC.Atis
