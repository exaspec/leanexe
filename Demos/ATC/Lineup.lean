module

public import Demos.ATC.LineupSpec

@[expose] public section

namespace Demos.ATC.Lineup

def coexist (conflict full ceiling visibility : UInt64) : UInt64 :=
  if conflict ≤ 1 ∧ full ≤ 1 then
    if conflict = 0 ∨ full = 1 ∧ 800 ≤ ceiling ∧ 2000 ≤ visibility then 1 else 2
  else 0

def point (intersection visible verified departures : UInt64) : UInt64 :=
  if intersection ≤ 1 ∧ visible ≤ 1 ∧ verified ≤ 1 ∧ departures ≤ 1 then
    if visible = 1 ∨ intersection = 0 ∧ (verified = 1 ∨ departures = 1) then 1 else 2
  else 0

def afterDark (night intersection approved directive departures sole : UInt64) : UInt64 :=
  if night ≤ 1 ∧ intersection ≤ 1 ∧ approved ≤ 1 ∧ directive ≤ 1 ∧ departures ≤ 1 ∧ sole ≤ 1 then
    if night = 0 ∨ intersection = 0 ∨ approved = 1 ∧ directive = 1 ∧ departures = 1 ∧ sole = 1 then 1
      else 2
  else 0

def concurrent (day another staffed : UInt64) : UInt64 :=
  if day ≤ 1 ∧ another ≤ 1 ∧ staffed ≤ 1 then
    if day = 0 ∨ another = 0 ∨ staffed = 1 then 1 else 2
  else 0

def intersect (navy across : UInt64) : UInt64 :=
  if navy ≤ 1 ∧ across ≤ 1 then
    if navy = 0 ∨ across = 0 then 1 else 2
  else 0

def traffic (issued landed takingOff visible : UInt64) : UInt64 :=
  if issued ≤ 1 ∧ landed ≤ 1 ∧ takingOff ≤ 1 ∧ visible ≤ 1 then
    if issued = 1 ∨ (landed = 1 ∨ takingOff = 1) ∧ visible = 1 then 1 else 2
  else 0

def closest (present flying departingInformed : UInt64) : UInt64 :=
  if present ≤ 1 ∧ departingInformed ≤ 1 then
    if present = 0 ∨ 6000 < flying ∨ departingInformed = 1 then 1 else 2
  else 0

def adviseArrival (present lineup informed : UInt64) : UInt64 :=
  if present ≤ 1 ∧ lineup ≤ 1 ∧ informed ≤ 1 then
    if present = 0 ∨ lineup = 0 ∨ informed = 1 then 1 else 2
  else 0

def amend (position delivery holdShort holdPosition : UInt64) : UInt64 :=
  if position ≤ 2 ∧ delivery ≤ 1 ∧ holdShort ≤ 1 ∧ holdPosition ≤ 1 then
    if delivery = 0 ∨ (position ≠ 1 ∨ holdShort = 1) ∧ (position ≠ 2 ∨ holdPosition = 1) then 1 else 2
  else 0

def additional (inPosition military cleared continueHold taxiOff : UInt64) : UInt64 :=
  if inPosition ≤ 1 ∧ military ≤ 1 ∧ cleared ≤ 1 ∧ continueHold ≤ 1 ∧ taxiOff ≤ 1 then
    if military = 0 ∨ inPosition = 0 ∨ cleared = 1 ∨ continueHold = 1 ∨ taxiOff = 1 then 1 else 2
  else 0

def location (intersection mixed intersectionNamed endNamed : UInt64) : UInt64 :=
  if intersection ≤ 1 ∧ mixed ≤ 1 ∧ intersectionNamed ≤ 1 ∧ endNamed ≤ 1 then
    if (intersection = 0 ∨ intersectionNamed = 1) ∧ (intersection = 1 ∨ mixed = 0 ∨ endNamed = 1) then 1
      else 2
  else 0

def lengthWords (temporary permanent published fullLength shortenedAfter : UInt64) : UInt64 :=
  if temporary ≤ 1 ∧ permanent ≤ 1 ∧ published ≤ 1 ∧ fullLength ≤ 1 ∧ shortenedAfter ≤ 1 then
    if (temporary = 0 ∧ (permanent = 0 ∨ published = 1)) ∨ fullLength = 0 ∧ shortenedAfter = 1 then 1
      else 2
  else 0

def priorCrossing (complete noRoom noMarks cannotFinish named : UInt64) : UInt64 :=
  if complete ≤ 1 ∧ noRoom ≤ 1 ∧ noMarks ≤ 1 ∧ cannotFinish ≤ 1 ∧ named ≤ 1 then
    if complete = 1 ∨ cannotFinish = 1 ∧ named = 1 ∧ (noRoom = 1 ∨ noMarks = 1) then 1 else 2
  else 0

def delay (age additional : UInt64) : UInt64 :=
  if additional ≤ 1 then
    if age ≤ 90 ∨ additional = 1 then 1 else 2
  else 0

def rolling (heavy impliesRolling ashException : UInt64) : UInt64 :=
  if heavy ≤ 1 ∧ impliesRolling ≤ 1 ∧ ashException ≤ 1 then
    if heavy = 0 ∨ impliesRolling = 0 ∨ ashException = 1 then 1 else 2
  else 0

def holdForWake (small same heavy delayForWake : UInt64) : UInt64 :=
  if small ≤ 1 ∧ same ≤ 1 ∧ heavy ≤ 1 ∧ delayForWake ≤ 1 then
    if small = 0 ∨ same = 0 ∨ heavy = 0 ∨ delayForWake = 0 then 1 else 2
  else 0

end Demos.ATC.Lineup
