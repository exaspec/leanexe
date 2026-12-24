module

public import Demos.ATC.PatternSpec

@[expose] public section

namespace Demos.ATC.Pattern

def phase (kind prior observation : UInt64) : UInt64 :=
  if 1 ≤ kind ∧ kind ≤ 3 ∧ prior ≤ 1 ∧ observation ≤ 3 then
    if prior = 1 ∨ kind = observation then 1 else 2
  else 0

def sequenceRule (needed adjusted hold readback : UInt64) : UInt64 :=
  if needed ≤ 1 ∧ adjusted ≤ 1 ∧ hold ≤ 1 ∧ readback ≤ 1 then
    if (needed = 0 ∨ adjusted = 1) ∧ (hold = 0 ∨ readback = 1) then 1 else 2
  else 0

def optionUse (tower approved : UInt64) : UInt64 :=
  if tower ≤ 1 ∧ approved ≤ 1 then
    if tower = 1 ∧ approved = 1 then 1 else 2
  else 0

def weather (same vfr visual : UInt64) : UInt64 :=
  if same ≤ 1 ∧ vfr ≤ 1 ∧ visual ≤ 1 then
    if vfr = 1 ∨ (same = 1 ∧ visual = 1) then 1 else 2
  else 0

def communication (radioA radioB trafficA trafficB : UInt64) : UInt64 :=
  if radioA ≤ 1 ∧ radioB ≤ 1 ∧ trafficA ≤ 1 ∧ trafficB ≤ 1 then
    if radioA = 1 ∧ radioB = 1 ∧ trafficA = 1 ∧ trafficB = 1 then 1 else 2
  else 0

def sameDirection (heavy third strip feet : UInt64) : UInt64 :=
  if heavy ≤ 1 ∧ third ≤ 1 ∧ strip ≤ 1 then
    if (heavy = 1 ∧ ((strip = 1 ∧ 600 ≤ feet) ∨ (strip = 0 ∧ 700 ≤ feet))) ∨ (heavy = 0 ∧ third = 1 ∧
      ((strip = 1 ∧ 400 ≤ feet) ∨ (strip = 0 ∧ 500 ≤ feet))) ∨ (heavy = 0 ∧ third = 0 ∧ ((strip = 1 ∧ 200
      ≤ feet) ∨ (strip = 0 ∧ 300 ≤ feet))) then 1 else 2
  else 0

def opposite (night strip feet : UInt64) : UInt64 :=
  if night ≤ 1 ∧ strip ≤ 1 then
    if (night = 1 ∧ strip = 0 ∧ 2800 ≤ feet) ∨ (night = 0 ∧ 1400 ≤ feet) then 1 else 2
  else 0

def restricted (height holding departing personnel warned traffic advised : UInt64) : UInt64 :=
  if holding ≤ 1 ∧ departing ≤ 1 ∧ personnel ≤ 1 ∧ warned ≤ 1 ∧ traffic ≤ 1 ∧ advised ≤ 1 then
    if 500 ≤ height ∧ holding = 0 ∧ departing = 0 ∧ (personnel = 0 ∨ warned = 1) ∧ ((traffic = 0 ∧
      personnel = 0) ∨ advised = 1) then 1 else 2
  else 0

def closedTraffic (answered approved compatible : UInt64) : UInt64 :=
  if answered ≤ 1 ∧ approved ≤ 1 ∧ compatible ≤ 1 then
    if answered = 1 ∧ (approved = 0 ∨ compatible = 1) then 1 else 2
  else 0

def overhead (standardAltitude standardDirection familiar altitude direction initialReport : UInt64) :
      UInt64 :=
  if standardAltitude ≤ 1 ∧ standardDirection ≤ 1 ∧ familiar ≤ 1 ∧ altitude ≤ 1 ∧ direction ≤ 1 ∧
      initialReport ≤ 1 then
    if initialReport = 1 ∧ (familiar = 1 ∨ ((standardAltitude = 1 ∨ altitude = 1) ∧ (standardDirection =
      1 ∨ direction = 1))) then 1 else 2
  else 0

def overheadBreak (standard stated reportRequired requested pathConflict timely : UInt64) : UInt64 :=
  if standard ≤ 1 ∧ stated ≤ 1 ∧ reportRequired ≤ 1 ∧ requested ≤ 1 ∧ pathConflict ≤ 1 ∧ timely ≤ 1 then
    if standard ≠ stated ∧ (reportRequired = 0 ∨ requested = 1) ∧ (pathConflict = 0 ∨ timely = 1) then 1
      else 2
  else 0

def overheadFlight (ifrPlan cancelledAtInitial vfr : UInt64) : UInt64 :=
  if ifrPlan ≤ 1 ∧ cancelledAtInitial ≤ 1 ∧ vfr ≤ 1 then
    if vfr = 1 ∧ (ifrPlan = 0 ∨ cancelledAtInitial = 1) then 1 else 2
  else 0

def practice (eligible procedure steps termination exchange traffic altitudeBefore : UInt64) : UInt64 :=
  if eligible ≤ 1 ∧ procedure ≤ 1 ∧ steps ≤ 1 ∧ termination ≤ 1 ∧ exchange ≤ 1 ∧ traffic ≤ 1 ∧
      altitudeBefore ≤ 1 then
    if eligible = 1 ∧ procedure = 1 ∧ steps = 1 ∧ termination = 1 ∧ exchange = 1 ∧ traffic = 1 ∧
      altitudeBefore = 1 then 1 else 2
  else 0

def reports (overheadMode entry lowKey position appropriate instruction : UInt64) : UInt64 :=
  if overheadMode ≤ 1 ∧ entry ≤ 1 ∧ lowKey ≤ 1 ∧ position ≤ 1 ∧ appropriate ≤ 1 ∧ instruction ≤ 1 then
    if appropriate = 1 ∧ instruction = 1 ∧ ((overheadMode = 1 ∧ entry = 1 ∧ lowKey = 1) ∨ (overheadMode =
      0 ∧ position = 1)) then 1 else 2
  else 0

end Demos.ATC.Pattern
