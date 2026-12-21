module

public import Demos.ATC.InstructionSpec

@[expose] public section

namespace Demos.ATC.Instruction

def authority (approved matchedPoint crossing verbal startsCross matchedRunway : UInt64) : UInt64 :=
  if approved ≤ 1 ∧ matchedPoint ≤ 1 ∧ crossing ≤ 1 ∧ verbal ≤ 1 ∧ startsCross ≤ 1 ∧ matchedRunway ≤ 1
      then
    if approved = 1 ∧ matchedPoint = 1 ∧ (crossing = 0 ∨ (verbal = 1 ∧ startsCross = 1 ∧ matchedRunway =
      1)) then 1 else 2
  else 0

def completion (verbal visual directive : UInt64) : UInt64 :=
  if verbal ≤ 1 ∧ visual ≤ 1 ∧ directive ≤ 1 then
    if verbal = 1 ∨ (visual = 1 ∧ directive = 1) then 1 else 2
  else 0

def frequency (directLocal ground coordinated directed : UInt64) : UInt64 :=
  if directLocal ≤ 1 ∧ ground ≤ 1 ∧ coordinated ≤ 1 ∧ directed ≤ 1 then
    if directLocal = 1 ∨ (ground = 1 ∧ coordinated = 1 ∧ directed = 1) then 1 else 2
  else 0

def activation (alreadyActive coordinated : UInt64) : UInt64 :=
  if alreadyActive ≤ 1 ∧ coordinated ≤ 1 then
    if alreadyActive = 1 ∨ coordinated = 1 then 1 else 2
  else 0

def exchange (identified locations intersection method : UInt64) : UInt64 :=
  if identified ≤ 1 ∧ locations ≤ 1 ∧ intersection ≤ 1 ∧ 1 ≤ method ∧ method ≤ 4 then
    if identified = 1 ∧ locations = 1 ∧ (intersection = 0 ∨ method ≤ 2) then 1 else 2
  else 0

def method (agreement specific radio light : UInt64) : UInt64 :=
  if agreement ≤ 1 ∧ specific ≤ 1 ∧ radio ≤ 1 ∧ light ≤ 1 then
    if agreement = 1 ∨ (specific = 1 ∧ (radio = 1 ∨ light = 1)) then 1 else 2
  else 0

def follow (observed complying unambiguous crossing clearance held : UInt64) : UInt64 :=
  if observed ≤ 1 ∧ complying ≤ 1 ∧ unambiguous ≤ 1 ∧ crossing ≤ 1 ∧ clearance ≤ 1 ∧ held ≤ 1 then
    if observed = 1 ∧ complying = 1 ∧ unambiguous = 1 ∧ (crossing = 0 ∨ clearance = 1 ∨ held = 1) then 1
      else 2
  else 0

def condition (arrivalMovement departureRoll : UInt64) : UInt64 :=
  if arrivalMovement ≤ 1 ∧ departureRoll ≤ 1 then
    if arrivalMovement = 0 ∧ departureRoll = 0 then 1 else 2
  else 0

def checks (specific unrestricted holdRequired holdGiven : UInt64) : UInt64 :=
  if specific ≤ 1 ∧ unrestricted ≤ 1 ∧ holdRequired ≤ 1 ∧ holdGiven ≤ 1 then
    if specific = 1 ∧ unrestricted = 0 ∧ (holdRequired = 0 ∨ holdGiven = 1) then 1 else 2
  else 0

def prefixType (aircraft runway wordCode appropriate : UInt64) : UInt64 :=
  if aircraft ≤ 1 ∧ runway ≤ 1 ∧ 1 ≤ wordCode ∧ wordCode ≤ 5 ∧ appropriate ≤ 1 then
    if appropriate = 1 ∧ wordCode ≠ 4 ∧ (wordCode ≠ 1 ∨ aircraft = 1) ∧ (wordCode ≠ 5 ∨ (aircraft = 0 ∧
      runway = 0)) then 1 else 2
  else 0

def lengthDue (requested military applicableDirective givenLength : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ military ≤ 1 ∧ applicableDirective ≤ 1 ∧ givenLength ≤ 1 then
    if givenLength = 1 ∨ (requested = 0 ∧ (military = 0 ∨ applicableDirective = 1)) then 1 else 2
  else 0

def distance (measured announced actualMeasurement : UInt64) : UInt64 :=
  if actualMeasurement ≤ 1 then
    if actualMeasurement = 1 ∧ announced = measured - measured % 50 then 1 else 2
  else 0

def fullLength (temporary permanent published : UInt64) : UInt64 :=
  if temporary ≤ 1 ∧ permanent ≤ 1 ∧ published ≤ 1 then
    if temporary = 0 ∧ (permanent = 0 ∨ published = 1) then 1 else 2
  else 0

def route (aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies : UInt64) :
      UInt64 :=
  if aircraftToRunway ≤ 1 ∧ runwayFirst ≤ 1 ∧ assignmentConfirmed ≤ 1 ∧ specific ≤ 1 ∧ omitted ≤ 1 ∧
      exceptionApplies ≤ 1 then
    if (aircraftToRunway = 0 ∨ (runwayFirst = 1 ∧ assignmentConfirmed = 1)) ∧ specific = 1 ∧ (omitted = 0
      ∨ (aircraftToRunway = 1 ∧ exceptionApplies = 1)) then 1 else 2
  else 0

def limit (runway toPoint fullRoute thenHold instructed : UInt64) : UInt64 :=
  if runway ≤ 1 ∧ toPoint ≤ 1 ∧ fullRoute ≤ 1 ∧ thenHold ≤ 1 ∧ instructed ≤ 1 then
    if instructed = 1 ∧ (toPoint = 1 ∨ (runway = 0 ∧ fullRoute = 1 ∧ thenHold = 1)) then 1 else 2
  else 0

def afterCrossing (specificPoint previouslyIssued issuedAfter : UInt64) : UInt64 :=
  if specificPoint ≤ 1 ∧ previouslyIssued ≤ 1 ∧ issuedAfter ≤ 1 then
    if specificPoint = 1 ∧ (previouslyIssued = 1 ∨ issuedAfter = 1) then 1 else 2
  else 0

def progressive (requested conditions reducedVisibility provided : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ conditions ≤ 1 ∧ reducedVisibility ≤ 1 ∧ provided ≤ 1 then
    if provided = 1 ∨ (requested = 0 ∧ conditions = 0 ∧ reducedVisibility = 0) then 1 else 2
  else 0

def urgency (withoutDelay trafficNeeded trafficGiven : UInt64) : UInt64 :=
  if withoutDelay ≤ 1 ∧ trafficNeeded ≤ 1 ∧ trafficGiven ≤ 1 then
    if withoutDelay = 1 ∧ (trafficNeeded = 0 ∨ trafficGiven = 1) then 1 else 2
  else 0

def approachHold (hold namedRunway namedArea : UInt64) : UInt64 :=
  if hold ≤ 1 ∧ namedRunway ≤ 1 ∧ namedArea ≤ 1 then
    if hold = 1 ∧ namedRunway = 1 ∧ namedArea = 1 then 1 else 2
  else 0

def power (heavy excess : UInt64) : UInt64 :=
  if heavy ≤ 1 ∧ excess ≤ 1 then
    if heavy = 0 ∨ excess = 0 then 1 else 2
  else 0

def wash (susceptible close taxiing : UInt64) : UInt64 :=
  if susceptible ≤ 1 ∧ close ≤ 1 ∧ taxiing ≤ 1 then
    if susceptible = 0 ∨ close = 0 ∨ taxiing = 0 then 1 else 2
  else 0

def proximity (holdRunway holdPoint trafficNeeded trafficGiven : UInt64) : UInt64 :=
  if holdRunway ≤ 1 ∧ holdPoint ≤ 1 ∧ trafficNeeded ≤ 1 ∧ trafficGiven ≤ 1 then
    if (holdRunway = 1 ∨ holdPoint = 1) ∧ (trafficNeeded = 0 ∨ trafficGiven = 1) then 1 else 2
  else 0

end Demos.ATC.Instruction
