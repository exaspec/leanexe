module

public import Demos.ATC.LandingSpec

@[expose] public section

namespace Demos.ATC.Landing

def threshold (lead following feet arriving landed airborne clear beyond day landmarks rotor visual :
      UInt64) : UInt64 :=
  if 1 ≤ lead ∧ lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ arriving ≤ 1 ∧ landed ≤ 1 ∧ airborne ≤ 1 ∧
      clear ≤ 1 ∧ beyond ≤ 1 ∧ day ≤ 1 ∧ landmarks ≤ 1 ∧ rotor ≤ 1 ∧ visual ≤ 1 then
    if ((arriving = 1 ∧ landed = 1) ∨ (arriving = 0 ∧ airborne = 1)) ∧
      ((arriving = 1 ∧ clear = 1) ∨ (arriving = 0 ∧ beyond = 1) ∨
       (rotor = 1 ∧ visual = 1) ∨ (landmarks = 1 ∧ Spacing.srs lead following ≤ feet ∧
         (arriving = 0 ∨ day = 1 ∧ lead < 3 ∧ following < 3))) then 1 else 2
  else 0

def intersecting (arriving departed past airborne turning clear roll willHold : UInt64) : UInt64 :=
  if arriving ≤ 1 ∧ departed ≤ 1 ∧ past ≤ 1 ∧ airborne ≤ 1 ∧ turning ≤ 1 ∧ clear ≤ 1 ∧ roll ≤ 1 ∧
      willHold ≤ 1 then
    if (arriving = 0 ∨ clear = 1 ∨ roll = 1 ∧ willHold = 1 ∨ past = 1) ∧
      (arriving = 1 ∨ departed = 1 ∧ past = 1 ∨ airborne = 1 ∧ turning = 1) then 1 else 2
  else 0

def anticipate (separated observed expected lineup exceptionMet : UInt64) : UInt64 :=
  if separated ≤ 1 ∧ observed ≤ 1 ∧ expected ≤ 1 ∧ lineup ≤ 1 ∧ exceptionMet ≤ 1 then
    if separated = 1 ∨ observed = 1 ∧ expected = 1 ∧ (lineup = 0 ∨ exceptionMet = 1) then 1 else 2
  else 0

def inform (priorUnreported departureBefore lineup announced : UInt64) : UInt64 :=
  if priorUnreported ≤ 1 ∧ departureBefore ≤ 1 ∧ lineup ≤ 1 ∧ announced ≤ 1 then
    if announced = 1 ∨ priorUnreported = 0 ∧ departureBefore = 0 ∧ lineup = 0 then 1 else 2
  else 0

def alignment (wrong notified instruction timePermits verified needed : UInt64) : UInt64 :=
  if wrong ≤ 1 ∧ notified ≤ 1 ∧ instruction ≤ 1 ∧ timePermits ≤ 1 ∧ verified ≤ 1 ∧ needed ≤ 1 then
    if wrong = 0 ∨ notified = 1 ∧ (instruction = 1 ∨ timePermits = 1 ∧ verified = 1 ∧ needed = 0) then 1
      else 2
  else 0

def unseen (applicable notified restated : UInt64) : UInt64 :=
  if applicable ≤ 1 ∧ notified ≤ 1 ∧ restated ≤ 1 then
    if applicable = 0 ∨ notified = 1 ∧ restated = 1 then 1 else 2
  else 0

def turnoff (appropriate issued conflict hold : UInt64) : UInt64 :=
  if appropriate ≤ 1 ∧ issued ≤ 1 ∧ conflict ≤ 1 ∧ hold ≤ 1 then
    if (appropriate = 0 ∨ issued = 1) ∧ (conflict = 0 ∨ hold = 1) then 1 else 2
  else 0

def localTaxi (beforeHandoff entry instructions : UInt64) : UInt64 :=
  if beforeHandoff ≤ 1 ∧ entry ≤ 1 ∧ instructions ≤ 1 then
    if beforeHandoff = 0 ∧ entry = 0 ∨ instructions = 1 then 1 else 2
  else 0

def junction (required ground tower : UInt64) : UInt64 :=
  if required ≤ 1 ∧ ground ≤ 1 ∧ tower ≤ 1 then
    if required = 0 ∨ ground = 1 ∧ tower = 1 then 1 else 2
  else 0

def request (issued readback requested : UInt64) : UInt64 :=
  if issued ≤ 1 ∧ readback ≤ 1 ∧ requested ≤ 1 then
    if issued = 0 ∨ readback = 1 ∨ requested = 1 then 1 else 2
  else 0

def low (height holding departing people advised : UInt64) : UInt64 :=
  if holding ≤ 1 ∧ departing ≤ 1 ∧ people ≤ 1 ∧ advised ≤ 1 then
    if 500 ≤ height ∧ holding = 0 ∧ departing = 0 ∧ (people = 0 ∨ advised = 1) then 1 else 2
  else 0

end Demos.ATC.Landing
