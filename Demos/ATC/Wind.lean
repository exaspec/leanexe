module

public import Demos.ATC.WindSpec

@[expose] public section

namespace Demos.ATC.Wind

def bulletin (last now atis onAir toAll : UInt64) : UInt64 :=
  if atis ≤ 1 ∧ onAir ≤ 1 ∧ toAll ≤ 1 then
    if last ≤ now ∧ (1200 ≤ now - last ∨ (atis = 1 ∧ onAir = 1) ∨ (atis = 0 ∧ toAll = 1)) then 1 else 2
  else 0

def direct (sent broadcast received : UInt64) : UInt64 :=
  if sent ≤ 1 ∧ broadcast ≤ 1 ∧ received ≤ 1 then
    if sent = 1 ∨ (received = 1 ∧ broadcast = 1) then 1 else 2
  else 0

def boundary (multiple quadrants airport displayed ordered : UInt64) : UInt64 :=
  if multiple ≤ 1 ∧ quadrants ≤ 1 ∧ airport ≤ 1 ∧ displayed ≤ 1 ∧ ordered ≤ 1 then
    if displayed = 1 ∧ airport = 1 ∧ (multiple = 0 ∨ (ordered = 1 ∧ quadrants = 1)) then 1 else 2
  else 0

def specific (requested supplied : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ supplied ≤ 1 then
    if supplied = 1 ∨ requested = 0 then 1 else 2
  else 0

def ribbon (multiple advisory follows appropriate exact edge outsideMsg : UInt64) : UInt64 :=
  if multiple ≤ 1 ∧ advisory ≤ 1 ∧ follows ≤ 1 ∧ appropriate ≤ 1 ∧ exact ≤ 1 ∧ edge ≤ 1 ∧ outsideMsg ≤ 1
      then
    if (edge = 0 ∨ outsideMsg = 1) ∧ ((multiple = 0 ∧ exact = 1) ∨
      (multiple = 1 ∧ appropriate = 1 ∧ advisory = 1 ∧ follows = 1)) then 1 else 2
  else 0

def oriented (requested judged issued : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ judged ≤ 1 ∧ issued ≤ 1 then
    if issued = 1 ∨ (requested = 0 ∧ judged = 0) then 1 else 2
  else 0

def line (faults withdrawn : UInt64) : UInt64 :=
  if faults ≤ 3 ∧ withdrawn ≤ 1 then
    if faults < 3 ∨ withdrawn = 1 then 1 else 2
  else 0

def outage (faults inop likely stated : UInt64) : UInt64 :=
  if faults ≤ 3 ∧ inop ≤ 1 ∧ likely ≤ 1 ∧ stated ≤ 1 then
    if stated = 1 ∨ likely = 0 ∨ (faults < 3 ∧ inop = 0) then 1 else 2
  else 0

def instruction (contrary : UInt64) : UInt64 :=
  if contrary ≤ 1 then
    if contrary = 0 then 1 else 2
  else 0

def other (assumed control alert traffic : UInt64) : UInt64 :=
  if assumed ≤ 1 ∧ control ≤ 1 ∧ alert ≤ 1 ∧ traffic ≤ 1 then
    if traffic = 1 ∧ alert = 1 ∧ control = 1 ∧ assumed = 0 then 1 else 2
  else 0

def resume (departure complete observed resumed alternate asked : UInt64) : UInt64 :=
  if departure ≤ 1 ∧ complete ≤ 1 ∧ observed ≤ 1 ∧ resumed ≤ 1 ∧ alternate ≤ 1 ∧ asked ≤ 1 then
    if ((departure = 0 ∧ (asked = 1 ∨ alternate = 1)) ∨
      (departure = 1 ∧ (observed = 1 ∨ resumed = 1))) ∧ complete = 1 then 1 else 2
  else 0

end Demos.ATC.Wind
