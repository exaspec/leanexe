module

public import Demos.ATC.EquipmentSpec

@[expose] public section

namespace Demos.ATC.Equipment

def raised (normal requested jetLanding failure indication exempt mayRemain up : UInt64) : UInt64 :=
  if normal ≤ 1 ∧ requested ≤ 1 ∧ jetLanding ≤ 1 ∧ failure ≤ 1 ∧ indication ≤ 1 ∧ exempt ≤ 1 ∧ mayRemain
      ≤ 1 ∧ up ≤ 1 then
    if (up = 1 ∧ (requested = 1 ∨ normal = 0 ∨ mayRemain = 1 ∨
        (jetLanding = 1 ∧ (failure = 1 ∨ indication = 1) ∧ exempt = 0))) ∨
      (up = 0 ∧ requested = 0 ∧
        (jetLanding = 0 ∨ (failure = 0 ∧ indication = 0) ∨ exempt = 1)) then 1 else 2
  else 0

def endChoice (approachRequested approachSelected : UInt64) : UInt64 :=
  if approachRequested ≤ 1 ∧ approachSelected ≤ 1 then
    if approachRequested = approachSelected then 1 else 2
  else 0

def remain (usaf senior departure transient military freezing malfunction advised : UInt64) : UInt64 :=
  if usaf ≤ 1 ∧ senior ≤ 1 ∧ departure ≤ 1 ∧ transient ≤ 1 ∧ military ≤ 1 ∧ freezing ≤ 1 ∧ malfunction ≤
      1 ∧ advised ≤ 1 then
    if (advised = 1 ∧ military = 1 ∧ (freezing = 1 ∨ malfunction = 1)) ∨
      (departure = 1 ∧ senior = 1 ∧ usaf = 1 ∧ (advised = 1 ∨ transient = 0)) then 1 else 2
  else 0

def cable (civil army published informed distance : UInt64) : UInt64 :=
  if civil ≤ 1 ∧ army ≤ 1 ∧ published ≤ 1 ∧ informed ≤ 1 ∧ distance ≤ 1 then
    if (civil = 0 ∧ army = 0) ∨ published = 1 ∨ (distance = 1 ∧ informed = 1) then 1 else 2
  else 0

def indication (requested pilotTold : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ pilotTold ≤ 1 then
    if pilotTold = 1 ∨ requested = 0 then 1 else 2
  else 0

def availability (requested timePermits advised : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ timePermits ≤ 1 ∧ advised ≤ 1 then
    if advised = 1 ∨ requested = 0 ∨ timePermits = 0 then 1 else 2
  else 0

def alarm (practice emergency notifications localProcedure immediate : UInt64) : UInt64 :=
  if practice ≤ 1 ∧ emergency ≤ 1 ∧ notifications ≤ 1 ∧ localProcedure ≤ 1 ∧ immediate ≤ 1 then
    if immediate = 1 ∨ (practice = 1 ∧ notifications = 1 ∧ localProcedure = 1 ∧ emergency = 0) then 1
      else 2
  else 0

def monitor (below operational : UInt64) : UInt64 :=
  if below ≤ 1 ∧ operational ≤ 1 then
    if operational = 1 ∨ below = 0 then 1 else 2
  else 0

def visible (whenAlarm middle checked : UInt64) : UInt64 :=
  if checked ≤ 1 then
    if checked = 1 ∨ middle ≤ whenAlarm then 1 else 2
  else 0

def unreliable (whenAlarm middle inner resolved clearedAt advised immediate : UInt64) : UInt64 :=
  if resolved ≤ 1 ∧ advised ≤ 1 ∧ immediate ≤ 1 then
    if (immediate = 1 ∧ advised = 1) ∨
      (whenAlarm < middle ∧ resolved = 1 ∧ clearedAt < middle) ∨
      (middle ≤ whenAlarm ∧ inner < whenAlarm) then 1 else 2
  else 0

end Demos.ATC.Equipment
