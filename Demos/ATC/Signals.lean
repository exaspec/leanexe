module

public import Demos.ATC.SignalsSpec

@[expose] public section

namespace Demos.ATC.Signals

def meaningOf (audience signal meaning : UInt64) : UInt64 :=
  if 1 ≤ audience ∧ audience ≤ 3 ∧ 1 ≤ signal ∧ signal ≤ 6 ∧ 1 ≤ meaning ∧ meaning ≤ 12 then
    if (signal = 1 ∧ meaning = audience) ∨
      (signal = 2 ∧ (audience = 1 ∧ meaning = 4 ∨ audience = 2 ∧ meaning = 5)) ∨
      (signal = 3 ∧ (audience = 2 ∧ meaning = 7 ∨ audience ≠ 2 ∧ meaning = 6)) ∨
      (signal = 4 ∧ (audience = 1 ∧ meaning = 8 ∨ audience = 2 ∧ meaning = 9 ∨
        audience = 3 ∧ meaning = 10)) ∨
      (signal = 5 ∧ audience ≠ 2 ∧ meaning = 11) ∨
      (signal = 6 ∧ meaning = 12) then 1 else 2
  else 0

def communication (noRadio byLight : UInt64) : UInt64 :=
  if noRadio ≤ 1 ∧ byLight ≤ 1 then
    if noRadio = 0 ∨ byLight = 1 then 1 else 2
  else 0

def warning (converging collision mechanical unaware other warned : UInt64) : UInt64 :=
  if converging ≤ 1 ∧ collision ≤ 1 ∧ mechanical ≤ 1 ∧ unaware ≤ 1 ∧ other ≤ 1 ∧ warned ≤ 1 then
    if warned = 1 ∨ ((converging = 0 ∨ collision = 0) ∧ (mechanical = 0 ∨ unaware = 0) ∧ other = 0) then
      1 else 2
  else 0

def acknowledge (kind night gesture : UInt64) : UInt64 :=
  if 1 ≤ kind ∧ kind ≤ 4 ∧ night ≤ 1 ∧ 1 ≤ gesture ∧ gesture ≤ 8 then
    if (night = 1 ∧ (gesture = 5 ∨ (kind ≤ 2 ∧ gesture = 4) ∨ (2 < kind ∧ gesture = 6))) ∨
      (night = 0 ∧ ((kind = 1 ∧ gesture ≤ 2) ∨ (kind = 2 ∧ gesture = 3) ∨
        (2 < kind ∧ gesture = 7) ∨ (kind = 3 ∧ gesture = 8) ∨ (kind = 4 ∧ gesture = 5))) then 1 else 2
  else 0

def position (visual impossible operatorReport asde : UInt64) : UInt64 :=
  if visual ≤ 1 ∧ impossible ≤ 1 ∧ operatorReport ≤ 1 ∧ asde ≤ 1 then
    if asde = 1 ∨ visual = 1 ∨ operatorReport = 1 ∧ impossible = 1 then 1 else 2
  else 0

def scan (isLocal maxScan assisted : UInt64) : UInt64 :=
  if isLocal ≤ 1 ∧ maxScan ≤ 1 ∧ assisted ≤ 1 then
    if isLocal = 0 ∧ assisted = 1 ∨ isLocal = 1 ∧ maxScan = 1 then 1 else 2
  else 0

def designation (supervisor inCharge : UInt64) : UInt64 :=
  if supervisor ≤ 1 ∧ inCharge ≤ 1 then
    if inCharge = 1 ∨ supervisor = 1 then 1 else 2
  else 0

def alignment (speed aligned calmRunway advantage program : UInt64) : UInt64 :=
  if aligned ≤ 1 ∧ calmRunway ≤ 1 ∧ advantage ≤ 1 ∧ program ≤ 1 then
    if program = 1 ∨ advantage = 1 ∨ (speed < 50 ∧ calmRunway = 1) ∨ (50 ≤ speed ∧ aligned = 1) then 1
      else 2
  else 0

def priority (windYieldsToDelay windYieldsToCapacity windYieldsToNoise : UInt64) : UInt64 :=
  if windYieldsToDelay ≤ 1 ∧ windYieldsToCapacity ≤ 1 ∧ windYieldsToNoise ≤ 1 then
    if windYieldsToDelay = 0 ∧ windYieldsToCapacity = 0 ∧ windYieldsToNoise = 0 then 1 else 2
  else 0

def preference (honored practicable sensitive advised : UInt64) : UInt64 :=
  if honored ≤ 1 ∧ practicable ≤ 1 ∧ sensitive ≤ 1 ∧ advised ≤ 1 then
    if (practicable = 1 ∨ honored = 0) ∧ (advised = 1 ∨ sensitive = 0) then 1 else 2
  else 0

def stol (requested agreement : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ agreement ≤ 1 then
    if agreement = 1 ∨ requested = 1 then 1 else 2
  else 0

def lengthReport (requested issued : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ issued ≤ 1 then
    if issued = 1 ∨ requested = 0 then 1 else 2
  else 0

def tailwind (direction velocity calm : UInt64) : UInt64 :=
  if direction ≤ 1 ∧ velocity ≤ 1 ∧ calm ≤ 1 then
    if (velocity = 1 ∧ direction = 1) ∨ calm = 1 then 1 else 2
  else 0

end Demos.ATC.Signals
