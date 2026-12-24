module

public import Demos.ATC.ProtectionSpec

@[expose] public section

namespace Demos.ATC.Protection

def power (superHeavy abnormal : UInt64) : UInt64 :=
  if superHeavy ≤ 1 ∧ abnormal ≤ 1 then
    if abnormal = 0 ∨ superHeavy = 0 then 1 else 2
  else 0

def hold (runway point : UInt64) : UInt64 :=
  if runway ≤ 1 ∧ point ≤ 1 then
    if point = 1 ∨ runway = 1 then 1 else 2
  else 0

def traffic (needed issued : UInt64) : UInt64 :=
  if needed ≤ 1 ∧ issued ≤ 1 then
    if issued = 1 ∨ needed = 0 then 1 else 2
  else 0

def integrity (ceiling vis controlled : UInt64) : UInt64 :=
  if controlled ≤ 1 then
    if controlled = 1 ∨ 800 ≤ ceiling ∧ 2000 ≤ vis then 1 else 2
  else 0

def glide (ceiling vis outer sight circle : UInt64) : UInt64 :=
  if outer ≤ 1 ∧ sight ≤ 1 ∧ circle ≤ 1 then
    if outer = 0 ∨ sight = 1 ∨ circle = 1 ∨ (800 ≤ ceiling ∧ 2000 ≤ vis) then 1 else 2
  else 0

def localizer (ceiling vis outer preceding generalApplies : UInt64) : UInt64 :=
  if outer ≤ 1 ∧ preceding ≤ 3 ∧ generalApplies ≤ 1 then
    if preceding ≠ 0 ∨ generalApplies = 1 ∨ outer = 0 ∨ (800 ≤ ceiling ∧ 2000 ≤ vis) then 1 else 2
  else 0

def inner (ceiling rvr atLimit marker inside distance : UInt64) : UInt64 :=
  if atLimit ≤ 1 ∧ marker ≤ 1 ∧ inside ≤ 1 then
    if (200 ≤ ceiling ∧ (2000 < rvr ∨ (atLimit = 0 ∧ rvr = 2000))) ∨ (marker = 1 ∧ inside = 0) ∨ (marker
      = 0 ∧ 500 ≤ distance) then 1 else 2
  else 0

def advisory (ceiling vis announced protectedArea prompt : UInt64) : UInt64 :=
  if announced ≤ 1 ∧ protectedArea ≤ 1 ∧ prompt ≤ 1 then
    if prompt = 1 ∨ announced = 0 ∨ protectedArea = 1 ∨ (ceiling < 800 ∧ vis < 2000) then 1 else 2
  else 0

def axis (bounded furthest line : UInt64) : UInt64 :=
  if bounded ≤ 1 then
    if furthest ≤ line ∧ bounded = 1 then 1 else 2
  else 0

def pofz (verticalApproach distance ceiling vis vehicle vertical : UInt64) : UInt64 :=
  if verticalApproach ≤ 1 ∧ vehicle ≤ 1 ∧ vertical ≤ 1 then
    if (vehicle = 0 ∧ vertical = 0) ∨ verticalApproach = 0 ∨ 2000 < distance ∨ (300 ≤ ceiling ∧ 750 ≤
      vis) then 1 else 2
  else 0

def ocs (verticalApproach distance ceiling vis penetrates vehicle height maintenance outside : UInt64) :
      UInt64 :=
  if verticalApproach ≤ 1 ∧ penetrates ≤ 1 ∧ vehicle ≤ 1 ∧ maintenance ≤ 1 ∧ outside ≤ 1 then
    if (outside = 1 ∧ maintenance = 1 ∧ height < 100 ∧ vehicle = 1) ∨ penetrates = 0 ∨ verticalApproach =
      0 ∨ 2000 < distance ∨ (800 ≤ ceiling ∧ 2000 ≤ vis) then 1 else 2
  else 0

def missed (verticalApproach ceiling vis zoneBlocked ocsBlocked issued : UInt64) : UInt64 :=
  if verticalApproach ≤ 1 ∧ zoneBlocked ≤ 1 ∧ ocsBlocked ≤ 1 ∧ issued ≤ 1 then
    if issued = 1 ∨ verticalApproach = 0 ∨ ((zoneBlocked = 0 ∨ (300 ≤ ceiling ∧ 750 ≤ vis)) ∧ (ocsBlocked
      = 0 ∨ (800 ≤ ceiling ∧ 2000 ≤ vis))) then 1 else 2
  else 0

end Demos.ATC.Protection
