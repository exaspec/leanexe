module

public import Demos.ATC.SafeguardsSpec

@[expose] public section

namespace Demos.ATC.Safeguards

def obstruction (jurisdiction identified study authorized removed marked lighted : UInt64) : UInt64 :=
  if jurisdiction ≤ 1 ∧ identified ≤ 1 ∧ study ≤ 1 ∧ authorized ≤ 1 ∧ removed ≤ 1 ∧ marked ≤ 1 ∧ lighted
      ≤ 1 then
    if jurisdiction = 0 ∨ identified = 0 ∨ study = 1 ∨ (authorized = 1 ∧ (removed = 1 ∨ marked = 1 ∨
      lighted = 1)) then 1 else 2
  else 0

def aidConstruction (adverse authorized prevented : UInt64) : UInt64 :=
  if adverse ≤ 1 ∧ authorized ≤ 1 ∧ prevented ≤ 1 then
    if adverse = 0 ∨ (authorized = 1 ∧ prevented = 1) then 1 else 2
  else 0

def aidSecurity (owned authorized protects assists : UInt64) : UInt64 :=
  if owned ≤ 1 ∧ authorized ≤ 1 ∧ protects ≤ 1 ∧ assists ≤ 1 then
    if authorized = 1 ∧ ((owned = 1 ∧ protects = 1) ∨ (owned = 0 ∧ assists = 1)) then 1 else 2
  else 0

def signals (authorized visual electronic : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ visual ≤ 1 ∧ electronic ≤ 1 then
    if authorized = 1 ∧ visual = 1 ∧ electronic = 1 then 1 else 2
  else 0

def publicEntry (authorized people vehicles area compliantFence : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ people ≤ 1 ∧ vehicles ≤ 1 ∧ area ≤ 1 ∧ compliantFence ≤ 1 then
    if (authorized = 1 ∧ people = 1 ∧ vehicles = 1) ∨ (area = 1 ∧ compliantFence = 1) then 1 else 2
  else 0

def blast (authorized people property : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ people ≤ 1 ∧ property ≤ 1 then
    if authorized = 1 ∧ people = 1 ∧ property = 1 then 1 else 2
  else 0

def workArea (construction unusable movement carrier : UInt64) : UInt64 :=
  if construction ≤ 1 ∧ unusable ≤ 1 ∧ movement ≤ 1 ∧ carrier ≤ 1 then
    if (construction = 1 ∨ unusable = 1) ∧ (movement = 1 ∨ carrier = 1) then 1 else 2
  else 0

def workAccess (equipment road affects : UInt64) : UInt64 :=
  if equipment ≤ 1 ∧ road ≤ 1 ∧ affects ≤ 1 then
    if (equipment = 1 ∨ road = 1) ∧ affects = 1 then 1 else 2
  else 0

def aidArea (adjacent degraded failure : UInt64) : UInt64 :=
  if adjacent ≤ 1 ∧ degraded ≤ 1 ∧ failure ≤ 1 then
    if adjacent = 1 ∧ (degraded = 1 ∨ failure = 1) then 1 else 2
  else 0

def marking (applies authorized marked : UInt64) : UInt64 :=
  if applies ≤ 1 ∧ authorized ≤ 1 ∧ marked ≤ 1 then
    if applies = 0 ∨ (authorized = 1 ∧ marked = 1) then 1 else 2
  else 0

def lighting (applies appropriate authorized lighted : UInt64) : UInt64 :=
  if applies ≤ 1 ∧ appropriate ≤ 1 ∧ authorized ≤ 1 ∧ lighted ≤ 1 then
    if applies = 0 ∨ appropriate = 0 ∨ (authorized = 1 ∧ lighted = 1) then 1 else 2
  else 0

def utilities (authorized procedures : UInt64) : UInt64 :=
  if authorized ≤ 1 ∧ procedures ≤ 1 then
    if authorized = 1 ∧ procedures = 1 then 1 else 2
  else 0

def restriction (uncorrected affected authorized usePlanned : UInt64) : UInt64 :=
  if uncorrected ≤ 1 ∧ affected ≤ 1 ∧ authorized ≤ 1 ∧ usePlanned ≤ 1 then
    if uncorrected = 0 ∨ affected = 0 ∨ authorized = 1 ∨ usePlanned = 0 then 1 else 2
  else 0

end Demos.ATC.Safeguards
