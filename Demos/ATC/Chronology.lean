module

public import Demos.ATC.ChronologySpec

@[expose] public section

namespace Demos.ATC.Chronology

def possible (earlier later strict : UInt64) : UInt64 :=
  if strict ≤ 1 then
    if (strict = 0 ∧ earlier ≤ later) ∨ (strict = 1 ∧ earlier < later) then 1 else 2
  else 0

def assignable (floorTime lo hi distinct : UInt64) : UInt64 :=
  if distinct ≤ 1 then
    if lo ≤ hi ∧ ((distinct = 0 ∧ floorTime ≤ hi) ∨ (distinct = 1 ∧ floorTime < hi)) then 1 else 2
  else 0

end Demos.ATC.Chronology
