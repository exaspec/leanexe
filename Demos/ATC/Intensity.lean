module

public import Demos.ATC.IntensitySpec

@[expose] public section

namespace Demos.ATC.Intensity

def three (night vis level : UInt64) : UInt64 :=
  if night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 3 then
    if (level = 3 ∧ (vis < 1000 ∨ (night = 0 ∧ vis < 2000))) ∨
      (level = 2 ∧ ((night = 0 ∧ 2000 ≤ vis ∧ vis ≤ 5000) ∨ (night = 1 ∧ 1000 ≤ vis ∧ vis < 3000))) ∨
      (level = 1 ∧ night = 1 ∧ 3000 ≤ vis) then 1 else 2
  else 0

def slope (threeStep period level : UInt64) : UInt64 :=
  if threeStep ≤ 1 ∧ period ≤ 2 ∧ 1 ≤ level ∧ level ≤ 3 then
    if (level = 1 ∧ (period = 2 ∨ (period = 1 ∧ threeStep = 0))) ∨
      (level = 2 ∧ ((period = 0 ∧ threeStep = 0) ∨ (period = 1 ∧ threeStep = 1))) ∨
      (level = 3 ∧ period = 0 ∧ threeStep = 1) then 1 else 2
  else 0

def path (night level : UInt64) : UInt64 :=
  if night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5 then
    if (level = 3 ∧ night = 1) ∨ (level = 4 ∧ night = 0) then 1 else 2
  else 0

def als (night vis hasRvr rvr level : UInt64) : UInt64 :=
  if night ≤ 1 ∧ hasRvr ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5 then
    if ((vis < 1000 ∨ (hasRvr = 1 ∧ rvr ≤ 6000)) ∧
      ((night = 0 ∧ level = 5) ∨ (night = 1 ∧ level = 3))) ∨
      (1000 ≤ vis ∧ (hasRvr = 0 ∨ 6000 < rvr) ∧
        ((night = 1 ∧ ((vis ≤ 3000 ∧ level = 2) ∨ (3000 < vis ∧ level = 1))) ∨
         (night = 0 ∧ ((vis < 3000 ∧ level = 4) ∨ (3000 ≤ vis ∧ vis < 5000 ∧ level = 3) ∨
          (5000 ≤ vis ∧ vis < 7000 ∧ level = 2))))) then 1 else 2
  else 0

def rail (night vis high fitted railOn : UInt64) : UInt64 :=
  if night ≤ 1 ∧ high ≤ 1 ∧ fitted ≤ 1 ∧ railOn ≤ 1 then
    if (fitted = 0 ∨ railOn = high) ∧ ((high = 1 ∧ vis < 3000) ∨
      (high = 0 ∧ 3000 ≤ vis ∧ night = 1)) then 1 else 2
  else 0

def unstaffed (threeStep linkAvailable activated level : UInt64) : UInt64 :=
  if threeStep ≤ 1 ∧ linkAvailable ≤ 1 ∧ activated ≤ 1 ∧ 1 ≤ level ∧ level ≤ 3 then
    if (threeStep = 0 ∧ level = 1) ∨ (threeStep = 1 ∧
      ((linkAvailable = 1 ∧ activated = 1) ∨ (linkAvailable = 0 ∧ level = 2))) then 1 else 2
  else 0

def high (night vis level : UInt64) : UInt64 :=
  if night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5 then
    if (level = 5 ∧ night = 0 ∧ vis < 1000) ∨
      (level = 4 ∧ ((night = 0 ∧ 1000 ≤ vis ∧ vis < 2000) ∨ (night = 1 ∧ vis < 1000))) ∨
      (level = 3 ∧ vis < 3000 ∧ (2000 ≤ vis ∨ (night = 1 ∧ 1000 ≤ vis))) ∨
      (night = 1 ∧ ((level = 2 ∧ 3000 ≤ vis ∧ vis ≤ 5000) ∨ (level = 1 ∧ 5000 < vis))) then 1 else 2
  else 0

def medium (night vis level : UInt64) : UInt64 :=
  if night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 3 then
    if (level = 3 ∧ (vis < 1000 ∨ (night = 0 ∧ vis < 2000))) ∨
      (level = 2 ∧ vis ≤ 3000 ∧ (2000 ≤ vis ∨ (night = 1 ∧ 1000 ≤ vis))) ∨
      (level = 1 ∧ night = 1 ∧ 3000 < vis) then 1 else 2
  else 0

def taxi (kind night vis level : UInt64) : UInt64 :=
  if 1 ≤ kind ∧ kind ≤ 3 ∧ night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5 then
    if (night = 0 ∧ vis < 1000 ∧ ((kind = 1 ∧ level = 1) ∨ (kind = 2 ∧ level = 3) ∨
      (kind = 3 ∧ level = 5))) ∨ (night = 1 ∧ ((kind = 1 ∧ level = 1) ∨
      (vis < 1000 ∧ ((kind = 2 ∧ level = 2) ∨ (kind = 3 ∧ level = 4))) ∨
      (1000 ≤ vis ∧ ((kind = 2 ∧ level = 1) ∨ (kind = 3 ∧ level = 3))))) then 1 else 2
  else 0

def exceptional (table night level directive requested necessary contrary : UInt64) : UInt64 :=
  if 1 ≤ table ∧ table ≤ 13 ∧ night ≤ 1 ∧ 1 ≤ level ∧ level ≤ 5 ∧ directive ≤ 1 ∧ requested ≤ 1 ∧
      necessary ≤ 1 ∧ contrary ≤ 1 then
    if requested = 1 ∨ ((table ≠ 5 ∨ night = 0 ∨ level < 4) ∧
      ((directive = 1 ∧ (table < 9 ∨ 10 < table)) ∨ (4 < table ∧ necessary = 1 ∧ contrary = 0))) then 1
      else 2
  else 0

end Demos.ATC.Intensity
