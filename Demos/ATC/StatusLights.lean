module

public import Demos.ATC.StatusLightsSpec

@[expose] public section

namespace Demos.ATC.StatusLights

def current (previous change : UInt64) : UInt64 :=
  if previous ≤ 1 ∧ change ≤ 2 then
    if change = 2 ∨ (change = 0 ∧ previous = 1) then 1 else 2
  else 0

def scan (partialView visual asde : UInt64) : UInt64 :=
  if partialView ≤ 1 ∧ visual ≤ 1 ∧ asde ≤ 1 then
    if visual = 1 ∧ (partialView = 0 ∨ asde = 1) then 1 else 2
  else 0

def shutdown (reported examined empty illuminated : UInt64) : UInt64 :=
  if reported ≤ 1 ∧ examined ≤ 1 ∧ empty ≤ 1 ∧ illuminated ≤ 1 then
    if reported = 1 ∧ examined = 1 ∧ empty = 1 ∧ illuminated = 1 then 1 else 2
  else 0

def reissue (required observedOff stillClear applicable : UInt64) : UInt64 :=
  if required ≤ 1 ∧ observedOff ≤ 1 ∧ stillClear ≤ 1 ∧ applicable ≤ 1 then
    if required = 1 ∧ observedOff = 1 ∧ stillClear = 1 ∧ applicable = 1 then 1 else 2
  else 0

def operational (powered trustworthy released : UInt64) : UInt64 :=
  if powered ≤ 1 ∧ trustworthy ≤ 1 ∧ released ≤ 1 then
    if powered = 1 ∧ trustworthy = 1 ∧ released = 1 then 1 else 2
  else 0

def requested (request adjusted : UInt64) : UInt64 :=
  if request ≤ 1 ∧ adjusted ≤ 1 then
    if request = 0 ∨ adjusted = 1 then 1 else 2
  else 0

end Demos.ATC.StatusLights
