module

public import Demos.ATC.VortexSpec

@[expose] public section

namespace Demos.ATC.Vortex

open Words

def geometry (p gap offset cross : UInt64) : UInt64 :=
  if 1 ≤ p ∧ p ≤ 13 ∧ cross ≤ 1 then
    if p = 1 ∨ p = 5 then if gap < 2500 then 1 else 2
    else if p = 2 ∨ p = 6 ∨ p = 9 then if gap < 700 ∨ cross = 1 then 1 else 2
    else if p = 3 then if 2500 ≤ gap ∧ cross = 1 then 1 else 2
    else if p = 7 ∨ p = 8 then if gap = 0 then 1 else 2
    else if p = 10 then if gap = 0 ∨ gap < 2500 ∧ 500 ≤ offset then 1 else 2
    else if cross = 1 then 1 else 2
  else 0

/-- 0 for a malformed request, 1 for no interval under this clause,
otherwise the required number of seconds. -/
def seconds (p lead following : UInt64) : UInt64 :=
  if 1 ≤ p ∧ p ≤ 13 ∧ lead ≤ 8 ∧ following ≤ 8 then
    let n := wakeSeconds (classOf lead) (classOf following)
    if p = 7 ∨ p = 8 then
      if (lead = 5 ∨ lead = 6 ∨ p = 8 ∧ lead = 7) ∧ following = 8 then 180 else 1
    else if n = 0 then 1
    else if p = 4 ∨ 11 ≤ p then n
    else if lead = 4 then
      if p = 2 then 120 else if p = 6 ∨ p = 9 then 180 else 1
    else if p = 1 ∨ p = 3 then n
    else if p = 5 ∨ p = 10 then n + 60 else 1
  else 0

def elapsed (s₀ s₁ t₀ t₁ d : UInt64) : UInt64 :=
  if s₁ < s₀ ∨ t₁ < t₀ then 5
  else if s₁ ≤ t₀ ∧ d ≤ t₀ - s₁ then 1
  else if s₀ ≤ t₁ ∧ d ≤ t₁ - s₀ then 4 else 2

def exception (p choice lead following distance pilot suggested army sameDirection
    successive visual reducing : UInt64) : UInt64 :=
  if 1 ≤ p ∧ p ≤ 13 ∧ 1 ≤ choice ∧ choice ≤ 3 ∧ lead ≤ 8 ∧ following ≤ 8 ∧
      pilot ≤ 1 ∧ suggested ≤ 1 ∧ army ≤ 1 ∧ sameDirection ≤ 1 ∧ successive ≤ 1 ∧
      visual ≤ 1 ∧ reducing ≤ 1 then
    if p = 7 then if choice = 1 ∧ pilot = 1 ∧ suggested = 0 then 1 else 2
    else if p < 8 ∨ 10 < p ∨ successive = 1 ∧ reducing = 1 then 2
    else if choice = 1 then if p = 8 ∧ pilot = 1 ∧ suggested = 0 then 1 else 2
    else if choice = 2 then if army = 0 ∧ sameDirection = 1 ∧ distance ≤ 500 then 1 else 2
    else if 0 < lead ∧ 0 < following ∧ successive = 1 ∧ visual = 1 then 1 else 2
  else 0

end Demos.ATC.Vortex
