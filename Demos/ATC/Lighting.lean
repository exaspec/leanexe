module

public import Demos.ATC.LightingSpec

@[expose] public section

namespace Demos.ATC.Lighting

def emergency (known action : UInt64) : UInt64 :=
  if known ≤ 1 ∧ action ≤ 1 then
    if action = 1 ∨ known = 0 then 1 else 2
  else 0

def missing (start eta finish fuel found located uninterrupted : UInt64) : UInt64 :=
  if found ≤ 1 ∧ uninterrupted ≤ 1 then
    if start ≤ eta ∧ 30 ≤ eta - start ∧ start ≤ finish ∧ uninterrupted = 1 ∧
      ((fuel ≤ finish ∧ 30 ≤ finish - fuel) ∨ (found = 1 ∧ located ≤ finish)) then 1 else 2
  else 0

def reil (lit landed leftPattern finished operating : UInt64) : UInt64 :=
  if lit ≤ 1 ∧ landed ≤ 1 ∧ leftPattern ≤ 1 ∧ finished ≤ 1 ∧ operating ≤ 1 then
    if (operating = 0 ∧ (lit = 0 ∨ landed = 1 ∨ leftPattern = 1 ∨ finished = 1)) ∨
      (operating = 1 ∧ lit = 1 ∧ landed = 0 ∧ leftPattern = 0 ∧ finished = 0) then 1 else 2
  else 0

def slope (inUse operating : UInt64) : UInt64 :=
  if inUse ≤ 1 ∧ operating ≤ 1 then
    if operating = 1 ∨ inUse = 0 then 1 else 2
  else 0

def approach (night landing toServed approachMade ceiling vis requested judged contrary operating :
      UInt64) : UInt64 :=
  if night ≤ 1 ∧ landing ≤ 1 ∧ toServed ≤ 1 ∧ approachMade ≤ 1 ∧ requested ≤ 1 ∧ judged ≤ 1 ∧ contrary ≤
      1 ∧ operating ≤ 1 then
    if operating = 1 ∨ (requested = 0 ∧ (judged = 0 ∨ contrary = 1) ∧
      ((night = 1 ∧ landing = 0 ∧ toServed = 0) ∨
       (night = 0 ∧ ((1000 ≤ ceiling ∧ 5000 < vis) ∨ (toServed = 0 ∧ (approachMade = 0 ∨ landing =
      0)))))) then 1 else 2
  else 0

def flash (vis instrument requested judged contrary approachOn operating : UInt64) : UInt64 :=
  if instrument ≤ 1 ∧ requested ≤ 1 ∧ judged ≤ 1 ∧ contrary ≤ 1 ∧ approachOn ≤ 1 ∧ operating ≤ 1 then
    if (operating = 1 ∧ approachOn = 1) ∨
      (operating = 0 ∧ (3000 ≤ vis ∨ instrument = 0) ∧ requested = 0 ∧ (judged = 0 ∨ contrary = 1)) then
      1 else 2
  else 0

def changeover (vis hasRvr rvr requested judged contrary alsf ssalr : UInt64) : UInt64 :=
  if hasRvr ≤ 1 ∧ requested ≤ 1 ∧ judged ≤ 1 ∧ contrary ≤ 1 ∧ alsf ≤ 1 ∧ ssalr ≤ 1 then
    if ((vis ≤ 750 ∨ (hasRvr = 1 ∧ rvr ≤ 4000)) ∧
      (alsf = 1 ∨ (requested = 0 ∧ (judged = 0 ∨ contrary = 1)))) ∨
      (750 < vis ∧ (hasRvr = 0 ∨ 4000 < rvr) ∧ ssalr = 1) then 1 else 2
  else 0

def edge (night vis due ended operating : UInt64) : UInt64 :=
  if night ≤ 1 ∧ due ≤ 1 ∧ ended ≤ 1 ∧ operating ≤ 1 then
    if ended = 1 ∨ operating = 1 ∨ due = 0 ∨ (night = 0 ∧ 2000 ≤ vis) then 1 else 2
  else 0

def closure (notam flight unaffected : UInt64) : UInt64 :=
  if notam ≤ 1 ∧ flight ≤ 1 ∧ unaffected ≤ 1 then
    if notam = 0 ∨ (unaffected = 1 ∧ flight = 0) then 1 else 2
  else 0

def edgeChange (directive necessary requested adverse : UInt64) : UInt64 :=
  if directive ≤ 1 ∧ necessary ≤ 1 ∧ requested ≤ 1 ∧ adverse ≤ 1 then
    if necessary = 1 ∨ directive = 1 ∨ (adverse = 0 ∧ requested = 1) then 1 else 2
  else 0

def inform (possible told advance : UInt64) : UInt64 :=
  if possible ≤ 1 ∧ told ≤ 1 ∧ advance ≤ 1 then
    if (advance = 1 ∨ possible = 0) ∧ told = 1 then 1 else 2
  else 0

def turnoff (arrival taxiway beyond directive requested operating : UInt64) : UInt64 :=
  if arrival ≤ 1 ∧ taxiway ≤ 1 ∧ beyond ≤ 1 ∧ directive ≤ 1 ∧ requested ≤ 1 ∧ operating ≤ 1 then
    if operating = 1 ∨ (directive = 0 ∧ requested = 0 ∧ (arrival = 0 ∨ taxiway = 1 ∨ beyond = 1)) then 1
      else 2
  else 0

def fixed (beacon night below operating : UInt64) : UInt64 :=
  if beacon ≤ 1 ∧ night ≤ 1 ∧ below ≤ 1 ∧ operating ≤ 1 then
    if operating = 1 ∨ (night = 0 ∧ (below = 0 ∨ beacon = 0)) then 1 else 2
  else 0

end Demos.ATC.Lighting
