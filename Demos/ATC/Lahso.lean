module

public import Demos.ATC.LahsoSpec

@[expose] public section

namespace Demos.ATC.Lahso

def elevationBand (e : UInt64) : UInt64 :=
  if e < 1000 then 0 else if e < 2000 then 1 else if e < 3000 then 2
  else if e < 4000 then 3 else if e < 5000 then 4 else if e < 6000 then 5
  else if e < 7000 then 6 else 7

def feetNeeded (g b : UInt64) : UInt64 :=
  if g = 0 then 0
  else if g = 2 ∧ b = 7 then 3500
  else if g ≤ 5 then 2000 + g * 500 + b * 50
  else (g - 1) * 1000 + b * 100

def lengthTest (g e specific measured published lda : UInt64) : UInt64 :=
  if g ≤ 10 ∧ published ≤ 1 then
    if g ≠ 0 ∧ (g ≠ 10 ∨ 8000 < specific) ∧ 2500 ≤ measured ∧
      (if g = 10 then specific else feetNeeded g (elevationBand e)) ≤ measured ∧
      (published = 0 ∨ (2500 ≤ lda ∧
        (if g = 10 then specific else feetNeeded g (elevationBand e)) ≤ lda)) then 1 else 2
  else 0

def longDistance (g e specific letter : UInt64) : UInt64 :=
  if g ≤ 10 ∧ letter ≤ 1 then
    if (if g = 10 then specific else feetNeeded g (elevationBand e)) ≤ 8000 ∨ letter = 1 then 1 else 2
  else 0

def configuration (approved listed agreement eligible adverse : UInt64) : UInt64 :=
  if approved ≤ 1 ∧ listed ≤ 1 ∧ agreement ≤ 1 ∧ eligible ≤ 1 ∧ adverse ≤ 1 then
    if adverse = 0 ∧ (approved = 1 ∧ agreement = 1) ∧ (listed = 1 ∧ eligible = 1) then 1 else 2
  else 0

def geometry (departure distance procedure : UInt64) : UInt64 :=
  if departure ≤ 1 ∧ procedure ≤ 1 then
    if procedure = 1 ∨ (departure = 1 ∨ 3000 < distance) ∧ (departure = 0 ∨ distance < 2000) then 1 else
      2
  else 0

def condition (dry clean belowGood : UInt64) : UInt64 :=
  if dry ≤ 1 ∧ clean ≤ 1 ∧ belowGood ≤ 1 then
    if belowGood = 0 ∧ clean = 1 ∧ dry = 1 then 1 else 2
  else 0

def wind (tail tenths : UInt64) : UInt64 :=
  if tail ≤ 1 then
    if tail = 0 ∨ tenths ≤ 29 then 1 else 2
  else 0

def resume (reported elapsed broadcast removed : UInt64) : UInt64 :=
  if reported ≤ 1 ∧ broadcast ≤ 1 ∧ removed ≤ 1 then
    if reported = 0 ∨ (broadcast = 0 ∨ removed = 1) ∧ 1200 ≤ elapsed then 1 else 2
  else 0

def guidance (carrier night electronic visual : UInt64) : UInt64 :=
  if carrier ≤ 1 ∧ night ≤ 1 ∧ electronic ≤ 1 ∧ visual ≤ 1 then
    if carrier = 0 ∨ visual = 1 ∨ night = 0 ∧ electronic = 1 then 1 else 2
  else 0

def weather (carrier visual special ceiling visibility ceilingMin visibilityMin : UInt64) : UInt64 :=
  if carrier ≤ 1 ∧ visual ≤ 1 ∧ special ≤ 1 then
    if (carrier = 1 ∧ special = 1 ∧ ceilingMin ≤ ceiling ∧ visibilityMin ≤ visibility) ∨
      ((carrier = 0 ∨ special = 0) ∧ 1000 ≤ ceiling ∧ 3000 ≤ visibility ∧
        (carrier = 0 ∨ visual = 1 ∨ 1500 ≤ ceiling ∧ 5000 ≤ visibility)) then 1 else 2
  else 0

def point (points markings bothInstalled working lights : UInt64) : UInt64 :=
  if markings ≤ 1 ∧ bothInstalled ≤ 1 ∧ working ≤ 2 ∧ lights ≤ 1 then
    if markings = 1 ∧ bothInstalled = 1 ∧ points = 1 ∧ 1 ≤ working ∧ (lights = 1 ∨ working = 2) then 1
      else 2
  else 0

def bar (carrier night signOut on failed : UInt64) : UInt64 :=
  if carrier ≤ 1 ∧ night ≤ 1 ∧ signOut ≤ 1 ∧ on ≤ 1 then
    if carrier = 0 ∧ night = 0 ∧ signOut = 0 ∨ on = 1 ∧ failed < 2 then 1 else 2
  else 0

def broadcast (mode named on : UInt64) : UInt64 :=
  if mode ≤ 2 ∧ named ≤ 1 ∧ on ≤ 1 then
    if on = 1 ∨ mode = 0 ∨ mode = 2 ∧ named = 0 then 1 else 2
  else 0

def crew (student experimental helicopter requested : UInt64) : UInt64 :=
  if student ≤ 1 ∧ experimental ≤ 1 ∧ helicopter ≤ 1 ∧ requested ≤ 1 then
    if (requested = 1 ∨ helicopter = 0) ∧ experimental = 0 ∧ student = 0 then 1 else 2
  else 0

def announcement (atis announced closed previous timely : UInt64) : UInt64 :=
  if atis ≤ 1 ∧ announced ≤ 1 ∧ closed ≤ 1 ∧ previous ≤ 1 ∧ timely ≤ 1 then
    if atis = 1 ∧ announced = 1 ∨ atis = 0 ∧ (closed = 1 ∧ previous = 1 ∨ timely = 1) then 1 else 2
  else 0

def lesser (simultaneous known noLoss lighter : UInt64) : UInt64 :=
  if simultaneous ≤ 1 ∧ known ≤ 1 ∧ noLoss ≤ 1 ∧ lighter ≤ 1 then
    if known = 0 ∨ lighter = 1 ∨ noLoss = 0 ∨ simultaneous = 0 then 1 else 2
  else 0

def traffic (directed first second ackFirst ackSecond time byClearance : UInt64) : UInt64 :=
  if directed ≤ 1 ∧ first ≤ 1 ∧ second ≤ 1 ∧ ackFirst ≤ 1 ∧ ackSecond ≤ 1 ∧ time ≤ 1 ∧ byClearance ≤ 1
      then
    if byClearance = 1 ∧ time = 1 ∧ directed = 1 ∧ (first = 1 ∧ ackFirst = 1) ∧
      (second = 1 ∧ ackSecond = 1) then 1 else 2
  else 0

def crossing (cross beyond informed acknowledged : UInt64) : UInt64 :=
  if cross ≤ 1 ∧ beyond ≤ 1 ∧ informed ≤ 1 ∧ acknowledged ≤ 1 then
    if informed = 1 ∧ acknowledged = 1 ∧ cross = 1 ∧ beyond = 1 then 1 else 2
  else 0

end Demos.ATC.Lahso
