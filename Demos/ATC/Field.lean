module

public import Demos.ATC.FieldSpec

@[expose] public section

namespace Demos.ATC.Field

def codes (first middle last sentFirst sentMiddle sentLast reversed opposite notice atis : UInt64) :
      UInt64 :=
  if 1 ≤ first ∧ first ≤ 6 ∧ 1 ≤ middle ∧ middle ≤ 6 ∧ 1 ≤ last ∧ last ≤ 6 ∧ 1 ≤ sentFirst ∧ sentFirst ≤
      6 ∧ 1 ≤ sentMiddle ∧ sentMiddle ≤ 6 ∧ 1 ≤ sentLast ∧ sentLast ≤ 6 ∧ reversed ≤ 1 ∧ opposite ≤ 1 ∧
      notice ≤ 1 ∧ atis ≤ 1 then
    if middle = sentMiddle ∧ (first ≠ 6 ∨ middle ≠ 6 ∨ last ≠ 6) ∧
      ((reversed = 0 ∧ first = sentFirst ∧ last = sentLast) ∨
       (reversed = 1 ∧ atis = 0 ∧ opposite = 1 ∧ notice = 1 ∧
        first = sentLast ∧ last = sentFirst)) then 1 else 2
  else 0

def broadcast (onAir runway reportTime : UInt64) : UInt64 :=
  if onAir ≤ 1 ∧ runway ≤ 1 ∧ reportTime ≤ 1 then
    if reportTime = 1 ∧ runway = 1 ∧ onAir = 1 then 1 else 2
  else 0

def update (currentAtis verbal : UInt64) : UInt64 :=
  if currentAtis ≤ 1 ∧ verbal ≤ 1 then
    if verbal = 1 ∨ currentAtis = 1 then 1 else 2
  else 0

def ficon (requested workload issued : UInt64) : UInt64 :=
  if requested ≤ 1 ∧ workload ≤ 1 ∧ issued ≤ 1 then
    if issued = 1 ∨ requested = 0 ∨ workload = 0 then 1 else 2
  else 0

def accumulation (operatorSource pilotSource factual depthReport : UInt64) : UInt64 :=
  if operatorSource ≤ 1 ∧ pilotSource ≤ 1 ∧ factual ≤ 1 ∧ depthReport ≤ 1 then
    if depthReport = 1 ∧ factual = 1 ∧ (pilotSource = 1 ∨ operatorSource = 1) then 1 else 2
  else 0

def closedIls (used stepAllowed loss : UInt64) : UInt64 :=
  if used ≤ 1 ∧ stepAllowed ≤ 1 ∧ loss ≤ 1 then
    if used = 0 ∨ loss = 1 ∨ stepAllowed = 1 then 1 else 2
  else 0

def classify (quality asked : UInt64) : UInt64 :=
  if quality ≤ 6 ∧ asked ≤ 1 then
    if quality ≠ 0 ∨ asked = 1 then 1 else 2
  else 0

def braking (quality issued aircraftType portion described : UInt64) : UInt64 :=
  if 1 ≤ quality ∧ quality ≤ 6 ∧ issued ≤ 6 ∧ aircraftType ≤ 1 ∧ portion ≤ 1 ∧ described ≤ 1 then
    if aircraftType = 1 ∧ (described = 1 ∨ portion = 0) ∧ quality = issued then 1 else 2
  else 0

def reading (service requested sent : UInt64) : UInt64 :=
  if service ≤ 1 ∧ requested ≤ 1 ∧ sent ≤ 1 then
    if (service = 0 ∧ requested = 0) ∨ sent = 1 then 1 else 2
  else 0

def brakeAtis (quality compound weather announced : UInt64) : UInt64 :=
  if quality ≤ 6 ∧ compound ≤ 1 ∧ weather ≤ 1 ∧ announced ≤ 1 then
    if announced = 1 ∨ (weather = 0 ∧
      (quality ≤ 1 ∨ (compound = 0 ∧ (quality = 2 ∨ quality = 4)))) then 1 else 2
  else 0

def latest (report latestSent timely absenceSent : UInt64) : UInt64 :=
  if report ≤ 1 ∧ latestSent ≤ 1 ∧ timely ≤ 1 ∧ absenceSent ≤ 1 then
    if (report = 0 ∧ absenceSent = 1) ∨ (report = 1 ∧ timely = 1 ∧ latestSent = 1) then 1 else 2
  else 0

def weight (superHeavy possible included : UInt64) : UInt64 :=
  if superHeavy ≤ 1 ∧ possible ≤ 1 ∧ included ≤ 1 then
    if included = 1 ∨ superHeavy = 0 ∨ possible = 0 then 1 else 2
  else 0

def operatorNotice (quality notified : UInt64) : UInt64 :=
  if quality ≤ 6 ∧ notified ≤ 1 then
    if quality < 2 ∨ notified = 1 then 1 else 2
  else 0

end Demos.ATC.Field
