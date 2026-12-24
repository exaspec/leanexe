module

public import Demos.ATC.RightOfWaySpec

@[expose] public section

/-! The word program of the pilot tests of `Demos/ATC/RightOfWaySpec.lean`.  Each export takes
one word per fact, in the order of its parameters below, and returns one word.  A test or a
classification returns 1 or 2 and a priority table 1, 2, or 3 when every word is valid, and each
returns 0 otherwise.  A Boolean word is valid when it is 0 or 1, a class word when it is 1 for a
balloon, 2 for a glider, 3 for an airship, or 4 for any other powered aircraft, including a
powered-lift in either flight mode, and a course word when it is 0 for no change of course, 1 for
a change to the right, or 2 for a change to the left.
An altitude word is any word.  A malformed word gives 0 in every position, including one that the
result does not read (`Demos/ATC/RightOfWayProof.lean`).

| Export | Provision | Result |
|---|---|---|
| `vigilance` | §91.113(b) | test |
| `giveWay` | §91.113(b) | test |
| `distress` | §91.113(c) | table |
| `rightHand` | §91.113(d) | table |
| `categories` | §91.113(d) | table |
| `headOn` | §91.113(e) | test |
| `overtaken` | §91.113(f) | table |
| `overtaking` | §91.113(f) | test |
| `landing` | §91.113(g) | table |
| `forcing` | §91.113(g) | test |
| `lower` | §91.113(g) | table |
| `cutIn` | §91.113(g) | test |
| `waterVessels` | §91.115(a) | test |
| `waterGiveWay` | §91.115(a) | test |
| `crossing` | §91.115(b) | table |
| `waterHeadOn` | §91.115(c) | test |
| `waterOvertaken` | §91.115(d) | table |
| `waterOvertaking` | §91.115(d) | test |
| `care` | §91.115(e) | test |
| `night` | §91.209(a) | classification |
| `positionLights` | §91.209(a)(1) | test |
| `parking` | §91.209(a)(2) | test |
| `anchoring` | §91.209(a)(3) | test |
| `anticollision` | §91.209(b) | test |
| `groundCritical` | §135.100(c), (d) | classification |
-/

namespace Demos.ATC.RightOfWay

/-- A valid Boolean word. -/
def bit (w : UInt64) : Bool := w ≤ 1

/-- A valid class word. -/
def craft (w : UInt64) : Bool := 1 ≤ w && w ≤ 4

/-- A valid course word. -/
def course (w : UInt64) : Bool := w ≤ 2

/-- The truth that a Boolean word states. -/
def yes (w : UInt64) : Bool := w == 1

/-- A test's word from the validity of the input and the truth of the provision. -/
def test (ok holds : Bool) : UInt64 := if ok then (if holds then 1 else 2) else 0

/-- A priority table's word from the validity of the input and the right-of-way of each craft. -/
def table (ok own other : Bool) : UInt64 :=
  if ok then (if own then 1 else if other then 2 else 3) else 0

/-- A powered class: an airship or another powered aircraft. -/
def powered (c : UInt64) : Bool := c == 3 || c == 4

/-- The rules of §91.113(d) on different categories: class `a` over class `b`. -/
def outranks (a b : UInt64) (aTows bTows : Bool) : Bool :=
  (a == 1 && b != 1) || (a == 2 && powered b) || (a == 3 && b == 4 && !bTows) ||
    (powered a && aTows && powered b && !bTows)

/-! §91.113. -/

def vigilance (weather vigilant : UInt64) : UInt64 :=
  test (bit weather && bit vigilant) (!yes weather || yes vigilant)

def giveWay (priority gaveWay above under ahead wellClear : UInt64) : UInt64 :=
  test (bit priority && bit gaveWay && bit above && bit under && bit ahead && bit wellClear)
    (!yes priority || (yes gaveWay && (!(yes above || yes under || yes ahead) || yes wellClear)))

def distress (own other : UInt64) : UInt64 :=
  table (bit own && bit other) (yes own && !yes other) (yes other && !yes own)

def rightHand (same converging level headon ownRight otherRight : UInt64) : UInt64 :=
  let reach := yes same && yes converging && yes level && !yes headon
  table (bit same && bit converging && bit level && bit headon && bit ownRight &&
      bit otherRight)
    (reach && yes ownRight && !yes otherRight) (reach && yes otherRight && !yes ownRight)

def categories (same converging level headon own other ownTows otherTows : UInt64) :
    UInt64 :=
  let reach := !yes same && yes converging && yes level && !yes headon
  let first := outranks own other (yes ownTows) (yes otherTows)
  let second := outranks other own (yes otherTows) (yes ownTows)
  table (bit same && bit converging && bit level && bit headon && craft own &&
      craft other && bit ownTows && bit otherTows)
    (reach && first) (reach && second)

def headOn (headon turn : UInt64) : UInt64 :=
  test (bit headon && course turn) (!yes headon || turn == 1)

def overtaken (ownOvertaking otherOvertaking : UInt64) : UInt64 :=
  table (bit ownOvertaking && bit otherOvertaking)
    (yes otherOvertaking && !yes ownOvertaking) (yes ownOvertaking && !yes otherOvertaking)

def overtaking (overtakes turn wellClear : UInt64) : UInt64 :=
  test (bit overtakes && course turn && bit wellClear)
    (!yes overtakes || (turn == 1 && yes wellClear))

def landing (ownFinal otherFinal : UInt64) : UInt64 :=
  table (bit ownFinal && bit otherFinal)
    (yes ownFinal && !yes otherFinal) (yes otherFinal && !yes ownFinal)

def forcing (claims landed makingWay forced : UInt64) : UInt64 :=
  test (bit claims && bit landed && bit makingWay && bit forced)
    (!(yes claims && yes landed && yes makingWay) || !yes forced)

def lower (ownApproach otherApproach ownAltitude otherAltitude : UInt64) : UInt64 :=
  let both := yes ownApproach && yes otherApproach
  table (bit ownApproach && bit otherApproach)
    (both && ownAltitude < otherAltitude) (both && otherAltitude < ownAltitude)

def cutIn (ownApproach otherApproach ownAltitude otherAltitude otherFinal cut overtook :
    UInt64) : UInt64 :=
  let limited := yes ownApproach && yes otherApproach && ownAltitude < otherAltitude &&
    yes otherFinal
  test (bit ownApproach && bit otherApproach && bit otherFinal && bit cut && bit overtook)
    (!limited || (!yes cut && !yes overtook))

/-! §91.115. -/

def waterVessels (vessel clear unimpeded : UInt64) : UInt64 :=
  test (bit vessel && bit clear && bit unimpeded)
    (!yes vessel || (yes clear && yes unimpeded))

def waterGiveWay (priority gaveWay : UInt64) : UInt64 :=
  test (bit priority && bit gaveWay) (!yes priority || yes gaveWay)

def crossing (crosses ownRight otherRight : UInt64) : UInt64 :=
  table (bit crosses && bit ownRight && bit otherRight)
    (yes crosses && yes ownRight && !yes otherRight)
    (yes crosses && yes otherRight && !yes ownRight)

def waterHeadOn (headon turn wellClear : UInt64) : UInt64 :=
  test (bit headon && course turn && bit wellClear)
    (!yes headon || (turn == 1 && yes wellClear))

def waterOvertaken (ownOvertaking otherOvertaking : UInt64) : UInt64 :=
  table (bit ownOvertaking && bit otherOvertaking)
    (yes otherOvertaking && !yes ownOvertaking) (yes ownOvertaking && !yes otherOvertaking)

def waterOvertaking (overtakes turn wellClear : UInt64) : UInt64 :=
  test (bit overtakes && course turn && bit wellClear)
    (!yes overtakes || (turn != 0 && yes wellClear))

def care (risk careful limitations : UInt64) : UInt64 :=
  test (bit risk && bit careful && bit limitations)
    (!yes risk || (yes careful && yes limitations))

/-! §91.209. -/

def night (sunset unseen sunLow alaska : UInt64) : UInt64 :=
  test (bit sunset && bit unseen && bit sunLow && bit alaska)
    ((!yes alaska && yes sunset) || (yes alaska && (yes unseen || yes sunLow)))

def positionLights (period operating lit : UInt64) : UInt64 :=
  test (bit period && bit operating && bit lit) (!(yes period && yes operating) || yes lit)

def parking (period parks near illuminated lit marked : UInt64) : UInt64 :=
  test (bit period && bit parks && bit near && bit illuminated && bit lit && bit marked)
    (!(yes period && yes parks && yes near) || (yes illuminated || yes lit || yes marked))

def anchoring (period anchored lit exempt : UInt64) : UInt64 :=
  test (bit period && bit anchored && bit lit && bit exempt)
    (!(yes period && yes anchored) || (yes lit || yes exempt))

def anticollision (equipped operating lit off : UInt64) : UInt64 :=
  test (bit equipped && bit operating && bit lit && bit off)
    (!(yes equipped && yes operating) || (yes lit || yes off))

/-! §135.100(c) and (d). -/

def groundCritical (taxi vertical hover airTaxi takeoff landing : UInt64) : UInt64 :=
  test (bit taxi && bit vertical && bit hover && bit airTaxi && bit takeoff && bit landing)
    (yes taxi || (yes vertical && (yes hover || yes airTaxi)) || yes takeoff || yes landing)

end Demos.ATC.RightOfWay
