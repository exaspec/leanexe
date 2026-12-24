module

@[expose] public section

/-! The word interface of the post-stop restriction.  The state of a visit is one word, a set of
the states that the records which the evidence may stand for reach, as a mask of 8 bits.  The
state of one record is an index below 8: bit 0 records the previous crossing, bit 1 the bar of a
stop, and bit 2 a violation.  The empty history has the mask 1, the set of the state 0.

An event has five words: a tag, the participant, the visit key, and the airport and strip of the
runway that its item names.  The tags 1 to 27 are those of the convoy interface, and tag 28 is a
fresh controller movement instruction, which names a runway.  The tags of items that name a runway
take its words, and the others take two zeros.  A participant, visit, airport, or strip word 0
is a missing name. -/

namespace Demos.ATC.VehicleStop.Words

/-- 1 when `x` names `y`, 2 when `x` is missing, and 0 when it names another. -/
def nameMatch (x y : UInt64) : UInt64 := if x == y then 1 else if x == 0 then 2 else 0

/-- Two bearings together: 0 when either names another, 1 when both name, and 2 otherwise. -/
def both (x y : UInt64) : UInt64 :=
  if x == 0 || y == 0 then 0 else if x == 1 && y == 1 then 1 else 2

def takesRunway (tag : UInt64) : Bool :=
  tag == 1 || tag == 7 || tag == 8 || tag == 9 || (11 ≤ tag && tag ≤ 14) || tag == 28

def tagOk (tag a s : UInt64) : Bool :=
  1 ≤ tag && tag ≤ 28 && (takesRunway tag || (a == 0 && s == 0))

/-- The effect of an item on the state of a record: 1 a stop transmission, 2 a fresh instruction,
3 a crossing instruction, 4 the record of the previous crossing, 5 an observed entry, and 0 none. -/
def effect (tag : UInt64) : UInt64 :=
  if tag == 5 then 1 else if tag == 28 then 2 else if tag == 1 then 3 else if tag == 17 then 4
  else if tag == 19 then 5 else 0

/-- The bearing of an event on the visit of participant `vp` with key `vk` on runway `(ra, rs)`:
1 when it concerns the visit, 0 when it concerns another, and 2 when it is unresolved.  Another
participant with the visit's key is unresolved.  The runway words count for the instructions of
tags 1 and 28. -/
def bearing (vp vk ra rs tag ep ek a s : UInt64) : UInt64 :=
  let key := nameMatch ek vk
  let who := both (if key == 1 && nameMatch ep vp == 0 then 2 else nameMatch ep vp) key
  if tag == 1 || tag == 28 then both who (both (nameMatch a ra) (nameMatch s rs)) else who

/-- The state of a record after an item of effect `k`, with a previous runway when `p`. -/
def next (p : Bool) (k j : UInt64) : UInt64 :=
  if k == 1 then j ||| 2
  else if k == 2 then j &&& 5
  else if k == 3 then (if !p || j &&& 1 == 1 then j &&& 5 else j)
  else if k == 4 then j ||| 1
  else if k == 5 then (if j &&& 2 == 2 then j ||| 4 else j)
  else j

/-- The state that state `j` reaches by an item of effect `k`, as a mask, when the mask `m` holds
state `j`, and the empty mask otherwise. -/
def reach (p : Bool) (k m j : UInt64) : UInt64 :=
  if (m >>> j) &&& 1 == 1 then 1 <<< next p k j else 0

/-- The states that the states of the mask `m` reach by an item of effect `k`. -/
def image (p : Bool) (k m : UInt64) : UInt64 :=
  reach p k m 0 ||| reach p k m 1 ||| reach p k m 2 ||| reach p k m 3 ||| reach p k m 4 |||
    reach p k m 5 ||| reach p k m 6 ||| reach p k m 7

/-- One event: the image for an event that concerns the visit, and the image added to the mask
for an unresolved one. -/
def advance (p : Bool) (vp vk ra rs m tag ep ek a s : UInt64) : UInt64 :=
  let k := effect tag
  let w := bearing vp vk ra rs tag ep ek a s
  if k == 0 || w == 0 then m else if w == 1 then image p k m else m ||| image p k m

/-- 1 when no state of the mask lies in `has`, 2 when every state does, and 3 otherwise. -/
def outcome (m has : UInt64) : UInt64 :=
  if m &&& has == 0 then 1 else if m &&& (255 ^^^ has) == 0 then 2 else 3

/-- The post-stop rule for an entry now, from the barred states 2, 3, 6, and 7. -/
def requirement (m : UInt64) : UInt64 := outcome m 204

/-- The post-stop rule for the recorded entries, from the states 4 to 7 of a violation. -/
def breach (m : UInt64) : UInt64 := outcome m 240

/-- One event for the visit of participant `vp` with key `vk` on runway `(ra, rs)`, with `pred` 1
when the route has a previous runway, from the state word `m`.  The results are the next state
word, the post-stop rule for an entry after the event, and the rule for the entries recorded so
far, each 1 met, 2 failed, and 3 unknown.  Refused words give `m` back with two zeros: a binding
word 0, a `pred` above 1, a state word 0 or above 255, a tag outside 1 to 28, and nonzero runway
words for a tag that names no runway. -/
def observe (vp vk ra rs pred m tag ep ek a s : UInt64) : UInt64 × UInt64 × UInt64 :=
  if vp == 0 || vk == 0 || ra == 0 || rs == 0 || pred > 1 || m == 0 || m > 255 ||
      !tagOk tag a s then (m, 0, 0)
  else
    let n := advance (pred == 1) vp vk ra rs m tag ep ek a s
    (n, requirement n, breach n)

end Demos.ATC.VehicleStop.Words
