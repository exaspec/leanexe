module

@[expose] public section

/-! The word interface of the rescue and firefighting coverage checks.  Every result code is 1
met, 2 failed, 3 pending, 4 unknown, or 5 inconsistent, and 0 for refused words, which leave the
state words unchanged.  Times are seconds from a common epoch, and every comparison of a time
with a deadline is exact: it tests the order of the two times before it subtracts.

* `capability` keeps the evidence of the conditions of (d) in one word and answers an operation
  or an emergency of the operational record.
* `loss` keeps the record of one loss of a required vehicle in four words and answers the
  response duty, restoration within 48 hours, and the restriction.
* `drill` keeps one listed vehicle's view of the demonstration record in three words, `tally`
  folds the views of the listed vehicles, and `verdict` reads the fold with the roster's
  completeness. -/

namespace Demos.ATC.Rescue.Words

/-! ## The operational record -/

/-- Field `i` of the conditions word, for the procedures, the recall, the published notice, and the
direct notice to local carriers: 0 unknown, 1 established, 2 absent. -/
def field (s i : UInt64) : UInt64 := (s >>> (2 * i)) &&& 3

def setField (s i v : UInt64) : UInt64 := s ^^^ ((field s i ^^^ v) <<< (2 * i))

def fieldsOk (s : UInt64) : Bool :=
  s < 256 && field s 0 ≤ 2 && field s 1 ≤ 2 && field s 2 ≤ 2 && field s 3 ≤ 2

/-- The conditions of (d): 1 when all are established, 2 when one is absent, 4 otherwise. -/
def readiness (s : UInt64) : UInt64 :=
  if field s 0 == 1 && field s 1 == 1 && field s 2 == 1 && field s 3 == 1 then 1
  else if field s 0 == 2 || field s 1 == 2 || field s 2 == 2 || field s 3 == 2 then 2 else 4

/-- The least and the greatest Index that a word may stand for, 0 being unknown. -/
def lo (x : UInt64) : UInt64 := if x == 0 then 1 else x

def hi (x : UInt64) : UInt64 := if x == 0 then 5 else x

def least (x y : UInt64) : UInt64 := if x ≤ y then x else y

/-- The least and the greatest provided Index that a word may stand for: 0 unknown, 1 to 5 the
Index, and 6 capability below Index A, which stands for 0. -/
def provLo (x : UInt64) : UInt64 := if x == 0 || x == 6 then 0 else x

def provHi (x : UInt64) : UInt64 := if x == 0 then 5 else if x == 6 then 0 else x

/-- (a) through (d) for an operation with the required Index `r`, the group `l` of the longest
aircraft, and the provided Index `p`, under the conditions' outcome `d`.  The Index that the
operation needs is `r`, or the lesser of `l` and `r` when (d) holds.  The outcome is met when
the greatest need is at most the least provision, and failed when the least need exceeds the
greatest provision. -/
def operation (d r l p : UInt64) : UInt64 :=
  let worst := if d == 1 then least (hi l) (hi r) else hi r
  let best := if d == 2 then lo r else least (lo l) (lo r)
  if worst ≤ provLo p then 1 else if provHi p < best then 2 else 4

/-- (h)(1)(i) for an emergency: for each of the period of operations, the equipment, and the
personnel, 0 unknown, 1 yes, and 2 no. -/
def emergency (a b c : UInt64) : UInt64 :=
  if a == 2 || (b == 1 && c == 1) then 1 else if a == 1 && (b == 2 || c == 2) then 2 else 4

/-- One item of the operational record on the conditions word `s`.  Tags 1 to 4 record the
evidence `x` (0 unknown, 1 established, 2 absent) of the procedures, the recall, the published
notice, and the direct notice, and reply with the outcome of (d).  Tag 5 asks for an operation with
the required Index `x` and the longest group `y` (0 unknown, 1 to 5) and the provided Index `z`
(0 unknown, 1 to 5, 6 below Index A), and
tag 6 for an emergency with the period `x`, the equipment `y`, and the personnel `z` (0 unknown,
1 yes, 2 no).  Both leave the word unchanged, and other words are refused. -/
def capability (s tag x y z : UInt64) : UInt64 × UInt64 :=
  if !fieldsOk s then (s, 0)
  else if 1 ≤ tag && tag ≤ 4 && x ≤ 2 && y == 0 && z == 0 then
    let n := setField s (tag - 1) x
    (n, readiness n)
  else if tag == 5 && x ≤ 5 && y ≤ 5 && z ≤ 6 then (s, operation (readiness s) x y z)
  else if tag == 6 && x ≤ 2 && y ≤ 2 && z ≤ 2 then (s, emergency x y z)
  else (s, 0)

/-! ## The record of one loss -/

/-- The state of one loss: the time of the loss and of the latest event, the evidence recorded,
whether the record is contradictory, and three phases: the response (0 pending, 1 met, 2 failed,
3 unknown), the restoration (0 pending, 1 met, 2 failed), and the restriction (0 no finding,
1 failed, 2 unknown). -/
structure Loss where
  start : UInt64
  last : UInt64
  started : Bool
  restored : Bool
  available : Bool
  unavailable : Bool
  regional : Bool
  someCarriers : Bool
  eachCarrier : Bool
  authorized : Bool
  conflict : Bool
  response : UInt64
  restoration : UInt64
  restriction : UInt64
  deriving DecidableEq, Repr

def bit (b : Bool) (n : UInt64) : UInt64 := if b then n else 0

def packFlags (s : Loss) : UInt64 :=
  bit s.started 1 + bit s.restored 2 + bit s.available 4 + bit s.unavailable 8 +
    bit s.regional 16 + bit s.someCarriers 32 + bit s.eachCarrier 64 + bit s.authorized 128 +
    bit s.conflict 256

def packPhase (s : Loss) : UInt64 := s.response + s.restoration * 4 + s.restriction * 16

def unpackLoss (start last flags phase : UInt64) : Loss :=
  ⟨start, last, flags &&& 1 != 0, flags &&& 2 != 0, flags &&& 4 != 0, flags &&& 8 != 0,
    flags &&& 16 != 0, flags &&& 32 != 0, flags &&& 64 != 0, flags &&& 128 != 0,
    flags &&& 256 != 0, phase &&& 3, (phase >>> 2) &&& 3, (phase >>> 4) &&& 3⟩

def lossOk (flags phase : UInt64) : Bool :=
  flags < 512 && phase < 64 && (phase >>> 2) &&& 3 ≤ 2 && (phase >>> 4) &&& 3 ≤ 2

/-- A time `t` more than `d` seconds after `a`, exactly. -/
def past (a t d : UInt64) : Bool := a < t && t - a > d

/-- A time `t` at most `d` seconds after `a`, exactly. -/
def soon (a t d : UInt64) : Bool := t ≤ a || t - a ≤ d

def answered (s : Loss) : Bool := s.restored || (s.unavailable && s.regional && s.eachCarrier)

def mayAnswer (s : Loss) : Bool := s.restored || (!s.available && s.regional && s.someCarriers)

/-- One event of the record of a loss after the checks of the time and the record's start.  An
event more than 48 hours after the loss closes the response and the restoration that are still
pending, on the evidence before it. -/
def lossEvent (s : Loss) (tag t v : UInt64) : Loss :=
  let late := past s.start t 172800
  let s := { s with
    last := t,
    response := if s.response == 0 && late then (if mayAnswer s then 3 else 2) else s.response,
    restoration := if s.restoration == 0 && !s.restored && late then 2 else s.restoration }
  if tag == 2 then
    { s with
      restored := true
      restoration := if s.restoration == 0 && !late then 1 else s.restoration }
  else if tag == 3 then { s with available := true }
  else if tag == 4 then { s with unavailable := true }
  else if tag == 5 then { s with regional := true }
  else if tag == 6 then { s with someCarriers := true, eachCarrier := s.eachCarrier || v == 1 }
  else if tag == 7 then
    { s with response := if s.response == 0 then (if mayAnswer s then 3 else 2) else s.response }
  else if tag == 8 then { s with authorized := true }
  else if tag == 9 then
    if late && !s.restored && !s.authorized then
      { s with restriction :=
          if v == 2 then 1 else if v == 0 && s.restriction == 0 then 2 else s.restriction }
    else s
  else s

/-- One event of the record of a loss: the loss itself starts it, and any other event before it,
a second loss, or a decreasing time makes it contradictory.  The response becomes met as soon as
it is answered before its boundary.  Both availability findings make the response's outcome
inconsistent in `lossFindings`. -/
def lossStep (s : Loss) (tag t v : UInt64) : Loss :=
  if s.conflict then s
  else if tag == 1 then
    if s.started then { s with conflict := true }
    else { s with start := t, last := t, started := true }
  else if !s.started || t < s.last then { s with conflict := true }
  else
    let n := lossEvent s tag t v
    { n with response := if n.response == 0 && answered n then 1 else n.response }

def lossFindings (s : Loss) : UInt64 × UInt64 × UInt64 :=
  if s.conflict then (5, 5, 5)
  else
    (if s.available && s.unavailable then 5
      else if s.response == 0 then 3 else if s.response == 3 then 4 else s.response,
      if s.restoration == 0 then 3 else s.restoration,
      if s.restriction == 1 then 2 else if s.restriction == 2 then 4
      else if s.restored || s.authorized then 1 else 3)

/-- One event of the record of a loss on its state words.  Tags: 1 loss, 2 restoration,
3 replacement immediately available, 4 replacement not immediately available, 5 notice to the
Regional Airports Division Manager, 6 notice to the air carriers with `v` 1 when each carrier
using the airport was notified and 0 otherwise, 7 the boundary of immediate replacement or notice,
8 authorization by the Administrator, 9 an air carrier operation with `v` 0 unknown, 1 compatible,
and 2 incompatible with the Index of the remaining operative equipment, and 10 a clock
observation.  The results are the four state words and the outcomes of the response, the
restoration within 48 hours, and the restriction.  Refused are state words out of range, a tag
outside 1 to 10, and a value word that the tag does not take. -/
def loss (start last flags phase tag t v : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if !lossOk flags phase || tag == 0 || tag > 10 || (tag == 6 && v > 1) || (tag == 9 && v > 2) ||
      (tag != 6 && tag != 9 && v != 0) then (start, last, flags, phase, 0, 0, 0)
  else
    let n := lossStep (unpackLoss start last flags phase) tag t v
    let f := lossFindings n
    (n.start, n.last, packFlags n, packPhase n, f.1, f.2.1, f.2.2)

/-! ## Demonstrations -/

/-- One listed vehicle's view of the demonstration record: the alarm's time, the latest time, and
whether there is an alarm, a contradiction, an unidentified arrival or application within 3 and
within 4 minutes of the alarm, its arrival, its application, its first application after arrival
within 3 and within 4 minutes, and an event more than 3 and more than 4 minutes after the
alarm. -/
structure Watch where
  alarm : UInt64
  last : UInt64
  alarmed : Bool
  conflict : Bool
  unidentified3 : Bool
  unidentified4 : Bool
  arrived : Bool
  applied : Bool
  within3 : Bool
  within4 : Bool
  covers3 : Bool
  covers4 : Bool
  deriving DecidableEq, Repr

def packWatch (s : Watch) : UInt64 :=
  bit s.alarmed 1 + bit s.conflict 2 + bit s.unidentified3 4 + bit s.unidentified4 8 +
    bit s.arrived 16 + bit s.applied 32 + bit s.within3 64 + bit s.within4 128 +
    bit s.covers3 256 + bit s.covers4 512

def unpackWatch (alarm last flags : UInt64) : Watch :=
  ⟨alarm, last, flags &&& 1 != 0, flags &&& 2 != 0, flags &&& 4 != 0, flags &&& 8 != 0,
    flags &&& 16 != 0, flags &&& 32 != 0, flags &&& 64 != 0, flags &&& 128 != 0,
    flags &&& 256 != 0, flags &&& 512 != 0⟩

/-- One event of the demonstration record for the listed vehicle `k`.  An alarm starts a new
demonstration.  Before any alarm, an arrival or application of `k` or of an unidentified vehicle
is contradictory, and after it a decreasing time and an application of `k` before its arrival
are. -/
def drillStep (k : UInt64) (s : Watch) (tag v t : UInt64) : Watch :=
  if tag == 1 then
    ⟨t, t, true, t < s.last, false, false, false, false, false, false, false, false⟩
  else if !s.alarmed then
    { s with last := t, conflict := s.conflict || ((tag == 2 || tag == 3) && (v == k || v == 0)) }
  else
    let s1 := { s with
      last := t, conflict := s.conflict || t < s.last,
      covers3 := s.covers3 || past s.alarm t 180, covers4 := s.covers4 || past s.alarm t 240 }
    if (tag == 2 || tag == 3) && v == 0 then
      { s1 with
        unidentified3 := s.unidentified3 || soon s.alarm t 180
        unidentified4 := s.unidentified4 || soon s.alarm t 240 }
    else if tag == 2 && v == k then { s1 with arrived := true }
    else if tag == 3 && v == k then
      if !s.arrived then { s1 with conflict := true }
      else if s.applied then s1
      else { s1 with applied := true, within3 := soon s.alarm t 180, within4 := soon s.alarm t 240 }
    else s1

/-- One event of the demonstration record on the state words of the listed vehicle with key `k`.
Tags: 1 alarm, 2 arrival at the prescribed point, 3 beginning of agent application, and 4 clock
observation.  The vehicle word names the vehicle of tags 2 and 3, 0 for one the caller could not
identify, and is 0 for tags 1 and 4.  The results are the three state words and 1, or the words as
received and 0 for a key 0, a flags word above 1023, or a tag or vehicle word out of range. -/
def drill (k alarm last flags tag v t : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  if k == 0 || flags ≥ 1024 || tag == 0 || tag > 4 || ((tag == 1 || tag == 4) && v != 0) then
    (alarm, last, flags, 0)
  else
    let n := drillStep k (unpackWatch alarm last flags) tag v t
    (n.alarm, n.last, packWatch n, 1)

/-- The fold of the listed vehicles' views: the first view's alarm, latest time, alarm,
unidentified, and covering flags, whether any view is contradictory or differs from the first in
those, and whether one listed vehicle is within 3 minutes and every one within 4. -/
structure Tally where
  alarm : UInt64
  last : UInt64
  some : Bool
  alarmed : Bool
  conflict : Bool
  unidentified3 : Bool
  unidentified4 : Bool
  covers3 : Bool
  covers4 : Bool
  anyWithin3 : Bool
  allWithin4 : Bool
  deriving DecidableEq, Repr

def packTally (s : Tally) : UInt64 :=
  bit s.some 1 + bit s.alarmed 2 + bit s.conflict 4 + bit s.unidentified3 8 +
    bit s.unidentified4 16 + bit s.covers3 32 + bit s.covers4 64 + bit s.anyWithin3 128 +
    bit s.allWithin4 256

def unpackTally (alarm last flags : UInt64) : Tally :=
  ⟨alarm, last, flags &&& 1 != 0, flags &&& 2 != 0, flags &&& 4 != 0, flags &&& 8 != 0,
    flags &&& 16 != 0, flags &&& 32 != 0, flags &&& 64 != 0, flags &&& 128 != 0,
    flags &&& 256 != 0⟩

def tallyStep (acc : Tally) (s : Watch) : Tally :=
  if !acc.some then
    ⟨s.alarm, s.last, true, s.alarmed, s.conflict, s.unidentified3, s.unidentified4, s.covers3,
      s.covers4, s.within3, s.within4⟩
  else
    let differs := s.alarm != acc.alarm || s.last != acc.last || s.alarmed != acc.alarmed ||
      s.unidentified3 != acc.unidentified3 || s.unidentified4 != acc.unidentified4 ||
      s.covers3 != acc.covers3 || s.covers4 != acc.covers4
    { acc with
      conflict := acc.conflict || s.conflict || differs
      anyWithin3 := acc.anyWithin3 || s.within3
      allWithin4 := acc.allWithin4 && s.within4 }

/-- One listed vehicle's view folded into the tally words, from the tally words 0, 0, 0 for an
empty roster.  Tally words with flags above 511 are returned unchanged, and view words with flags
above 1023 mark the tally contradictory. -/
def tally (ta tl tf a l f : UInt64) : UInt64 × UInt64 × UInt64 :=
  if tf ≥ 512 then (ta, tl, tf)
  else if f ≥ 1024 then
    let acc := unpackTally ta tl tf
    let n := { acc with some := true, conflict := true }
    (n.alarm, n.last, packTally n)
  else
    let n := tallyStep (unpackTally ta tl tf) (unpackWatch a l f)
    (n.alarm, n.last, packTally n)

def verdictOf (s : Tally) (complete : Bool) : UInt64 :=
  if !s.some then 4
  else if s.conflict then 5
  else if !s.alarmed then 3
  else if (s.covers4 && !s.unidentified4 && !s.allWithin4) ||
      (complete && s.covers3 && !s.unidentified3 && !s.anyWithin3) then 2
  else if complete && s.anyWithin3 && s.allWithin4 then 1
  else if s.covers4 then 4
  else 3

/-- The outcome of the demonstration in progress from the tally words and the roster's
completeness `c`, 1 complete and 0 not, or 0 for tally flags above 511 or `c` above 1. -/
def verdict (ta tl tf c : UInt64) : UInt64 :=
  if tf ≥ 512 || c > 1 then 0 else verdictOf (unpackTally ta tl tf) (c == 1)

end Demos.ATC.Rescue.Words
