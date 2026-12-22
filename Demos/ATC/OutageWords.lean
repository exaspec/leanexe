module

@[expose] public section

/-! The word interface of the evidence of a material change of rescue and firefighting
capability.  Every result code is 1 met, 2 failed, 3 pending, 4 unknown, or 5 inconsistent, and 0
for refused words, which leave the state words unchanged.  A fact word is 0 unknown, 1
established, and 2 absent.

* `outage` keeps the evidence of one change, under its positive key, in three words, takes the
  events of every change with their keys, and answers the notice to carriers, the NOTAM content,
  the closure at zero, the inspector notice, the operations during zero capability, the
  capability now, and the closure now.
* `permit` joins two outcome words: the host folds it over the capability now of every change,
  from 1, and joins the result with the coverage reply of `Rescue.capability` for a proposed
  operation. -/

namespace Demos.ATC.Outage.Words

/-- The state of one change: the latest time, whether its change is recorded, whether the record
is contradictory, its facts (0 unknown, 1 yes, 2 no), whether the boundary has passed, for each
immediate duty whether an event before the boundary met it and whether one may have, whether
capability returned, whether an air carrier operation was observed before that, and whether a
closing NOTAM of the change was issued or one of unknown closure. -/
structure State where
  last : UInt64
  started : Bool
  conflict : Bool
  unable : UInt64
  zero : UInt64
  passed : Bool
  carrierDone : Bool
  carrierMay : Bool
  contentDone : Bool
  contentMay : Bool
  closureDone : Bool
  closureMay : Bool
  inspectorDone : Bool
  inspectorMay : Bool
  restored : Bool
  operated : Bool
  closed : Bool
  closedMay : Bool
  deriving DecidableEq, Repr

def bit (b : Bool) (n : UInt64) : UInt64 := if b then n else 0

/-- The facts word: started 1, conflict 2, unable in bits 2 and 3, zero in bits 4 and 5, passed
64, restored 128, and operated 256. -/
def packFacts (s : State) : UInt64 :=
  bit s.started 1 + bit s.conflict 2 + s.unable * 4 + s.zero * 16 + bit s.passed 64 +
    bit s.restored 128 + bit s.operated 256

/-- The duties word, one bit for each flag of the duties and the closure. -/
def packDuties (s : State) : UInt64 :=
  bit s.carrierDone 1 + bit s.carrierMay 2 + bit s.contentDone 4 + bit s.contentMay 8 +
    bit s.closureDone 16 + bit s.closureMay 32 + bit s.inspectorDone 64 + bit s.inspectorMay 128 +
    bit s.closed 256 + bit s.closedMay 512

def unpack (last facts duties : UInt64) : State :=
  ⟨last, facts &&& 1 != 0, facts &&& 2 != 0, (facts >>> 2) &&& 3, (facts >>> 4) &&& 3,
    facts &&& 64 != 0, duties &&& 1 != 0, duties &&& 2 != 0, duties &&& 4 != 0, duties &&& 8 != 0,
    duties &&& 16 != 0, duties &&& 32 != 0, duties &&& 64 != 0, duties &&& 128 != 0,
    facts &&& 128 != 0, facts &&& 256 != 0, duties &&& 256 != 0, duties &&& 512 != 0⟩

def stateOk (facts duties : UInt64) : Bool :=
  facts < 512 && (facts >>> 2) &&& 3 ≤ 2 && (facts >>> 4) &&& 3 ≤ 2 && duties < 1024

/-- The words of an act: tags 1 change (x unable, y zero), 2 carrier notice (x listed, y matching,
z channel), 3 NOTAM (x matching, y closes), 4 inspector notice (x accompanies), 5 boundary,
6 operation, 7 return of capability, and 8 clock observation, with fact words at most 2 and 0 in
every unused place. -/
def actOk (tag x y z : UInt64) : Bool :=
  if tag == 1 || tag == 3 then x ≤ 2 && y ≤ 2 && z == 0
  else if tag == 2 then x ≤ 2 && y ≤ 2 && z ≤ 2
  else if tag == 4 then x ≤ 2 && y == 0 && z == 0
  else 5 ≤ tag && tag ≤ 8 && x == 0 && y == 0 && z == 0

/-- One event of the change after the checks of its start and time: each flag grows by the event,
and the duties' flags only before the boundary. -/
def advance (s : State) (tag x y z t : UInt64) : State :=
  let early := !s.passed
  { s with
    last := t
    passed := s.passed || tag == 5
    carrierDone := s.carrierDone || (early && (tag == 2 && x == 1 && y == 1 && z == 1))
    carrierMay := s.carrierMay || (early && (tag == 2 && x != 2 && y != 2 && z != 2))
    contentDone := s.contentDone || (early && (tag == 3 && x == 1))
    contentMay := s.contentMay || (early && (tag == 3 && x != 2))
    closureDone := s.closureDone || (early && (tag == 3 && y == 1))
    closureMay := s.closureMay || (early && (tag == 3 && y != 2))
    inspectorDone := s.inspectorDone || (early && (tag == 4 && x == 1))
    inspectorMay := s.inspectorMay || (early && (tag == 4 && x != 2))
    restored := s.restored || tag == 7
    operated := s.operated || (tag == 6 && !s.restored)
    closed := s.closed || (tag == 3 && y == 1)
    closedMay := s.closedMay || (tag == 3 && y == 0) }

/-- One event of the change: the change itself starts the record, and an event before it, a
second change, a decreasing time, or a change at zero that states the airport able makes the record
contradictory, which it stays. -/
def step (s : State) (tag x y z t : UInt64) : State :=
  if s.conflict then s
  else if tag == 1 then
    if s.started then { s with conflict := true }
    else { s with last := t, started := true, unable := x, zero := y, conflict := y == 1 && x == 2 }
  else if !s.started || t < s.last then { s with conflict := true }
  else advance s tag x y z t

/-- The outcome of an immediate duty that applies with the fact word `applies`. -/
def duty (applies : UInt64) (done may passed : Bool) : UInt64 :=
  if done || applies == 2 then 1 else if passed then (if applies == 1 && !may then 2 else 4)
  else 3

/-- The notice duties apply when the airport is unable or at zero. -/
def notifyWord (u z : UInt64) : UInt64 :=
  if u == 1 || z == 1 then 1 else if u == 2 && z == 2 then 2 else 0

/-- The findings: notice to carriers, NOTAM content, closure, inspector notice, operations during
zero capability, the capability now, and the closure now. -/
def findings (s : State) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if s.conflict then (5, 5, 5, 5, 5, 5, 5)
  else if !s.started then (1, 1, 1, 1, 1, 1, 3)
  else
    let n := notifyWord s.unable s.zero
    (duty n s.carrierDone s.carrierMay s.passed, duty n s.contentDone s.contentMay s.passed,
      duty s.zero s.closureDone s.closureMay s.passed,
      duty s.zero (s.inspectorDone && s.closureDone) (s.inspectorMay && s.closureMay) s.passed,
      if s.zero == 2 then 1 else if s.operated then (if s.zero == 1 then 2 else 4)
        else if s.restored then 1 else 3,
      if s.zero == 2 || s.restored then 1 else if s.zero == 1 then 2 else 4,
      if s.closed then 1 else if s.closedMay then 4 else 3)

/-- One event of the stream on the state words of the change `k`.  The event's key names its
change: an event of another change leaves the words, and an event of `k` advances them.  The
results are the three state words and the seven findings.  Refused are a key `k` or event key 0,
state words out of range, and act words that `actOk` refuses. -/
def outage (k last facts duties key tag x y z t : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if k == 0 || key == 0 || !stateOk facts duties || !actOk tag x y z then
    (last, facts, duties, 0, 0, 0, 0, 0, 0, 0)
  else
    let s := unpack last facts duties
    let n := if key == k then step s tag x y z t else s
    let f := findings n
    (n.last, packFacts n, packDuties n, f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1,
      f.2.2.2.2.2.2)

/-- The join of two outcome words, such as the coverage reply `c` of `Rescue.capability` for a
proposed air carrier operation and the capability now `a`: 1 when both are met, 2 when either is
failed, 5 when neither is failed and either is inconsistent, and 4 otherwise; 0 when either word is
not a code from 1 to 5. -/
def permit (c a : UInt64) : UInt64 :=
  if c == 0 || c > 5 || a == 0 || a > 5 then 0
  else if c == 1 && a == 1 then 1
  else if c == 2 || a == 2 then 2
  else if c == 5 || a == 5 then 5 else 4

end Demos.ATC.Outage.Words
