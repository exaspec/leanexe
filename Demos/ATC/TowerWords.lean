module

public import Demos.ATC.TowerProof
public import Demos.ATC.IssuedWords

@[expose] public section

/-! Words for the tower model.  Every export takes the host's identity word for the call first
and returns it first, then a code: 0 when it applied an event or answered a query, 1 for a tag
outside its range, and 2 for an invalid word.  A nonzero code returns the stored words as
received.  A flag word is 1 for true and 0 for false, and any other flag word is invalid; the
validity check reads ranges only, so flag combinations that no history reaches pass.

* A slot is 21 words: the eight issued-movement flags `opened`, `entered`, `clear`, `completed`,
  `cancelled`, `acknowledged`, `stopped`, and `reported`, then the flags `occupying`, `seen`,
  `located`, `responsible`, and `transferred`, the word `controller` of the latest effective
  transfer, and the flags `uncertain`, `contested`, `judged`, `freshLocated`,
  `freshResponsible`, `known`, and `granted`.  A slot that the host has not stored is all zero.
* The service mode is 0 for closed, 1 for lost, and 2 for operating, and the recovered flag
  belongs to the latest reconciliation.
* An event tag is 0 to 10 for an issued-movement fact in the order of `Demos.ATC.Issued.Fact`,
  11 closed, 12 lost, 13 restored, 14 a condition change, 15 a report, 16 a scan, 17 a position
  determination, 18 a responsibility, 19 a contradiction, 20 a control-transfer decision, 21 a
  resolution, 22 a reconciliation, 23 a proposed grant, 24 a recorded grant, and 25 a release.
  The word `p` is the position of a responsibility or a transfer.  The word `x` is the outcome
  of a transfer (0 effective, 1 uncertain, 2 declined) or, for a reconciliation, 1 when its list
  names the slot's movement. -/

namespace Demos.ATC.Tower

open Issued (Fact factOf)

def bit (b : Bool) : UInt64 := if b then 1 else 0

def isFlag (w : UInt64) : Bool := decide (w ≤ 1)

def flag (w : UInt64) : Bool := w == 1

structure SlotWords where
  opened : UInt64
  entered : UInt64
  clear : UInt64
  completed : UInt64
  cancelled : UInt64
  acknowledged : UInt64
  stopped : UInt64
  reported : UInt64
  occupying : UInt64
  seen : UInt64
  located : UInt64
  responsible : UInt64
  transferred : UInt64
  controller : UInt64
  uncertain : UInt64
  contested : UInt64
  judged : UInt64
  freshLocated : UInt64
  freshResponsible : UInt64
  known : UInt64
  granted : UInt64
  deriving DecidableEq, Repr

/-- A slot of the checker with the controlling position as a word. -/
structure SlotB where
  duty : Issued.Flags
  occupying : Bool
  seen : Bool
  located : Bool
  responsible : Bool
  transferred : Bool
  controller : UInt64
  uncertain : Bool
  contested : Bool
  judged : Bool
  freshLocated : Bool
  freshResponsible : Bool
  known : Bool
  granted : Bool
  deriving DecidableEq, Repr

def slotValid (w : SlotWords) : Bool :=
  isFlag w.opened && isFlag w.entered && isFlag w.clear && isFlag w.completed &&
    isFlag w.cancelled && isFlag w.acknowledged && isFlag w.stopped && isFlag w.reported &&
    isFlag w.occupying && isFlag w.seen && isFlag w.located && isFlag w.responsible &&
    isFlag w.transferred && isFlag w.uncertain && isFlag w.contested && isFlag w.judged &&
    isFlag w.freshLocated && isFlag w.freshResponsible && isFlag w.known && isFlag w.granted

def decode (w : SlotWords) : SlotB :=
  ⟨⟨flag w.opened, flag w.entered, flag w.clear, flag w.completed, flag w.cancelled,
    flag w.acknowledged, flag w.stopped, flag w.reported⟩, flag w.occupying, flag w.seen,
    flag w.located, flag w.responsible, flag w.transferred, w.controller, flag w.uncertain,
    flag w.contested, flag w.judged, flag w.freshLocated, flag w.freshResponsible, flag w.known,
    flag w.granted⟩

def encode (s : SlotB) : SlotWords :=
  ⟨bit s.duty.opened, bit s.duty.entered, bit s.duty.clear, bit s.duty.completed,
    bit s.duty.cancelled, bit s.duty.acknowledged, bit s.duty.stopped, bit s.duty.reported,
    bit s.occupying, bit s.seen, bit s.located, bit s.responsible, bit s.transferred,
    s.controller, bit s.uncertain, bit s.contested, bit s.judged, bit s.freshLocated,
    bit s.freshResponsible, bit s.known, bit s.granted⟩

/-- The position that controls the movement, as a word, unless its control is uncertain. -/
def holderB (s : SlotB) (issuer : UInt64) : UInt64 :=
  if s.transferred then s.controller else issuer

def controlsB (s : SlotB) (issuer p : UInt64) : Bool :=
  !s.uncertain && p == holderB s issuer

def conflictedB (s : SlotB) : Bool := s.contested && !(s.freshLocated && s.freshResponsible)

def relevantB (s : SlotB) : Bool := s.duty.unresolved || s.seen || s.granted

def readyB (s : SlotB) : Bool := s.located && s.responsible && !conflictedB s

/-- A fact of the tower's own transmissions. -/
def towerFactB (f : Fact) : Bool :=
  f == .proposed || f == .withheld || f == .withdrawn || f == .issued || f == .cancel

/-- `Demos.ATC.Tower.Slot.step` for an event that names the slot's movement, or for a transition,
a condition change, a scan, a reconciliation, or a proposed grant. -/
def stepB (on : Bool) (issuer : UInt64) (s : SlotB) (tag p x : UInt64) : SlotB :=
  if tag ≤ 10 then
    { s with
      duty := if on || factOf tag == .issued || factOf tag == .entered then
        Issued.next s.duty (factOf tag) else s.duty,
      occupying := if factOf tag == .entered then true else if factOf tag == .clear then false
        else s.occupying,
      seen := true, located := false, known := s.known || factOf tag == .issued }
  else if tag ≤ 13 then
    { s with duty := dropProgress s.duty, located := false, responsible := false }
  else if tag = 14 then { s with located := false, responsible := false }
  else if tag = 15 then { s with seen := true, located := false }
  else if tag = 17 then
    { s with seen := true, located := on, freshLocated := s.freshLocated || s.judged }
  else if tag = 18 then
    if controlsB s issuer p then
      { s with seen := true, responsible := s.responsible || on,
               freshResponsible := s.freshResponsible || s.judged }
    else
      { s with seen := true, contested := true, judged := false, freshLocated := false,
               freshResponsible := false }
  else if tag = 19 then
    { s with seen := true, contested := true, judged := false, freshLocated := false,
             freshResponsible := false }
  else if tag = 20 then
    { s with seen := true, responsible := false, uncertain := x == 1,
             transferred := s.transferred || x == 0,
             controller := if x == 0 then p else s.controller }
  else if tag = 21 then { s with seen := true, judged := s.judged || s.contested }
  else if tag = 22 then { s with known := x == 1 }
  else if tag = 24 then { s with granted := true }
  else if tag = 25 then { s with granted := false }
  else s

/-- Tags 0 to 25; `x` at most 2 for a transfer and a flag for a reconciliation. -/
def paramsValid (tag x : UInt64) : Bool :=
  !(tag == 20) || decide (x ≤ 2)

def flagParamValid (tag x : UInt64) : Bool :=
  !(tag == 22) || isFlag x

structure SlotReply where
  id : UInt64
  code : UInt64
  words : SlotWords
  deriving DecidableEq, Repr

/-- The slot's words after an event: `on` is the flag of operating service before the event,
`issuer` the movement's issuing position, and `tag`, `p`, and `x` the event. -/
def slot (id on issuer : UInt64) (w : SlotWords) (tag p x : UInt64) : SlotReply :=
  if slotValid w && isFlag on && paramsValid tag x && flagParamValid tag x then
    if tag ≤ 25 then ⟨id, 0, encode (stepB (flag on) issuer (decode w) tag p x)⟩
    else ⟨id, 1, w⟩
  else ⟨id, 2, w⟩

structure PeriodReply where
  id : UInt64
  code : UInt64
  mode : UInt64
  recovered : UInt64
  deriving DecidableEq, Repr

/-- `Demos.ATC.Tower.Book.invalidates` read on the named slot's words. -/
def invalidatesB (s : SlotB) (issuer : UInt64) (tag p : UInt64) : Bool :=
  if tag ≤ 10 then !towerFactB (factOf tag) && !s.known
  else if tag = 17 ∨ tag = 21 then !s.known
  else if tag = 18 then !(controlsB s issuer p && s.known)
  else if tag = 16 ∨ tag ≥ 23 then false
  else true

/-- The service mode and the recovered flag after an event.  `w` holds the words of the slot of
the movement that the event names, `ok` the result of `account` over the slots for a
reconciliation. -/
def period (id mode recovered tag : UInt64) (w : SlotWords) (issuer p x ok : UInt64) :
    PeriodReply :=
  if decide (mode ≤ 2) && isFlag recovered && slotValid w && paramsValid tag x && isFlag ok then
    if tag ≤ 25 then
      if tag = 11 then ⟨id, 0, 0, 0⟩
      else if tag = 12 then ⟨id, 0, 1, 0⟩
      else if tag = 13 then ⟨id, 0, 2, 0⟩
      else if tag = 22 then ⟨id, 0, mode, bit (mode == 2 && flag ok)⟩
      else ⟨id, 0, mode, bit (flag recovered && !invalidatesB (decode w) issuer tag p)⟩
    else ⟨id, 1, mode, recovered⟩
  else ⟨id, 2, mode, recovered⟩

/-- One step of the reconciliation's test over the slots: the accumulator 1 while every listed
slot is ready and every other slot irrelevant, and `listed` 1 for a slot that the list names.
The host folds it from 1; 2 marks an invalid word. -/
def account (id acc : UInt64) (w : SlotWords) (listed : UInt64) : UInt64 × UInt64 :=
  if decide (acc ≤ 1) && slotValid w && isFlag listed then
    (id, bit (flag acc && (if flag listed then readyB (decode w) else !relevantB (decode w))))
  else (id, 2)

structure SurveyReply where
  id : UInt64
  code : UInt64
  disputed : UInt64
  occupied : UInt64
  held : UInt64
  deriving DecidableEq, Repr

/-- One step of the request's test over the slots: whether some slot is conflicted or
uncertain, and whether some slot on the requested runway has an open duty or a grant.  The
host folds it from zeros; the runway words are the slot's and the request's airport and strip
words. -/
def survey (id disputed occupied held : UInt64) (w : SlotWords)
    (airport strip airport' strip' : UInt64) : SurveyReply :=
  if isFlag disputed && isFlag occupied && isFlag held && slotValid w then
    let s := decode w
    let here := airport == airport' && strip == strip'
    ⟨id, 0, bit (flag disputed || conflictedB s || s.uncertain),
      bit (flag occupied || (here && s.duty.unresolved)),
      bit (flag held || (here && s.granted))⟩
  else ⟨id, 2, disputed, occupied, held⟩

structure ReplyWords where
  id : UInt64
  code : UInt64
  status : UInt64
  free : UInt64
  unheld : UInt64
  granted : UInt64
  deriving DecidableEq, Repr

/-- The reply to a proposed grant: the authority status (1 recovered, 2 pending, 3 unknown,
4 closed, 5 lost), the exclusion test, the ledger's test, and the grant, from the mode, the
recovered flag, and the folded survey. -/
def reply (id mode recovered disputed occupied held : UInt64) : ReplyWords :=
  if decide (mode ≤ 2) && isFlag recovered && isFlag disputed && isFlag occupied &&
      isFlag held then
    let status : UInt64 :=
      if mode = 0 then 4 else if mode = 1 then 5
      else if recovered = 1 then 1 else if disputed = 1 then 3 else 2
    ⟨id, 0, status, bit (occupied == 0), bit (held == 0),
      bit (status == 1 && occupied == 0 && held == 0)⟩
  else ⟨id, 2, 0, 0, 0, 0⟩

end Demos.ATC.Tower
