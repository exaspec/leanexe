module

@[expose] public section

/-! The word interface of the shared ledger.  Every export takes and returns only 64-bit words.

* A visit's flags are one word: 0 fresh, 2 used, 3 used with an open duty.  The word 1, an open
  duty of an unused visit, is reached by no history and is malformed.
* A runway's owner is two words: (0, 0) free, or (1, key) held by the visit `key`.
* A monitor result is a code: 1 met, 2 failed, 3 pending, 4 unknown, 5 inconsistent.  The check
  fold keeps 0 before any check, the worst code so far, or 6 after a code outside 1 to 5, which
  then stays 6.  The worst result of no check is unknown.
* A roster's tally is two words, the completeness word and the duty word, 1 when a listed visit of
  the runway has an open duty.  A completeness or duty word above 1 or a malformed listed flag
  word sets the duty word to 2, which every later tally call keeps.
* An observation is a tag: 1 issued, 2 entered, 3 occupied, 4 clear, 5 stop short, 6 cancel,
  7 report, 8 transmission, 9 emergency, 10 handoff.
* A reply is a code: 0 malformed, 1 recorded, 2 granted, 3 reconciled, 4 reused, 5 incomplete,
  6 held, 7 outstanding, 8 unmatched, and 10 plus the worst code, 12 to 15, for unendorsed checks.

A malformed call returns its state words unchanged with reply 0, distinct from every reply to a
well-formed call that the ledger refuses. -/

namespace Demos.ATC.Ledger.Words

def slotOk (s : UInt64) : Bool := s == 0 || s == 2 || s == 3

def ownerOk (held key : UInt64) : Bool := held == 1 || (held == 0 && key == 0)

def codeOk (c : UInt64) : Bool := 1 ≤ c && c ≤ 5

/-- The order of results: met, pending, unknown, failed, inconsistent. -/
def rank (c : UInt64) : UInt64 :=
  if c == 1 then 0 else if c == 3 then 1 else if c == 4 then 2 else if c == 2 then 3 else 4

def worseCode (a b : UInt64) : UInt64 := if rank a < rank b then b else a

/-- One check of the requirement fold. -/
def gather (acc code : UInt64) : UInt64 :=
  if acc > 5 || !codeOk code then 6
  else if acc == 0 then code
  else worseCode acc code

/-- The worst result of the fold: unknown when it saw no check. -/
def worstOf (acc : UInt64) : UInt64 := if acc == 0 then 4 else acc

/-- The tally before the first listed visit. -/
def start (complete : UInt64) : UInt64 × UInt64 := (complete, 0)

/-- One listed visit, with its runway words and its flag word, for the tally of runway
`(ra, rs)`. -/
def tally (ra rs complete duty va vs slot : UInt64) : UInt64 × UInt64 :=
  if complete > 1 || duty > 1 || !slotOk slot then (complete, 2)
  else if va == ra && vs == rs then (complete, if duty == 1 || slot == 3 then 1 else 0)
  else (complete, duty)

/-- One observation of a visit: an issued instruction, an entry, or an occupancy opens its duty and
uses it. -/
def observe (slot tag : UInt64) : UInt64 × UInt64 :=
  if !slotOk slot || tag == 0 || tag > 10 then (slot, 0)
  else if tag ≤ 3 then (3, 1)
  else (slot, 1)

/-- A proposal for the visit `key`, with the stored owner of its runway, its flag word, the tally
of its runway's roster, and the requirement fold. -/
def propose (key held owner slot complete duty acc : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  if !ownerOk held owner || !slotOk slot || complete > 1 || duty > 1 || acc > 5 then
    (held, owner, slot, 0)
  else if slot != 0 then (held, owner, slot, 4)
  else if complete == 0 then (held, owner, slot, 5)
  else if worstOf acc != 1 then (held, owner, slot, 10 + worstOf acc)
  else if held == 1 then (held, owner, slot, 6)
  else if duty == 1 then (held, owner, slot, 7)
  else (1, key, 2, 2)

/-- A reconciliation of the visit `key`, with the stored owner of its runway, its flag word, and
the requirement fold.  The runway is freed only when its stored owner is `key`. -/
def reconcile (key held owner slot acc : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  if !ownerOk held owner || !slotOk slot || acc > 5 then (held, owner, slot, 0)
  else if !((held == 1 && owner == key) || slot == 3) then (held, owner, slot, 8)
  else if worstOf acc != 1 then (held, owner, slot, 10 + worstOf acc)
  else if held == 1 && owner == key then (0, 0, if slot == 3 then 2 else slot, 3)
  else (held, owner, if slot == 3 then 2 else slot, 3)

end Demos.ATC.Ledger.Words
