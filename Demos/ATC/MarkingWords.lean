module

public import Demos.ATC.Marking

@[expose] public section

/-! Words for the physical crossing test.  Both exports take the host's identity word for the
call first and return it first, then a code: 0 when the call applied, 1 for a report tag above 1,
and 2 for a state word or a completeness word above 1, without saying which.  Code 2 takes
precedence over code 1.  With a nonzero code `observe` returns the state as received, and
`conclude` returns status 0.  A flag word is 1 for true and 0 for false.  The exports check only
that each state word is a flag, so `conclude` reads any three flag words as their flags, also a
state that no fold from the zero state reaches under an ordered entry interval, namely `sure`
without `inverted` or `possible`.

* The state is three flag words: `inverted`, `sure`, and `possible` of `Demos.ATC.Marking.Acc`.
  The host starts from zeros.
* The query is six words: the designated operation, the airport and strip of the physical runway,
  the named point, and the entry interval's `lo` and `hi`.
* A report is seven words: the tag (0 a turn, 1 a passage), the operation, the airport, the
  strip, the point, and the interval's `lo` and `hi`.  A turn's point word is read by no test.
* The status is 1 for met, 2 for failed, 3 for unknown, and 4 for inconsistent. -/

namespace Demos.ATC.Marking

def bit (b : Bool) : UInt64 := if b then 1 else 0

def isFlag (w : UInt64) : Bool := decide (w ≤ 1)

def flag (w : UInt64) : Bool := w == 1

structure StateWords where
  inverted : UInt64
  sure : UInt64
  possible : UInt64
  deriving DecidableEq, Repr

structure QueryWords where
  operation : UInt64
  airport : UInt64
  strip : UInt64
  point : UInt64
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr

structure ReportWords where
  tag : UInt64
  operation : UInt64
  airport : UInt64
  strip : UInt64
  point : UInt64
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr

structure ObserveReply where
  id : UInt64
  code : UInt64
  state : StateWords
  deriving DecidableEq, Repr

structure ConcludeReply where
  id : UInt64
  code : UInt64
  status : UInt64
  deriving DecidableEq, Repr

def stateValid (s : StateWords) : Bool := isFlag s.inverted && isFlag s.sure && isFlag s.possible

def decodeState (s : StateWords) : Acc := ⟨flag s.inverted, flag s.sure, flag s.possible⟩

def encodeState (a : Acc) : StateWords := ⟨bit a.inverted, bit a.sure, bit a.possible⟩

def decodeQuery (q : QueryWords) : Query :=
  ⟨q.operation, q.airport, q.strip, q.point, ⟨q.lo, q.hi⟩⟩

def sightingOf (tag : UInt64) : Sighting := if tag = 0 then .turn else .passage

def decodeReport (r : ReportWords) : Report :=
  ⟨sightingOf r.tag, r.operation, r.airport, r.strip, r.point, ⟨r.lo, r.hi⟩⟩

/-- One step of the fold: the state after a report, for the query. -/
def observe (id : UInt64) (s : StateWords) (q : QueryWords) (r : ReportWords) : ObserveReply :=
  if stateValid s then
    if r.tag ≤ 1 then
      ⟨id, 0, encodeState (Acc.absorb (decodeQuery q) (decodeState s) (decodeReport r))⟩
    else ⟨id, 1, s⟩
  else ⟨id, 2, s⟩

def statusCode : Status → UInt64
  | .met => 1
  | .failed => 2
  | .unknown => 3
  | .inconsistent => 4

/-- The conclusion: the status from the state, the entry interval, and the completeness flag. -/
def conclude (id : UInt64) (s : StateWords) (lo hi complete : UInt64) : ConcludeReply :=
  if stateValid s && isFlag complete then
    ⟨id, 0, statusCode (Acc.finish ⟨lo, hi⟩ (decodeState s) (flag complete))⟩
  else ⟨id, 2, 0⟩

end Demos.ATC.Marking
