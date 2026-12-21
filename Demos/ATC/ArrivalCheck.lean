module

@[expose] public section

/-! The incremental checker for one interaction key of the arrival crossing criteria.  The state
is one word, initially 0, that holds eleven flags: whether the marking crossing, the completion,
and the threshold crossing occurred, whether the completion preceded the threshold, six flags
for the antecedents of (b), (c), and (g)(3) observed before any marking crossing, and whether
the record is malformed.  `observe` takes the interaction key, the state, and an observation's
key and fact tag, and returns the next state and a reply.  `assess` returns the stage and the
five outcomes of a state.  Both take and return only words.

The host keeps one state per interaction key, starts it at 0, and passes that key with it.  The
valid state words do not depend on the key, so the checker cannot detect a state passed with
another key.  Reply 0 refuses a call and leaves the state unchanged.  The theorems cover
sequences of calls with tags from 1 to 17, so after reply 0 the host corrects the observation
or abandons the record. -/

namespace Demos.ATC.Arrival

structure Flags where
  marked : Bool
  completed : Bool
  threshold : Bool
  ahead : Bool
  passed : Bool
  rolled : Bool
  assured : Bool
  lahso : Bool
  beyond : Bool
  informed : Bool
  rejected : Bool
  deriving DecidableEq, Repr

def Flags.initial : Flags :=
  ⟨false, false, false, false, false, false, false, false, false, false, false⟩

def Flags.reject : Flags :=
  ⟨false, false, false, false, false, false, false, false, false, false, true⟩

def pack (s : Flags) : UInt64 :=
  (if s.marked then 1 else 0) + (if s.completed then 2 else 0) +
  (if s.threshold then 4 else 0) + (if s.ahead then 8 else 0) +
  (if s.passed then 16 else 0) + (if s.rolled then 32 else 0) +
  (if s.assured then 64 else 0) + (if s.lahso then 128 else 0) +
  (if s.beyond then 256 else 0) + (if s.informed then 512 else 0) +
  (if s.rejected then 1024 else 0)

def unpack (x : UInt64) : Flags :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0,
   x &&& 64 != 0, x &&& 128 != 0, x &&& 256 != 0, x &&& 512 != 0, x &&& 1024 != 0⟩

/-- The flag vectors that some record reaches: the rejected vector alone, or a completion only
after a marking crossing, with the completion before the threshold exactly when `ahead`. -/
def Flags.consistent (s : Flags) : Bool :=
  if s.rejected then
    !(s.marked || s.completed || s.threshold || s.ahead || s.passed || s.rolled ||
      s.assured || s.lahso || s.beyond || s.informed)
  else (!s.ahead || s.completed) && (!s.completed || s.marked) &&
    (!s.completed || s.ahead || s.threshold)

def valid (state : UInt64) : Bool := state < 2048 && (unpack state).consistent

/-- One fact of the key, by its tag.  A second marking crossing, threshold crossing, or
completion, or a completion before any marking crossing, rejects the record.  After the marking
crossing, the antecedents of (b), (c), and (g)(3) change nothing. -/
def advance (s : Flags) (fact : UInt64) : Flags :=
  if s.rejected then s
  else if fact = 1 then (if s.marked then .reject else { s with marked := true })
  else if fact = 2 then
    (if !s.marked || s.completed then .reject
     else { s with completed := true, ahead := !s.threshold })
  else if fact = 3 then (if s.threshold then .reject else { s with threshold := true })
  else if s.marked then s
  else if fact = 4 then { s with passed := true }
  else if fact = 5 then { s with rolled := true }
  else if fact = 6 || fact = 7 || fact = 8 then { s with assured := true }
  else if fact = 9 then { s with lahso := true }
  else if fact = 10 then { s with beyond := true }
  else if fact = 11 then { s with informed := true }
  else s

/-- The next state and a reply: 0 for a state word that no record reaches or a fact tag outside
1 to 17, with the state unchanged; 2 for an observation of another key, with the state
unchanged; 3 when the record of `key` is malformed; 4 for an antecedent of (b), (c), or (g)(3)
after the marking crossing; and 1 otherwise. -/
def observe (key state subject fact : UInt64) : UInt64 × UInt64 :=
  if !valid state || fact = 0 || fact > 17 then (state, 0)
  else if subject != key then (state, 2)
  else
    let s := unpack state
    let t := advance s fact
    (pack t, if t.rejected then 3 else if s.marked && 4 ≤ fact && fact ≤ 11 then 4 else 1)

/-- 3 before the marking crossing, then 1 or 2. -/
def grade (entered ok : Bool) : UInt64 := if !entered then 3 else if ok then 1 else 2

/-- The stage, the outcomes of (a), (b), (c), and (g)(3), and their disjunction.  The stage is 1
before the marking crossing, 2 after it, 3 after the completion, and 4 for a malformed record,
whose outcomes are 0.  An invalid state word gives six zeros. -/
def assess (state : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let s := unpack state
  if !valid state then (0, 0, 0, 0, 0, 0)
  else if s.rejected then (4, 0, 0, 0, 0, 0)
  else
    let a := if s.ahead then 1 else if s.threshold then 2 else 3
    let b := grade s.marked s.passed
    let c := grade s.marked (s.rolled && s.assured)
    let g := grade s.marked (s.lahso && s.beyond && s.informed)
    let e := if a == 1 || b == 1 || c == 1 || g == 1 then 1
      else if a == 2 && b == 2 && c == 2 && g == 2 then 2 else 3
    (if s.completed then 3 else if s.marked then 2 else 1, a, b, c, g, e)

/-- The state after a sequence of calls from the initial state, each with a key and a tag. -/
def trace (key : UInt64) (ws : List (UInt64 × UInt64)) : UInt64 :=
  ws.foldl (fun state w => (observe key state w.1 w.2).1) 0

end Demos.ATC.Arrival
