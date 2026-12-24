module

public import Demos.ATC.JournalSpec

@[expose] public section

/-! The compared streams on words.  `feed` takes the state word and one token of each stream and
returns the next state word and a code, and `verdict` reads a state word.  The state word holds
the position of each stream in its framing and whether the streams differed:

* bits 0 and 1, the reference stream's phase: 0 before any token, 1 after the end of a frame, 2
  inside a frame, 3 after the end of the record;
* bits 2 and 3, the candidate stream's phase, with the same values;
* bit 4, a mismatch: some pair of tokens differed.

The initial state word is 0, and every later state word that valid pairs reach has both phases
from 1 to 3, equal unless the mismatch bit is set.  `reachable` accepts exactly these words.  The
state word 32 is the invalid state, which every later call keeps.  A token below 256 is a byte,
and 256, 257, and 258 end a frame, end the record, and pad.  A token above 258, a token that the
framing does not allow at the stream's phase, or a state word that `reachable` rejects gives the
invalid state.  The framing allows a byte or the end of a frame before the end of the record,
the end of the record after the end of a frame, and padding after the end of the record.  It
allows padding in both streams after both ends, which the pairs of two records never hold, and
the code then stays as it was.

| Code | Meaning |
|---:|---|
| 0 | Invalid: a malformed token, framing, or state word. |
| 1 | Incomplete: the tokens so far are equal and some record has not ended. |
| 2 | Differ: some pair of tokens differed. |
| 3 | Agree: both records ended and every pair of tokens was equal. |

A mismatch persists: after code 2, every later code is 2, or 0 once a token or the state word
is malformed.  The code of `feed` is the verdict of its next state.  The program keeps no counter
or length, so no word can wrap, and it takes one call for each pair of tokens. -/

namespace Demos.ATC.Journal

/-- The phase of a stream after one more token, or 4 when the framing does not allow it. -/
def advance (p t : UInt64) : UInt64 :=
  if t < 256 then (if p ≤ 2 then 2 else 4)
  else if t = 256 then (if p ≤ 2 then 1 else 4)
  else if t = 257 then (if p = 1 then 3 else 4)
  else if t = 258 then (if p = 3 then 3 else 4)
  else 4

/-- The state words that the calls reach from the initial state word 0 without an invalid
pair: 0, and both phases from 1 to 3, equal unless the mismatch bit is set. -/
def reachable (s : UInt64) : Bool :=
  s == 0 || (s < 32 && s % 4 != 0 && s / 4 % 4 != 0 && (s / 16 == 1 || s % 4 == s / 4 % 4))

/-- The code of a state word. -/
def verdict (s : UInt64) : UInt64 :=
  if reachable s then (if s / 16 = 1 then 2 else if s % 16 = 15 then 3 else 1) else 0

/-- One pair of tokens: the next state word and its code. -/
def feed (s ref cand : UInt64) : UInt64 × UInt64 :=
  if reachable s then
    let a := advance (s % 4) ref
    let b := advance (s / 4 % 4) cand
    if a == 4 || b == 4 then (32, 0)
    else
      let s' := a + 4 * b + (if s / 16 == 1 || ref != cand then 16 else 0)
      (s', verdict s')
  else (32, 0)

/-- The state word after a list of pairs of tokens, from the initial state word 0. -/
def run (ps : List (UInt64 × UInt64)) : UInt64 := ps.foldl (fun s p => (feed s p.1 p.2).1) 0

/-- The results of each call of a list of pairs, from the state word `s`. -/
def outputsFrom : UInt64 → List (UInt64 × UInt64) → List (UInt64 × UInt64)
  | _, [] => []
  | s, p :: ps => feed s p.1 p.2 :: outputsFrom (feed s p.1 p.2).1 ps

/-- The results of each call of a list of pairs, from the initial state word 0. -/
def outputs (ps : List (UInt64 × UInt64)) : List (UInt64 × UInt64) := outputsFrom 0 ps

/-- The verdict of a comparison of two records. -/
def compareRecords (reference candidate : Record) : UInt64 :=
  verdict (run (streams reference candidate))

end Demos.ATC.Journal
