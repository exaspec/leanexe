module

public import LeanExe.Base

@[expose] public section

/-! This module defines `step`, the word function that `Demos.ATC.ReopeningVerified` compiles and
exports.  `step` takes, in host order, the closure word, the current version, the event kind (1
closing report, 2 another nonactive configuration, 3 active direction alone, 4 reopening for active
use), the proposed version, and the findings authority, matching, selector, coordination, wind,
procedures, and factors, each 1 met, 2 failed, 3 pending, 4 unknown, or 5 inconsistent.  It returns
the code (0 malformed, 1 forward, 2 withhold), the closure word, and the version. -/

namespace Demos.ATC.Reopening

structure Reply where
  code : UInt64
  closed : UInt64
  version : UInt64
  deriving DecidableEq, Repr

def within (w lo hi : UInt64) : Bool := decide (lo ≤ w) && decide (w ≤ hi)

/-- The greater version, as a change of the Conditions monitor sets it. -/
def newer (current proposed : UInt64) : UInt64 := if current < proposed then proposed else current

/-- Every word of a call is in range. -/
def valid (closed kind authority matching selector coordination wind procedures factors : UInt64) :
    Bool :=
  decide (closed ≤ 1) && within kind 1 4 && within authority 1 5 && within matching 1 5 &&
    within selector 1 5 && within coordination 1 5 && within wind 1 5 &&
    within procedures 1 5 && within factors 1 5

/-- The runway is closed, the proposed version is greater, and every finding is met. -/
def reopens (closed current proposed authority matching selector coordination wind procedures
    factors : UInt64) : Bool :=
  closed == 1 && decide (current < proposed) && authority == 1 && matching == 1 &&
    selector == 1 && coordination == 1 && wind == 1 && procedures == 1 && factors == 1

def step (closed current kind proposed authority matching selector coordination wind procedures
    factors : UInt64) : Reply :=
  if valid closed kind authority matching selector coordination wind procedures factors then
    if kind == 1 then ⟨1, 1, newer current proposed⟩
    else if kind == 2 then ⟨1, closed, newer current proposed⟩
    else if kind == 3 then
      if closed == 0 then ⟨1, closed, newer current proposed⟩ else ⟨2, closed, current⟩
    else if reopens closed current proposed authority matching selector coordination wind
        procedures factors then
      ⟨1, 0, newer current proposed⟩
    else ⟨2, closed, current⟩
  else ⟨0, closed, current⟩

end Demos.ATC.Reopening
