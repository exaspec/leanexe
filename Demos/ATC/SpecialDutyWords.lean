module

public import Demos.ATC.SpecialDuty

@[expose] public section

/-! Words for the three checks.  Every export takes the host's identity word first and returns it
first, then a code: 0 invalid, 1 met, 2 failed, 3 pending, 4 unknown, 5 inconsistent, and 6
outside scope.  An invalid call returns code 0 and, for `follow`, the state word as received.

* A fact word is 0 unknown, 1 yes, 2 no, or 3 conflict, and a larger word is invalid.
* `duty`: the duty tag (1 ground instructions, 2 avoidance, 3 altitude limit, 4 caution, 5 land
  and contact, 6 hold for a reason) and the facts applicable, addressed, first item, second item,
  closed, and complete.  For tags 5 and 6 the first item is the land or the hold, the second the
  contact or the reason, and addressed also states that both parts belong to one directive.  The
  second item must be a fact word also for a one-part duty, which does not read it.
* `prefer`: the facts context, extended, feasible, and issued.
* `follow`: the state word (0 waiting, 1 cleared, 2 closed), the completeness flag (1 complete,
  0 incomplete), the plane, visit, lane, and instruction words of the line-up instruction, and an
  observation: its tag (1 takeoff clearance, 2 other clearance, 3 reminder, 4 other message,
  5 closure) and its plane, visit, lane, and instruction words.  It returns the finding after the
  observation and the next state word.
* `finding`: the state word and the completeness flag. -/

namespace Demos.ATC.SpecialDuty

def factOf (w : UInt64) : Fact :=
  if w == 0 then .unknown else if w == 1 then .yes else if w == 2 then .no else .conflict

def dutyOf (w : UInt64) : Duty :=
  if w == 1 then .ground else if w == 2 then .avoid else if w == 3 then .altitude
  else if w == 4 then .caution else if w == 5 then .landContact else .holdReason

def actOf (w : UInt64) : Act :=
  if w == 1 then .takeoff else if w == 2 then .clearance else if w == 3 then .reminder
  else if w == 4 then .message else .closure

def phaseOf (w : UInt64) : Phase :=
  if w == 1 then .cleared else if w == 2 then .closed else .waiting

def phaseWord : Phase → UInt64
  | .waiting => 0
  | .cleared => 1
  | .closed => 2

def codeWord : Code → UInt64
  | .invalid => 0
  | .met => 1
  | .failed => 2
  | .pending => 3
  | .unknown => 4
  | .inconsistent => 5
  | .outside => 6

def isFact (w : UInt64) : Bool := decide (w ≤ 3)

def dutyValid (f : Delivery UInt64) : Bool :=
  isFact f.applicable && isFact f.addressed && isFact f.first && isFact f.second &&
    isFact f.closed && isFact f.complete

def dutyFacts (f : Delivery UInt64) : Delivery Fact :=
  ⟨factOf f.applicable, factOf f.addressed, factOf f.first, factOf f.second, factOf f.closed,
    factOf f.complete⟩

def choiceValid (f : Choice UInt64) : Bool :=
  isFact f.context && isFact f.extended && isFact f.feasible && isFact f.issued

def choiceFacts (f : Choice UInt64) : Choice Fact :=
  ⟨factOf f.context, factOf f.extended, factOf f.feasible, factOf f.issued⟩

structure Reply where
  id : UInt64
  code : UInt64
  deriving DecidableEq, Repr

structure FollowReply where
  id : UInt64
  code : UInt64
  state : UInt64
  deriving DecidableEq, Repr

/-- The words of an observation: its tag and its plane, visit, lane, and instruction words. -/
structure NoteWords where
  act : UInt64
  about : Luaw
  deriving DecidableEq, Repr

def duty (id tag : UInt64) (f : Delivery UInt64) : Reply :=
  if decide (1 ≤ tag) && decide (tag ≤ 6) && dutyValid f then
    ⟨id, codeWord (judge (dutyOf tag) (dutyFacts f))⟩
  else ⟨id, 0⟩

def prefer (id : UInt64) (f : Choice UInt64) : Reply :=
  if choiceValid f then ⟨id, codeWord (weigh (choiceFacts f))⟩ else ⟨id, 0⟩

def follow (id state complete : UInt64) (d : Luaw) (n : NoteWords) : FollowReply :=
  if decide (state ≤ 2) && decide (complete ≤ 1) && decide (1 ≤ n.act) && decide (n.act ≤ 5) then
    let p := advance d (phaseOf state) ⟨actOf n.act, n.about⟩
    ⟨id, codeWord (verdict p (complete == 1)), phaseWord p⟩
  else ⟨id, 0, state⟩

def finding (id state complete : UInt64) : Reply :=
  if decide (state ≤ 2) && decide (complete ≤ 1) then
    ⟨id, codeWord (verdict (phaseOf state) (complete == 1))⟩
  else ⟨id, 0⟩

end Demos.ATC.SpecialDuty
