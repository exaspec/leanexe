module

public import Demos.ATC.RunwayUseSpec

@[expose] public section

/-! The tests of the runway use provisions on machine words.  Every input is one unsigned 64-bit
word, and every reply is one word: 1 when the provision is met, 2 when it fails, and 0 when an
input word is malformed.  A Boolean word must be 0 (false) or 1 (true), and a code word must be
the word of a constructor, in every position, also where the provision does not read it.  Number
words (a count, a ceiling, a visibility, a day) are any word.

The code words are these.

* combination: 0 alone, 1 another local position, 2 local assist, 3 local monitor, 4 Class B or
  helicopter, 5 watch supervision, 6 other non-local position.
* item: 0 geometry, 1 weather and time, 2 fleet mix, 3 traffic volume and complexity, 4 visibility
  restrictions.
* change: 0 effect, 1 suspension.
* entry: 0 effect, 1 suspension, 2 none.
* frequency: 0 the appropriate local control frequency, 1 ground control, 2 any other frequency.
* aid: 0 runway closed or inactive, 1 crossing, 2 vehicle, personnel, or equipment on an active
  runway, 3 land and hold short, 4 line up and wait, 5 landing clearance. -/

namespace Demos.ATC.RunwayUse

/-! ## Words -/

def flag (w : UInt64) : Bool := w == 0 || w == 1

def yes (w : UInt64) : Bool := w == 1

def grade (b : Bool) : UInt64 := if b then 1 else 2

def combinationOf (w : UInt64) : Combination :=
  if w = 0 then .alone else if w = 1 then .otherLocal else if w = 2 then .assist
  else if w = 3 then .monitor else if w = 4 then .classB else if w = 5 then .watch
  else .nonLocal

def itemOf (w : UInt64) : Item :=
  if w = 0 then .geometry else if w = 1 then .weatherTime else if w = 2 then .fleetMix
  else if w = 3 then .volume else .visibility

def changeOf (w : UInt64) : Change := if w = 0 then .effect else .suspension

def entryOf (w : UInt64) : Entry :=
  if w = 0 then .effect else if w = 1 then .suspension else .absent

def frequencyOf (w : UInt64) : Frequency :=
  if w = 0 then .localControl else if w = 1 then .groundControl else .other

def aidOf (w : UInt64) : Aid :=
  if w = 0 then .closed else if w = 1 then .crossing else if w = 2 then .vehicle
  else if w = 3 then .holdShort else if w = 4 then .lineUp else .landing

def combinationOk (w : UInt64) : Bool := combinationWord (combinationOf w) == w
def itemOk (w : UInt64) : Bool := itemWord (itemOf w) == w
def changeOk (w : UInt64) : Bool := changeWord (changeOf w) == w
def entryOk (w : UInt64) : Bool := entryWord (entryOf w) == w
def frequencyOk (w : UInt64) : Bool := frequencyWord (frequencyOf w) == w
def aidOk (w : UInt64) : Bool := aidWord (aidOf w) == w

/-! ## The decisions on decoded values -/

def permitted (c : Combination) (established defined : Bool) : Bool :=
  match c with
  | .alone => true | .otherLocal => true | .assist => true | .monitor => true
  | .classB => established && defined | .watch => false | .nonLocal => false

def entered (c : Change) (e : Entry) : Bool :=
  match c with
  | .effect => e == .effect
  | .suspension => e == .suspension

def onFrequency (f : Frequency) (coordinated described : Bool) : Bool :=
  match f with
  | .localControl => true | .groundControl => coordinated && described | .other => false

/-! ## The exports -/

/-- 10-3-8(a)(4).  Inputs: the combination word of local control, and the flags that a Class B or
helicopter position is established and that it has defined control tower airspace. -/
def combination (k e d : UInt64) : UInt64 :=
  if combinationOk k && flag e && flag d then grade (permitted (combinationOf k) (yes e) (yes d))
  else 0

/-- 10-3-8(a)(6).  Inputs: the flags that the watch supervision position is staffed and that it
is combined with another position. -/
def supervision (s c : UInt64) : UInt64 :=
  if flag s && flag c then grade (yes s && !yes c) else 0

/-- 10-3-8(a)(5).  Inputs: the number of aircraft lining up and waiting on the same runway at
once, and the flags that it is between sunrise and sunset, that local assist is staffed, and that
local monitor is staffed. -/
def simultaneous (n t a m : UInt64) : UInt64 :=
  if flag t && flag a && flag m then grade (!(2 ≤ n && yes t) || yes a || yes m) else 0

/-- 10-3-8(a)(1) to (3).  Inputs: the flags of operational need, prior review of configuration
and local conditions, and the directive's local procedures, position awareness methods, and
consolidation and staffing. -/
def basis (n v p a s : UInt64) : UInt64 :=
  if flag n && flag v && flag p && flag a && flag s then
    grade (yes n && yes v && yes p && yes a && yes s)
  else 0

/-- 10-3-8(a)(3), landing clearance with an aircraft holding in position.  Inputs: the flags that
the directive permits such landing clearance and that it requires a full core alert runway
configuration, and the ceiling in feet and the visibility in hundredths of a statute mile that it
requires, 0 when it states none. -/
def landing (p a c v : UInt64) : UInt64 :=
  if flag p && flag a then grade (!yes p || (yes a && 800 ≤ c && 200 ≤ v)) else 0

/-- 10-3-8(a)(3)(e) to (i).  Inputs: the item word, and the flags that the item applies and that
the directive includes it. -/
def directiveItem (x a i : UInt64) : UInt64 :=
  if itemOk x && flag a && flag i then grade (!yes a || yes i) else 0

/-- 10-3-8(a)(7).  Inputs: the flags of the review of 2-6-1(a), of its emphasis on situational
awareness, and of its emphasis on managing distractions. -/
def osReview (v a d : UInt64) : UInt64 :=
  if flag v && flag a && flag d then grade (yes v && yes a && yes d) else 0

/-- 10-3-8(a)(8).  Inputs: the flags that the operation is at an intersection, that it is
between sunset and sunrise, that the runway is used for departures only, and that another
aircraft lines up and waits on the runway at once. -/
def nightIntersection (i n o a : UInt64) : UInt64 :=
  if flag i && flag n && flag o && flag a then grade (!(yes i && yes n) || (yes o && !yes a))
  else 0

/-- 10-3-8(a)(8).  Inputs: the change word and the entry word of the daily record. -/
def dailyEntry (c e : UInt64) : UInt64 :=
  if changeOk c && entryOk e then grade (entered (changeOf c) (entryOf e)) else 0

/-- 10-3-8(a)(8).  Inputs: the flags that the directive was submitted for approval and that it
went to the proper director, and the day of submission and the planned day of implementation. -/
def submission (s p d i : UInt64) : UInt64 :=
  if flag s && flag p then grade (yes s && yes p && d ≤ i && 90 ≤ i - d) else 0

/-- 10-3-8(a)(8).  Inputs: the flags that an operational change is proposed and that it is
notified separately. -/
def changeNotice (p n : UInt64) : UInt64 :=
  if flag p && flag n then grade (!yes p || yes n) else 0

/-- 10-3-8(b).  Inputs: the flags that the operational need and the directive were submitted to
the director for approval, that the director is the proper one, that the approval is in evidence,
and that the correspondence is retained. -/
def approval (n d p a t : UInt64) : UInt64 :=
  if flag n && flag d && flag p && flag a && flag t then
    grade (yes n && yes d && yes p && yes a && yes t)
  else 0

/-- 10-3-8(c).  Inputs: the flags that the annual review is due, that it was done, that its
results were forwarded to the director, and that the director archived them. -/
def annualReview (d v f a : UInt64) : UInt64 :=
  if flag d && flag v && flag f && flag a then grade (!yes d || (yes v && yes f && yes a)) else 0

/-- 10-1-7(a) and (d).  Inputs: the flags that the directive provides for efficient use, for
positive control and coordination, and for position awareness at local and at ground. -/
def runwayDirective (e c l g : UInt64) : UInt64 :=
  if flag e && flag c && flag l && flag g then grade (yes e && yes c && yes l && yes g) else 0

/-- 10-1-7(a) and (d).  Inputs: the flag that the purpose is crossing, the flag of direct
communication, the frequency word, and the flags of completed coordination with local and of an
operation that the directive specifically describes. -/
def authorization (x d f c s : UInt64) : UInt64 :=
  if flag x && flag d && frequencyOk f && flag c && flag s then
    grade (yes x || (yes d && onFrequency (frequencyOf f) (yes c) (yes s)))
  else 0

/-- 10-1-7(b) and (c).  Inputs: the aid word, and the flags that its use is prescribed at the
appropriate positions, that it is from the toolbox, and, for an aid outside the toolbox, that
the Director of Strategic Operations approved it, through the Service Area Director, in
coordination with Runway Safety. -/
def memoryAid (k p t d s w : UInt64) : UInt64 :=
  if aidOk k && flag p && flag t && flag d && flag s && flag w then
    grade (yes p && (yes t || (yes d && yes s && yes w)))
  else 0

/-- 10-1-7(e).  Inputs: the flags of director approval, equivalent safeguards, a complex
location, a demonstrated extraordinary need that standard procedures do not meet, a directive of
responsibilities and safeguards, and safeguards that rely solely on sight. -/
def exception (a q c n d v : UInt64) : UInt64 :=
  if flag a && flag q && flag c && flag n && flag d && flag v then
    grade (yes a && yes q && yes c && yes n && yes d && !yes v)
  else 0

/-- 10-1-7(e)(2) and (3).  Inputs: the flags of restraints against unanticipated action by
local, a crossing in front of an aircraft on the runway awaiting takeoff, prior coordination
with local, direct knowledge of current local traffic, a separate directive of function,
authority, and accountability, prior director approval, and a coordinator who only relays
information. -/
def coordinator (t f c k d a o : UInt64) : UInt64 :=
  if flag t && flag f && flag c && flag k && flag d && flag a && flag o then
    grade (yes t && (!yes f || yes c) && yes k && yes d && yes a && !yes o)
  else 0

/-- 10-1-7(e), at performance.  Inputs: the flags of a timely operation, of a necessary
prevention, and of the prevention done. -/
def performance (t n p : UInt64) : UInt64 :=
  if flag t && flag n && flag p then grade (yes t && (!yes n || yes p)) else 0

/-- 10-1-7(f).  Inputs: the flags of an instrumented towered airport, of a due annual review, of
the diagrams reviewed for current centerline headings, and of departure compatibility
reviewed. -/
def diagrams (i d g c : UInt64) : UInt64 :=
  if flag i && flag d && flag g && flag c then grade (!(yes i && yes d) || (yes g && yes c))
  else 0

/-- 10-1-7(g).  Inputs: the flags that an exiting aircraft needs another taxiway, runway, or ramp
beyond the exit to clear, and of the local and ground coordination directive. -/
def exitDirective (b d : UInt64) : UInt64 :=
  if flag b && flag d then grade (!yes b || yes d) else 0

end Demos.ATC.RunwayUse
