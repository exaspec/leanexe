module

@[expose] public section

/-! Pilot tests for encounters under 14 CFR §§91.113 and 91.115, for aircraft lights under
§91.209, and for the ground critical phases of flight under §135.100(c) and (d), each for one
operation at one event.  The host selects the test of each applicable provision and supplies
every fact: the craft's classification, the observed actions, the conditions, and assessments
such as whether a craft passed well clear or forced another off the runway.  The model issues no
clearance, decides no priority between provisions that interact, infers no geometry, and assesses
no medical or operational safety.  The caller identifies the provisions that apply at once,
including competing priority rules, and checks each.

A test's word is 1 when its provision is met, 2 when it is failed, and 0 when an input word is
malformed (`Decides`).  A test is met when its facts lie outside the provision's reach, such as
weather that does not permit vigilance, so 1 means that the provision imposes no unmet duty on
those facts.  A priority table's word is 1 when the own aircraft has the right-of-way under the
table's rule, 2 when the other craft has it, 3 when neither has it under that rule, and 0 for a
malformed word (`Ranks`).  These codes coincide with the outcomes met, failed, and pending of
`Demos.ATC.Findings`, whose `combine` compares codes only for equality, so a combination of table
words over the completions of missing facts is their common code or 4, and a reader of its result
must take 1 as the own aircraft's priority.  A classification's word is 1 when it holds and 2 when
it does not, with 0 again for a malformed word.

Every Boolean word must be 0 for false or 1 for true, every class word 1 to 4, and every course
word 0 for no change of course, 1 for a change to the right, or 2 for a change to the left, in
every position, including a position that the result does not read.  The tests of §§91.113(e)
and (f) and 91.115(c) and (d) read the same course word, so the same facts give the results of
the flight rules and the water rules side by side.  Altitudes are words in feet above a datum
common to both aircraft, compared as unsigned numbers, and the host supplies equal words when it
cannot tell which aircraft is lower.  The caller supplies complete inputs: a missing fact is the
caller's to resolve, for example by testing each completion and combining the results.

The predicates and their readings:

* §91.113 applies on land and in flight, and §91.115 to an aircraft on the water.  `Vigilance`
  is the vigilance of (b) when weather conditions permit.  `GiveWay` is the duty of (b) toward a
  craft that a rule of the section gives the right-of-way: give way, and pass over, under, or
  ahead of it only well clear.  The priority comes from the caller, for example from a table.
* `Distress`, (c): a craft in distress has the right-of-way over one that is not.  When both are
  in distress the rule gives neither the right-of-way.
* `RightHand`, (d): aircraft of the same category converging at approximately the same altitude,
  not head-on or nearly so, where the aircraft to the other's right has the right-of-way.  Facts
  that place each aircraft to the other's right, or neither, give neither the right-of-way.
* `Categories`, (d): aircraft of different categories, with the pairwise rules of `CategoryOver`,
  under the conditions that the first sentence of (d) states for aircraft of the same category
  (converging at approximately the same altitude, not head-on or nearly so), which the model also
  applies to different categories.  The rules are those of (d)(1) to (4) as amended by amendment
  91-381 (90 FR 35220, July 24, 2025), in effect on December 22, 2026: a balloon has the
  right-of-way over any other category, a glider over powered aircraft, an airship over the other
  powered aircraft except one towing or refueling another aircraft, and an aircraft towing or
  refueling another aircraft over the other powered aircraft.  Powered is the criterion, whatever
  the category of the powered aircraft.
* The classes are ordinary members of four groups: 1 a balloon, 2 a glider, 3 an airship, and 4
  any other powered aircraft, including a powered-lift in either flight mode.  The caller supplies
  the classification, and the class word carries the power condition: classes 3 and 4 are powered,
  and classes 1 and 2 are not.  The caller also supplies whether each aircraft tows or refuels
  another.  An aircraft that belongs to two groups at the event, such as a glider known to be
  under power, is outside the tests, since (d)(2) would give it the right-of-way over an airship
  as a glider and (d)(3) would give the airship the right-of-way over it as a powered aircraft.
  An aircraft whose group or towing fact the caller has not settled, such as a glider whose engine
  may or may not be in use, or one of a towed combination whose roles are unclear, is outside the
  tests until the caller settles it, or tests each possible class and towing fact and combines the
  results.  The towing aircraft is read as powered, from "the other powered aircraft", which
  changes no result, since a balloon and a glider already have the right-of-way over every powered
  aircraft.
* A pair that no rule matches gets no priority: two aircraft of class 4, such as an airplane and a
  powered-lift, neither of which tows, and two aircraft of one class that the host calls different
  categories, apart from the towing rule.  Two powered aircraft that both tow also get none: the
  words of (d)(4) give each the right-of-way over the other, so the model gives it to neither.  No
  rule ranks the classes in general.  The towing rule applies only to aircraft that the host calls
  different categories, read as one of the rules for different categories, and two aircraft of one
  category are ranked by the right-hand rule on the host's same-category fact.  Neither `RightHand`
  nor `Categories` therefore gives the right-of-way to a towplane converging with an airplane on its
  right: the airplane has it under `RightHand`, and `Categories` does not reach a pair that the host
  calls one category, while the same towplane converging with a helicopter has it under `Categories`
  (`Demos.ATC.RightOfWay.Cases.towplane`).  The host's classification governs: `Categories` does not
  check the same-category fact against the two classes.
* `HeadOn`, (e): each aircraft approaching head-on or nearly so alters course to the right.
* `Overtaken`, (f) and §91.115(d): the craft being overtaken has the right-of-way.  `Overtaking`,
  (f): the overtaking aircraft alters course to the right and passes well clear.
* `Landing`, (g): an aircraft on final approach to land or landing has the right-of-way over any
  aircraft that is not, which the host's selection of the test places in flight or operating on
  the surface, including one taxiing or on the runway.  `Forcing` is the limit on that aircraft:
  it may not force off the runway surface an aircraft that has already landed and is attempting
  to make way.  `Lower`, (g): of two aircraft approaching the airport to land, the one at the lower
  altitude has the right-of-way, and equal altitudes give neither.  `CutIn` is the limit on the
  lower aircraft: it may not cut in front of or overtake an aircraft on final approach.  The limits
  are tests apart from the priority.
* `WaterVessels` and `WaterGiveWay`, §91.115(a): "insofar as possible" qualifies keeping clear of
  all vessels and avoiding impeding their navigation, which the host assesses as done to the
  extent possible when a vessel is present.  The duty to give way to a craft that a rule of
  §91.115 gives the right-of-way has no such qualification, and it is a test of its own.
  `Crossing`, (b): on crossing courses the craft to the other's right has the right-of-way.
  `WaterHeadOn`, (c): each alters course to the right to keep well clear.  `WaterOvertaking`, (d):
  the overtaking craft alters course, in either direction, to keep well clear.  `Care`, (e): with
  risk of collision, careful regard to the circumstances, including the limitations of the
  respective craft.
* `Night`, §91.209(a): sunset to sunrise, or in Alaska the time when a prominent unlighted object
  cannot be seen from 3 statute miles or the sun is more than 6 degrees below the horizon, the
  Alaska period replacing the other there.  `PositionLights`, `Parking`, and `Anchoring` are the
  separate conditions of (a)(1) to (a)(3), each of which applies on its own facts, and
  `Anticollision` is (b), which applies at all times and yields to the pilot in command's
  determination that the lights be off in the interest of safety.
* `GroundCritical`, §135.100(c) and (d): taxi under the aircraft's own power on the airport
  surface, hover taxi or air taxi by a helicopter or vertical takeoff and landing aircraft,
  takeoff, or landing.  The host supplies the operation and its own definitions of taxi, hover
  taxi, and air taxi, with no speed or height cutoff.  The flight operations below 10,000 feet of
  §135.100(c) are outside this classification. -/

namespace Demos.ATC.RightOfWay

/-! Words and outcomes. -/

/-- A Boolean word: 0 for false and 1 for true. -/
abbrev Bit (w : UInt64) : Prop := w = 0 ∨ w = 1

/-- The class of an aircraft for the rules of §91.113(d) on different categories. -/
inductive Craft where
  | balloon
  | glider
  | airship
  /-- Any other powered aircraft, such as a powered-lift in either flight mode, an airplane, or a
  powered rotorcraft. -/
  | otherPowered
  deriving DecidableEq, Repr

def Craft.code : Craft → UInt64
  | .balloon => 1
  | .glider => 2
  | .airship => 3
  | .otherPowered => 4

/-- A class word: the code of a class. -/
def IsCraft (w : UInt64) : Prop := ∃ c : Craft, c.code = w

/-- A change of course: none, to the right, or to the left. -/
inductive Turn where
  | none
  | right
  | left
  deriving DecidableEq, Repr

def Turn.code : Turn → UInt64
  | .none => 0
  | .right => 1
  | .left => 2

/-- A course word: the code of a change of course. -/
def IsTurn (w : UInt64) : Prop := ∃ t : Turn, t.code = w

/-- A powered aircraft: an airship or another powered aircraft. -/
abbrev Craft.Powered (c : Craft) : Prop := c = .airship ∨ c = .otherPowered

/-- A test's word: 0 exactly for malformed input, 1 for valid input that meets the provision,
including input outside its reach, and 2 for valid input that fails it. -/
def Decides (out : UInt64) (valid holds : Prop) : Prop :=
  (out = 0 ↔ ¬ valid) ∧ (out = 1 ↔ valid ∧ holds) ∧ (out = 2 ↔ valid ∧ ¬ holds)

/-- A priority table's word: 0 exactly for malformed input, 1 when the own aircraft has the
right-of-way under the rule, 2 when the other craft has it, and 3 when neither has it. -/
def Ranks (out : UInt64) (valid own other : Prop) : Prop :=
  (out = 0 ↔ ¬ valid) ∧ (out = 1 ↔ valid ∧ own) ∧ (out = 2 ↔ valid ∧ other) ∧
    (out = 3 ↔ valid ∧ ¬ own ∧ ¬ other)

/-! §91.113, on land and in flight. -/

/-- (b): when weather conditions permit, vigilance to see and avoid other aircraft. -/
abbrev Vigilance (weather vigilant : Prop) : Prop := weather → vigilant

/-- (b): toward a craft that a rule gives the right-of-way, give way, and pass over, under, or
ahead of it only well clear. -/
abbrev GiveWay (priority gaveWay above under ahead wellClear : Prop) : Prop :=
  priority → gaveWay ∧ (above ∨ under ∨ ahead → wellClear)

/-- (c): `a`, in distress, has the right-of-way over `b`, which is not. -/
abbrev Distress (a b : Prop) : Prop := a ∧ ¬ b

/-- (d): of aircraft of the same category converging at approximately the same altitude, not
head-on or nearly so, `a`, to the other's right, has the right-of-way over `b`, which is not to
`a`'s right. -/
abbrev RightHand (same converging level headOn aRight bRight : Prop) : Prop :=
  same ∧ converging ∧ level ∧ ¬ headOn ∧ aRight ∧ ¬ bRight

/-- (d)(1) to (4): `a` has the right-of-way over `b`, with whether each tows or refuels another
aircraft. -/
abbrev CategoryOver (a b : Craft) (aTows bTows : Prop) : Prop :=
  (a = .balloon ∧ b ≠ .balloon) ∨ (a = .glider ∧ b.Powered) ∨
    (a = .airship ∧ b = .otherPowered ∧ ¬ bTows) ∨ (a.Powered ∧ aTows ∧ b.Powered ∧ ¬ bTows)

/-- (d): of aircraft of different categories converging at approximately the same altitude, not
head-on or nearly so, `a` has the right-of-way over `b` by `CategoryOver`. -/
abbrev Categories (same converging level headOn : Prop) (a b : Craft) (aTows bTows : Prop) :
    Prop :=
  ¬ same ∧ converging ∧ level ∧ ¬ headOn ∧ CategoryOver a b aTows bTows

/-- (e): approaching head-on or nearly so, alter course to the right. -/
abbrev HeadOn (headOn : Prop) (turn : Turn) : Prop := headOn → turn = .right

/-- (f) and §91.115(d): `a`, which `b` overtakes and which does not overtake `b`, has the
right-of-way over `b`. -/
abbrev Overtaken (aOvertaking bOvertaking : Prop) : Prop := bOvertaking ∧ ¬ aOvertaking

/-- (f): an overtaking aircraft alters course to the right and passes well clear. -/
abbrev Overtaking (overtaking : Prop) (turn : Turn) (wellClear : Prop) : Prop :=
  overtaking → turn = .right ∧ wellClear

/-- (g): `a`, on final approach to land or landing, has the right-of-way over `b`, which is not.
The host's selection of the test places `b` in flight or operating on the surface. -/
abbrev Landing (aFinal bFinal : Prop) : Prop := aFinal ∧ ¬ bFinal

/-- (g): an aircraft on final approach or landing may not force off the runway surface an
aircraft that has already landed and is attempting to make way. -/
abbrev Forcing (claims landed makingWay forced : Prop) : Prop :=
  claims ∧ landed ∧ makingWay → ¬ forced

/-- (g): of two aircraft approaching an airport to land, `a`, at the lower altitude, has the
right-of-way over `b`. -/
abbrev Lower (aApproach bApproach : Prop) (aAltitude bAltitude : Nat) : Prop :=
  aApproach ∧ bApproach ∧ aAltitude < bAltitude

/-- (g): the lower aircraft may not cut in front of or overtake another on final approach. -/
abbrev CutIn (ownApproach otherApproach : Prop) (ownAltitude otherAltitude : Nat)
    (otherFinal cutIn overtook : Prop) : Prop :=
  Lower ownApproach otherApproach ownAltitude otherAltitude ∧ otherFinal → ¬ cutIn ∧ ¬ overtook

/-! §91.115, on the water. -/

/-- (a): with a vessel present, keep clear of all vessels and avoid impeding their navigation,
each as the host assesses it done to the extent possible. -/
abbrev WaterVessels (vessel clear unimpeded : Prop) : Prop := vessel → clear ∧ unimpeded

/-- (a): give way to a craft that a rule of §91.115 gives the right-of-way. -/
abbrev WaterGiveWay (priority gaveWay : Prop) : Prop := priority → gaveWay

/-- (b): on crossing courses, `a`, to the other's right, has the right-of-way over `b`, which is
not to `a`'s right. -/
abbrev Crossing (crossing aRight bRight : Prop) : Prop := crossing ∧ aRight ∧ ¬ bRight

/-- (c): approaching head-on or nearly so, alter course to the right to keep well clear. -/
abbrev WaterHeadOn (headOn : Prop) (turn : Turn) (wellClear : Prop) : Prop :=
  headOn → turn = .right ∧ wellClear

/-- (d): the overtaking craft alters course, in either direction, to keep well clear. -/
abbrev WaterOvertaking (overtaking : Prop) (turn : Turn) (wellClear : Prop) : Prop :=
  overtaking → turn ≠ .none ∧ wellClear

/-- (e): with risk of collision, careful regard to the existing circumstances, including the
limitations of the respective craft. -/
abbrev Care (risk careful limitations : Prop) : Prop := risk → careful ∧ limitations

/-! §91.209. -/

/-- (a): sunset to sunrise, or in Alaska the time when a prominent unlighted object cannot be seen
from 3 statute miles or the sun is more than 6 degrees below the horizon. -/
abbrev Night (sunset unseen sunLow alaska : Prop) : Prop :=
  (¬ alaska ∧ sunset) ∨ (alaska ∧ (unseen ∨ sunLow))

/-- (a)(1): in the period, operate only with lighted position lights. -/
abbrev PositionLights (period operating lit : Prop) : Prop := period ∧ operating → lit

/-- (a)(2): in the period, park or move in, or in dangerous proximity to, a night flight
operations area only clearly illuminated, with lighted position lights, or in an area marked by
obstruction lights. -/
abbrev Parking (period parks near illuminated lit marked : Prop) : Prop :=
  period ∧ parks ∧ near → illuminated ∨ lit ∨ marked

/-- (a)(3): in the period, anchor only with lighted anchor lights or in an area where vessels need
no anchor lights. -/
abbrev Anchoring (period anchored lit exempt : Prop) : Prop := period ∧ anchored → lit ∨ exempt

/-- (b): operate an aircraft equipped with an anticollision light system only with the lights
lighted, unless the pilot in command determined that turning them off was in the interest of
safety because of operating conditions. -/
abbrev Anticollision (equipped operating lit off : Prop) : Prop :=
  equipped ∧ operating → lit ∨ off

/-! §135.100(c) and (d). -/

/-- A ground critical phase: taxi under the aircraft's own power on the airport surface, hover
taxi or air taxi by a helicopter or vertical takeoff and landing aircraft, takeoff, or landing. -/
abbrev GroundCritical (taxi vertical hover airTaxi takeoff landing : Prop) : Prop :=
  taxi ∨ (vertical ∧ (hover ∨ airTaxi)) ∨ takeoff ∨ landing

end Demos.ATC.RightOfWay
