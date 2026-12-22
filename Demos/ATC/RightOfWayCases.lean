module

public import Demos.ATC.RightOfWayProof

@[expose] public section

/-! Cases of the pilot tests, decided in the kernel on the words of `Demos/ATC/RightOfWay.lean`.
Each case's meaning in the terms of `Demos/ATC/RightOfWaySpec.lean` follows from the exactness
theorems of `Demos/ATC/RightOfWayProof.lean`.  Boolean words are 0 and 1, class words are 1 for a
balloon, 2 for a glider, 3 for an airship, and 4 for any other powered aircraft, including a
powered-lift in either flight mode, course words are 0 for no change of course, 1 for a turn to the
right, and 2 for a turn to the left, and a table's words are 1 for the own aircraft, 2 for the other
craft, and 3 for neither. -/

namespace Demos.ATC.RightOfWay.Cases

/-- §91.113(c) and (d): the right-hand rule within a category, and outside its reach when the
aircraft approach head-on or belong to different categories.  Between categories a glider has the
right-of-way over an airplane and over an airship, an airplane that tows has it over an airship,
an airship has it over an airplane that does not tow, and a balloon has it over an airplane that
tows.  No rule matches an airplane and a rotorcraft that do not tow, an airship and an airplane
that both tow get none, since the words of (d)(4) give each the right-of-way over the other, and
the category rules do not reach classes that the host calls one category.  One
aircraft in distress has the right-of-way, and two get none. -/
theorem priorities :
    rightHand 1 1 1 0 0 1 = 2 ∧ rightHand 1 1 1 0 1 0 = 1 ∧ rightHand 1 1 1 1 0 1 = 3 ∧
    rightHand 0 1 1 0 0 1 = 3 ∧
    categories 0 1 1 0 2 4 0 0 = 1 ∧ categories 0 1 1 0 2 3 0 0 = 1 ∧
    categories 0 1 1 0 3 4 0 1 = 2 ∧ categories 0 1 1 0 3 4 0 0 = 1 ∧
    categories 0 1 1 0 1 4 0 1 = 1 ∧ categories 0 1 1 0 4 4 0 0 = 3 ∧
    categories 0 1 1 0 3 4 1 1 = 3 ∧ categories 1 1 1 0 2 4 0 0 = 3 ∧
    distress 0 1 = 2 ∧ distress 1 1 = 3 := by
  decide +kernel

/-- §91.113(d)(2): a glider has the right-of-way over a powered-lift, class 4 in either flight
mode, whether the glider is the own aircraft or the other, and whether or not the powered-lift
tows. -/
theorem glider_powered_lift :
    categories 0 1 1 0 2 4 0 0 = 1 ∧ categories 0 1 1 0 4 2 0 0 = 2 ∧
    categories 0 1 1 0 2 4 0 1 = 1 := by
  decide +kernel

/-- §91.113(d)(3): an airship has the right-of-way over a powered-lift that does not tow or
refuel another aircraft, whether the airship is the own aircraft or the other. -/
theorem airship_powered_lift :
    categories 0 1 1 0 3 4 0 0 = 1 ∧ categories 0 1 1 0 4 3 0 0 = 2 := by
  decide +kernel

/-- §91.113(d)(3) and (4), the towing exception: a powered-lift towing or refueling another
aircraft has the right-of-way over an airship that does not, an airship that tows has it over a
powered-lift that does not, and an airship and a powered-lift that both tow get none. -/
theorem towing_exception :
    categories 0 1 1 0 3 4 0 1 = 2 ∧ categories 0 1 1 0 4 3 1 0 = 1 ∧
    categories 0 1 1 0 3 4 1 0 = 1 ∧ categories 0 1 1 0 3 4 1 1 = 3 := by
  decide +kernel

/-- §91.113(b): vigilance when weather permits, which weather that does not permit leaves outside
the provision's reach.  An aircraft that gives way to a craft with the right-of-way but passes
ahead of it without being well clear fails, passing well clear meets the duty, not giving way
fails it, and without a priority the duty does not reach. -/
theorem giving_way :
    vigilance 1 1 = 1 ∧ vigilance 1 0 = 2 ∧ vigilance 0 0 = 1 ∧
    giveWay 1 1 0 0 1 0 = 2 ∧ giveWay 1 1 0 0 1 1 = 1 ∧ giveWay 1 0 0 0 0 0 = 2 ∧
    giveWay 0 0 1 0 0 0 = 1 := by
  decide +kernel

/-- Water against flight, on the same course words (1 for a turn to the right, 2 to the left):
approaching head-on, a turn to the right meets §91.113(e) and, without keeping well clear, fails
§91.115(c), and a turn to the left fails both.  Overtaking with a turn to the left that passes well
clear fails §91.113(f), which requires the right, and meets §91.115(d), which requires no
direction, while no change of course fails both.  Under both sections the overtaken craft has the
right-of-way. -/
theorem water_flight :
    headOn 1 1 = 1 ∧ waterHeadOn 1 1 0 = 2 ∧ waterHeadOn 1 1 1 = 1 ∧ headOn 1 2 = 2 ∧
    waterHeadOn 1 2 1 = 2 ∧ overtaking 1 2 1 = 2 ∧ waterOvertaking 1 2 1 = 1 ∧
    overtaking 1 0 1 = 2 ∧ waterOvertaking 1 0 1 = 2 ∧ overtaken 0 1 = 1 ∧
    waterOvertaken 1 0 = 2 := by
  decide +kernel

/-- §91.113(g): an aircraft on final approach has the right-of-way over one taxiing or on the
runway, and two on final get none from that rule.  The landing aircraft fails the limit when it
forces off the runway an aircraft that has landed and is making way, and the limit does not reach
an aircraft that is not making way.  Of two approaching aircraft the lower has the right-of-way
and equal altitudes give none.  The lower aircraft fails its limit when it cuts in front of one on
final or overtakes it, a limit that does not reach a higher aircraft. -/
theorem landings :
    landing 0 1 = 2 ∧ landing 1 1 = 3 ∧ forcing 1 1 1 1 = 2 ∧ forcing 1 1 0 1 = 1 ∧
    lower 1 1 1500 2000 = 1 ∧ lower 1 1 2000 2000 = 3 ∧ lower 1 1 2500 2000 = 2 ∧
    cutIn 1 1 1500 2000 1 1 0 = 2 ∧ cutIn 1 1 1500 2000 1 0 1 = 2 ∧
    cutIn 1 1 2500 2000 1 1 0 = 1 := by
  decide +kernel

/-- §91.115(a), (b), and (e): with a vessel present, keeping clear and not impeding, each as far
as possible, meets the first test and failing to keep clear fails it, with no vessel present the
test does not reach, and the duty to give way is a test of its own.  The craft to the right on
crossing courses has the right-of-way, and careful regard must include the limitations of the
craft. -/
theorem water :
    waterVessels 1 1 1 = 1 ∧ waterVessels 1 0 1 = 2 ∧ waterVessels 0 0 0 = 1 ∧
    waterGiveWay 1 0 = 2 ∧ waterGiveWay 1 1 = 1 ∧ crossing 1 0 1 = 2 ∧ crossing 0 0 1 = 3 ∧
    care 1 1 0 = 2 ∧ care 0 0 0 = 1 := by
  decide +kernel

/-- §91.209: in Alaska the period begins before sunset when a prominent unlighted object cannot
be seen from 3 statute miles, which outside Alaska is no part of it, it holds after sunset with
the sun more than 6 degrees below the horizon, and after sunset with the object visible and the
sun higher it has not begun.  An area marked by obstruction lights meets (a)(2) without lights, an
area where vessels need no anchor lights meets (a)(3), and the pilot in command's determination
excuses unlit anticollision lights. -/
theorem lights :
    night 0 1 0 1 = 1 ∧ night 0 1 0 0 = 2 ∧ night 1 0 1 1 = 1 ∧ night 1 0 0 1 = 2 ∧
    night 1 0 0 0 = 1 ∧ positionLights 1 1 0 = 2 ∧ parking 1 1 1 0 0 1 = 1 ∧
    parking 1 1 1 0 0 0 = 2 ∧ anchoring 1 1 0 1 = 1 ∧ anticollision 1 1 0 1 = 1 ∧
    anticollision 1 1 0 0 = 2 := by
  decide +kernel

/-- §135.100(c) and (d): hover taxi by a helicopter is a ground critical phase, the same fact for
an aircraft that the host does not classify as a helicopter or vertical takeoff and landing
aircraft is not, and takeoff is. -/
theorem ground :
    groundCritical 0 1 1 0 0 0 = 1 ∧ groundCritical 0 0 1 0 0 0 = 2 ∧
    groundCritical 0 0 0 0 1 0 = 1 := by
  decide +kernel

/-- Malformed words give 0, including in positions that the result does not read.  The cases are
a vigilance word of 2 when weather does not permit, an odd word of 3 whose low bit is 1, class
words 0 and 5, a towing word of 2, a Boolean word of 2 beside altitudes, a word of 2^32, and a
course word of 3.  Altitudes may be any words. -/
theorem malformed :
    vigilance 0 2 = 0 ∧ vigilance 3 1 = 0 ∧ categories 0 1 1 0 0 4 0 0 = 0 ∧
    categories 0 1 1 0 2 5 0 0 = 0 ∧ categories 0 0 0 0 2 4 2 0 = 0 ∧ lower 2 1 5 6 = 0 ∧
    lower 1 1 0 18446744073709551615 = 1 ∧ giveWay 0 0 0x100000000 0 0 0 = 0 ∧
    waterOvertaking 0 3 0 = 0 := by
  decide +kernel

/-- The towing rule among different categories only: a towplane converging with an airplane on
its right that the host calls one category gets the right-of-way neither from the right-hand rule,
which gives it to the airplane, nor from the category rules, which do not reach the pair, while
the same towplane converging with a helicopter, a different category of the same class, has it. -/
theorem towplane :
    rightHand 1 1 1 0 0 1 = 2 ∧ categories 1 1 1 0 4 4 1 0 = 3 ∧
    categories 0 1 1 0 4 4 1 0 = 1 := by
  decide +kernel

end Demos.ATC.RightOfWay.Cases
