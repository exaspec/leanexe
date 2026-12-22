module

public import Demos.ATC.TerminalSpec

@[expose] public section

/-! The separation amendments of `Demos/ATC/TerminalSpec.lean` on 64-bit words, in ten calls.
Every word is unsigned.  The codes common to the calls:

* Evidence: 0 missing, 1 yes, 2 no.
* A finding: 0 not applicable, 1 met, 2 failed, 3 incomplete, 4 outside the model.  A findings
  word holds finding `k` in bits `3k` to `3k + 2`.
* A verdict: a finding of the call as a whole, failed when some finding failed, else incomplete,
  else outside, else met, else not applicable; 7 for malformed words.
* A malformed mask: bit `k` set when argument `k` (from 0) is out of its range.

Every call but `exchange` returns the verdict, the findings word, and the mask, which is 0 for
well-formed words; malformed words return 7, 0, and the mask.  Flight levels are in hundreds of
feet, vertical and runway distances in feet, and lateral distances in thousandths of a nautical
mile; every value of them is valid.

`visual` takes the flight levels of aircraft A and B, the evidence of approved separation before
and after, of the assessment of performance, wake, closure rate, routes, weather, and position, of
weather that allows continued sight, that the leader is a super, the airspace (0 missing, 1 Class
B, 2 Class C, 3 TRSA, 4 other), and for A and then B the evidence that it is a helicopter or
powered-lift aircraft and that it crosses the flight path of an arriving or departing aircraft.
Its twelve findings: both below FL180, before, after, the six assessments, continued sight, a
leader that is not a super, and no exclusion under N JO 7110.801.

`tower` takes the evidence of communication with at least one aircraft, both aircraft seen,
timely advisories, the tower applying visual separation, necessary instructions, successive
departures, their feasibility, a wake separation requirement, adjacent tower operations, and
their authorization.  Its eight findings follow that order, with feasibility and authorization
applying when the departures or the adjacent operations occur, and the wake finding met when no
wake separation is required.

`pilot` takes the evidence of communication with one aircraft and of the ability to communicate
with the other, the exchange paths (0 to 3, as `exchange` returns them), converging courses, the
other aircraft informed, a transfer, its coordination, a merge the controller expects, its
projected vertical separation, the instructions, a merge that occurred, and its observed vertical
separation.  Its seven findings: communication, the other aircraft reachable, an exchange,
converging courses, transfer, the merge action (applying to an expected merge below 500 feet),
and the merge outcome (applying to a merge that occurred, met at 500 feet or more).

`exchange` takes the reducer state (the controller path's stage 0 to 4 plus 8 times the pilot
path's stage 0 to 2, 0 at the start) and one event: kind plus 16 times flags, with kind 1 traffic
information (flags 1 position, 2 direction, 4 type, 8 intentions), 2 sight report, 3 instruction,
4 acknowledgment (flags 1 addressed, 2 call sign), 5 pilot statement (flags 1 sight, 2
undertaking), and 6 approval.  Flag 8 of traffic information is set when the information covers
any intentions that are not obvious, including when there are none to cover.  It returns the next
state, the paths (bit 0 the controller path, bit 1 the pilot path), and the mask; malformed words
return 0, 7, and the mask, and the paths word 7 marks them.

`joint` takes the findings word of `visual`, the findings word of the method's call, and the
method (1 tower, 2 pilot).  It accepts exactly the findings words of rows, which those calls
return on well-formed arguments: each digit must be a finding that its position can take.  It
returns the joint verdict, the verdicts of the two parts (the common one plus 8 times the
method's), and the mask: bit 0 for a common word that is the findings word of no `Visual` row,
bit 1 for a method word that is the findings word of no row of the method, or for any method word
when the method code is neither 1 nor 2, and bit 2 for a method code other than 1 and 2.

`wake` takes the evidence that wake separation is required and that it is provided.

`advisory` takes the evidence of Class D, the centerline distance, A and B on or approaching
their centerlines, the maneuvers of A and B (0 missing, 1 straight-in, 2 turning base, 3 will
turn base, 4 other), opposing base turns, the omission requests of A and B, the advisories issued
to A and B, the controller's judgment for A and B, A and B on frequency, and Class A.  Its four
findings: §2-1-21(d) to A, to B, and the general advisory to A, to B.

`multiple` takes the evidence that A and B were informed, that the targets touched, of visual
separation applied, of A and B established, of intersecting paths, of separation until visual
separation, of parallel runways, the runway distance, and the order, separation until
established, sight report, and instruction at the clearance of the succeeding aircraft.  Its nine
findings follow that order, the four tests of §7-4-4c1 applying to parallel runways less than 2500
feet apart, and the last reports parallel runways 2500 feet or more apart as outside the model.

`overtake` takes the evidence of parallel runways, the runway distance, adjacent courses,
overtaking, tower-applied visual separation, inside tower-delegated airspace, past the transfer of
control point, and a wake separation requirement.  Its three findings: the exception, no wake
separation requirement, and the scope as in `multiple`.

`radar` takes the service (0 missing, 1 §7-6-2, 2 §7-7-3, 3 §7-8-3, 4 §7-9-4(c), 5 none), the
method (0 missing, 1 visual, 2 vertical, 3 target resolution), the joint visual verdict (0 to 4),
the vertical distance, the evidence of ISR displayed, of resolution, of both targets identified,
the lateral distance, the evidence for A of an assigned course or heading and of the local VFR
traffic pattern, the same for B, of a VFR helicopter or powered-lift aircraft and of the other
being one, and of an advisory due and issued and a safety alert due and issued.  Its eight
findings: the visual method, the vertical method, no ISR, resolution, A and B within 1.5 NM, the
advisory, and the safety alert. -/

namespace Demos.ATC.Terminal

/-! Codes. -/

/-- The largest word, the range of a word that every value fills. -/
def top : UInt64 := 18446744073709551615

/-- 1 when the word `w` is above its largest valid value `limit`. -/
def bad (w limit : UInt64) : UInt64 := if limit < w then 1 else 0

def eand (a b : UInt64) : UInt64 :=
  if a == 2 || b == 2 then 2 else if a == 0 || b == 0 then 0 else 1

def eor (a b : UInt64) : UInt64 :=
  if a == 1 || b == 1 then 1 else if a == 0 || b == 0 then 0 else 2

def enot (a : UInt64) : UInt64 := if a == 1 then 2 else if a == 2 then 1 else 0

def ebool (b : Bool) : UInt64 := if b then 1 else 2

def need (e : UInt64) : UInt64 := if e == 1 then 1 else if e == 2 then 2 else 3

def gate (a f : UInt64) : UInt64 := if a == 1 then f else if a == 2 then 0 else 3

def rank (f : UInt64) : UInt64 :=
  if f == 0 then 0 else if f == 1 then 1 else if f == 4 then 2 else if f == 3 then 3 else 4

def join (a b : UInt64) : UInt64 := if rank b ≤ rank a then a else b

/-- Class B, Class C, or TRSA airspace. -/
def busy (a : UInt64) : UInt64 := if a == 0 then 0 else if a ≤ 3 then 1 else 2

/-- The evidence that the maneuver `m` is `k`. -/
def is (m k : UInt64) : UInt64 := if m == 0 then 0 else if m == k then 1 else 2

def pairs (x y opposing : UInt64) : UInt64 :=
  let x1 := is x 1
  let x3 := is x 3
  let y1 := is y 1
  let y2 := is y 2
  let y3 := is y 3
  let a := eand x1 y2
  let b := eand x3 y1
  let c := eand y3 opposing
  let d := eand x3 c
  let e := eor b d
  eor a e

def applies (service vfrRotor otherRotor : UInt64) : UInt64 :=
  let both := eand vfrRotor otherRotor
  let basic := enot both
  if service == 0 then 0 else if service == 5 then 2 else if service == 1 then basic else 1

def uses (method k : UInt64) : UInt64 := if method == 0 then 0 else ebool (method == k)

def asMethod (v : UInt64) : UInt64 :=
  if v == 1 then 1 else if v == 2 then 2 else if v == 4 then 4 else 3

/-- The finding `f` under basic radar service, and outside the model under other services. -/
def basicOr (service f : UInt64) : UInt64 := if service == 1 then f else 4

/-! The calls on evidence. -/

def visual (fa fb before after perf wake closure routes weather pos sight lsuper air rotA crA rotB
  crB : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let m0 := bad fa top
  let m1 := bad fb top
  let m2 := bad before 2
  let m3 := bad after 2
  let m4 := bad perf 2
  let m5 := bad wake 2
  let m6 := bad closure 2
  let m7 := bad routes 2
  let m8 := bad weather 2
  let m9 := bad pos 2
  let m10 := bad sight 2
  let m11 := bad lsuper 2
  let m12 := bad air 4
  let m13 := bad rotA 2
  let m14 := bad crA 2
  let m15 := bad rotB 2
  let m16 := bad crB 2
  let m := m0 + 2 * (m1 + 2 * (m2 + 2 * (m3 + 2 * (m4 + 2 * (m5 + 2 * (m6 + 2 * (m7 + 2 * (m8 + 2 *
    (m9 + 2 * (m10 + 2 * (m11 + 2 * (m12 + 2 * (m13 + 2 * (m14 + 2 * (m15 + 2 * (m16 + 2 *
    0))))))))))))))))
  if m == 0 then
    let x0 := ebool (fa < 180 && fb < 180)
    let f0 := need x0
    let f1 := need before
    let f2 := need after
    let f3 := need perf
    let f4 := need wake
    let f5 := need closure
    let f6 := need routes
    let f7 := need weather
    let f8 := need pos
    let f9 := need sight
    let x1 := enot lsuper
    let f10 := need x1
    let x2 := busy air
    let x3 := eand rotA crA
    let x4 := eand rotB crB
    let x5 := eor x3 x4
    let x6 := eand x2 x5
    let x7 := enot x6
    let f11 := need x7
    let j11 := join f11 0
    let j10 := join f10 j11
    let j9 := join f9 j10
    let j8 := join f8 j9
    let j7 := join f7 j8
    let j6 := join f6 j7
    let j5 := join f5 j6
    let j4 := join f4 j5
    let j3 := join f3 j4
    let j2 := join f2 j3
    let j1 := join f1 j2
    let j0 := join f0 j1
    (j0, f0 + 8 * (f1 + 8 * (f2 + 8 * (f3 + 8 * (f4 + 8 * (f5 + 8 * (f6 + 8 * (f7 + 8 * (f8 + 8 *
      (f9 + 8 * (f10 + 8 * (f11 + 8 * 0))))))))))), 0)
  else (7, 0, m)

def tower (comm sees adv app instr succ feas wakeReq adj auth : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let m0 := bad comm 2
  let m1 := bad sees 2
  let m2 := bad adv 2
  let m3 := bad app 2
  let m4 := bad instr 2
  let m5 := bad succ 2
  let m6 := bad feas 2
  let m7 := bad wakeReq 2
  let m8 := bad adj 2
  let m9 := bad auth 2
  let m := m0 + 2 * (m1 + 2 * (m2 + 2 * (m3 + 2 * (m4 + 2 * (m5 + 2 * (m6 + 2 * (m7 + 2 * (m8 + 2 *
    (m9 + 2 * 0)))))))))
  if m == 0 then
    let f0 := need comm
    let f1 := need sees
    let f2 := need adv
    let f3 := need app
    let f4 := need instr
    let x0 := need feas
    let f5 := gate succ x0
    let x1 := enot wakeReq
    let f6 := need x1
    let x2 := need auth
    let f7 := gate adj x2
    let j7 := join f7 0
    let j6 := join f6 j7
    let j5 := join f5 j6
    let j4 := join f4 j5
    let j3 := join f3 j4
    let j2 := join f2 j3
    let j1 := join f1 j2
    let j0 := join f0 j1
    (j0, f0 + 8 * (f1 + 8 * (f2 + 8 * (f3 + 8 * (f4 + 8 * (f5 + 8 * (f6 + 8 * (f7 + 8 * 0))))))), 0)
  else (7, 0, m)

def pilot (comm reach exch conv inf trans coord mexp proj instr merged obs : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let m0 := bad comm 2
  let m1 := bad reach 2
  let m2 := bad exch 3
  let m3 := bad conv 2
  let m4 := bad inf 2
  let m5 := bad trans 2
  let m6 := bad coord 2
  let m7 := bad mexp 2
  let m8 := bad proj top
  let m9 := bad instr 2
  let m10 := bad merged 2
  let m11 := bad obs top
  let m := m0 + 2 * (m1 + 2 * (m2 + 2 * (m3 + 2 * (m4 + 2 * (m5 + 2 * (m6 + 2 * (m7 + 2 * (m8 + 2 *
    (m9 + 2 * (m10 + 2 * (m11 + 2 * 0)))))))))))
  if m == 0 then
    let f0 := need comm
    let f1 := need reach
    let x0 := ebool (exch != 0)
    let f2 := need x0
    let x1 := need inf
    let f3 := gate conv x1
    let x2 := need coord
    let f4 := gate trans x2
    let x3 := ebool (proj < 500)
    let x4 := eand mexp x3
    let x5 := need instr
    let f5 := gate x4 x5
    let x6 := ebool (500 ≤ obs)
    let x7 := need x6
    let f6 := gate merged x7
    let j6 := join f6 0
    let j5 := join f5 j6
    let j4 := join f4 j5
    let j3 := join f3 j4
    let j2 := join f2 j3
    let j1 := join f1 j2
    let j0 := join f0 j1
    (j0, f0 + 8 * (f1 + 8 * (f2 + 8 * (f3 + 8 * (f4 + 8 * (f5 + 8 * (f6 + 8 * 0)))))), 0)
  else (7, 0, m)

def wake (req prov : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let m0 := bad req 2
  let m1 := bad prov 2
  let m := m0 + 2 * (m1 + 2 * 0)
  if m == 0 then
    let x0 := need prov
    let f0 := gate req x0
    let j0 := join f0 0
    (j0, f0 + 8 * 0, 0)
  else (7, 0, m)

def advisory (classD sep onA onB manA manB opp omitA omitB issA issB judA judB freqA freqB classA :
  UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let m0 := bad classD 2
  let m1 := bad sep top
  let m2 := bad onA 2
  let m3 := bad onB 2
  let m4 := bad manA 4
  let m5 := bad manB 4
  let m6 := bad opp 2
  let m7 := bad omitA 2
  let m8 := bad omitB 2
  let m9 := bad issA 2
  let m10 := bad issB 2
  let m11 := bad judA 2
  let m12 := bad judB 2
  let m13 := bad freqA 2
  let m14 := bad freqB 2
  let m15 := bad classA 2
  let m := m0 + 2 * (m1 + 2 * (m2 + 2 * (m3 + 2 * (m4 + 2 * (m5 + 2 * (m6 + 2 * (m7 + 2 * (m8 + 2 *
    (m9 + 2 * (m10 + 2 * (m11 + 2 * (m12 + 2 * (m13 + 2 * (m14 + 2 * (m15 + 2 * 0)))))))))))))))
  if m == 0 then
    let x0 := ebool (sep ≤ 1000)
    let x1 := eand onA onB
    let x2 := eand x0 x1
    let x3 := eand classD x2
    let x4 := pairs manA manB opp
    let x5 := enot omitA
    let x6 := eand x4 x5
    let x7 := eand x3 x6
    let x8 := need issA
    let f0 := gate x7 x8
    let x9 := pairs manB manA opp
    let x10 := enot omitB
    let x11 := eand x9 x10
    let x12 := eand x3 x11
    let x13 := need issB
    let f1 := gate x12 x13
    let x14 := eand judA freqA
    let x15 := enot classA
    let x16 := eand x15 x5
    let x17 := eand x14 x16
    let f2 := gate x17 x8
    let x18 := eand judB freqB
    let x19 := eand x15 x10
    let x20 := eand x18 x19
    let f3 := gate x20 x13
    let j3 := join f3 0
    let j2 := join f2 j3
    let j1 := join f1 j2
    let j0 := join f0 j1
    (j0, f0 + 8 * (f1 + 8 * (f2 + 8 * (f3 + 8 * 0))), 0)
  else (7, 0, m)

def multiple (infA infB touched visApp estA estB inter sepVis par sep order sepEst sight instr :
  UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let m0 := bad infA 2
  let m1 := bad infB 2
  let m2 := bad touched 2
  let m3 := bad visApp 2
  let m4 := bad estA 2
  let m5 := bad estB 2
  let m6 := bad inter 2
  let m7 := bad sepVis 2
  let m8 := bad par 2
  let m9 := bad sep top
  let m10 := bad order 2
  let m11 := bad sepEst 2
  let m12 := bad sight 2
  let m13 := bad instr 2
  let m := m0 + 2 * (m1 + 2 * (m2 + 2 * (m3 + 2 * (m4 + 2 * (m5 + 2 * (m6 + 2 * (m7 + 2 * (m8 + 2 *
    (m9 + 2 * (m10 + 2 * (m11 + 2 * (m12 + 2 * (m13 + 2 * 0)))))))))))))
  if m == 0 then
    let f0 := need infA
    let f1 := need infB
    let x0 := eand estA estB
    let x1 := eand visApp x0
    let x2 := need x1
    let f2 := gate touched x2
    let x3 := need sepVis
    let f3 := gate inter x3
    let x4 := ebool (sep < 2500)
    let x5 := eand par x4
    let x6 := need order
    let f4 := gate x5 x6
    let x7 := need sepEst
    let f5 := gate x5 x7
    let x8 := need sight
    let f6 := gate x5 x8
    let x9 := need instr
    let f7 := gate x5 x9
    let x10 := ebool (2500 ≤ sep)
    let x11 := eand par x10
    let f8 := gate x11 4
    let j8 := join f8 0
    let j7 := join f7 j8
    let j6 := join f6 j7
    let j5 := join f5 j6
    let j4 := join f4 j5
    let j3 := join f3 j4
    let j2 := join f2 j3
    let j1 := join f1 j2
    let j0 := join f0 j1
    (j0, f0 + 8 * (f1 + 8 * (f2 + 8 * (f3 + 8 * (f4 + 8 * (f5 + 8 * (f6 + 8 * (f7 + 8 * (f8 + 8 *
      0)))))))), 0)
  else (7, 0, m)

def overtake (par sep adj over tvis inside past wakeReq : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let m0 := bad par 2
  let m1 := bad sep top
  let m2 := bad adj 2
  let m3 := bad over 2
  let m4 := bad tvis 2
  let m5 := bad inside 2
  let m6 := bad past 2
  let m7 := bad wakeReq 2
  let m := m0 + 2 * (m1 + 2 * (m2 + 2 * (m3 + 2 * (m4 + 2 * (m5 + 2 * (m6 + 2 * (m7 + 2 * 0)))))))
  if m == 0 then
    let x0 := ebool (sep < 2500)
    let x1 := eand par x0
    let x2 := eand adj over
    let x3 := eand x1 x2
    let x4 := eor inside past
    let x5 := eand tvis x4
    let x6 := need x5
    let f0 := gate x3 x6
    let x7 := enot wakeReq
    let x8 := need x7
    let f1 := gate x3 x8
    let x9 := ebool (2500 ≤ sep)
    let x10 := eand par x9
    let f2 := gate x10 4
    let j2 := join f2 0
    let j1 := join f1 j2
    let j0 := join f0 j1
    (j0, f0 + 8 * (f1 + 8 * (f2 + 8 * 0)), 0)
  else (7, 0, m)

def radar (service method vis vertical isr resolved identified lateral courseA patternA courseB
  patternB vfrRotor otherRotor advDue advIss alertDue alertIss : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let m0 := bad service 5
  let m1 := bad method 3
  let m2 := bad vis 4
  let m3 := bad vertical top
  let m4 := bad isr 2
  let m5 := bad resolved 2
  let m6 := bad identified 2
  let m7 := bad lateral top
  let m8 := bad courseA 2
  let m9 := bad patternA 2
  let m10 := bad courseB 2
  let m11 := bad patternB 2
  let m12 := bad vfrRotor 2
  let m13 := bad otherRotor 2
  let m14 := bad advDue 2
  let m15 := bad advIss 2
  let m16 := bad alertDue 2
  let m17 := bad alertIss 2
  let m := m0 + 2 * (m1 + 2 * (m2 + 2 * (m3 + 2 * (m4 + 2 * (m5 + 2 * (m6 + 2 * (m7 + 2 * (m8 + 2 *
    (m9 + 2 * (m10 + 2 * (m11 + 2 * (m12 + 2 * (m13 + 2 * (m14 + 2 * (m15 + 2 * (m16 + 2 * (m17 + 2
    * 0)))))))))))))))))
  if m == 0 then
    let x0 := applies service vfrRotor otherRotor
    let x1 := uses method 1
    let x2 := eand x0 x1
    let x3 := asMethod vis
    let x4 := basicOr service x3
    let f0 := gate x2 x4
    let x5 := uses method 2
    let x6 := eand x0 x5
    let x7 := ebool (500 ≤ vertical)
    let x8 := need x7
    let x9 := basicOr service x8
    let f1 := gate x6 x9
    let x10 := uses method 3
    let x11 := eand x0 x10
    let x12 := enot isr
    let x13 := need x12
    let f2 := gate x11 x13
    let x14 := need resolved
    let f3 := gate x11 x14
    let x15 := ebool (lateral < 1500)
    let x16 := eand identified x15
    let x17 := eand x11 x16
    let x18 := eor courseA patternA
    let x19 := need x18
    let f4 := gate x17 x19
    let x20 := eor courseB patternB
    let x21 := need x20
    let f5 := gate x17 x21
    let x22 := need advIss
    let f6 := gate advDue x22
    let x23 := need alertIss
    let f7 := gate alertDue x23
    let j7 := join f7 0
    let j6 := join f6 j7
    let j5 := join f5 j6
    let j4 := join f4 j5
    let j3 := join f3 j4
    let j2 := join f2 j3
    let j1 := join f1 j2
    let j0 := join f0 j1
    (j0, f0 + 8 * (f1 + 8 * (f2 + 8 * (f3 + 8 * (f4 + 8 * (f5 + 8 * (f6 + 8 * (f7 + 8 * 0))))))), 0)
  else (7, 0, m)

/-! The exchange. -/

def eventOk (e : UInt64) : Bool :=
  (e % 16 == 1 && e / 16 < 16) || ((e % 16 == 4 || e % 16 == 5) && e / 16 < 4) ||
    ((e % 16 == 2 || e % 16 == 3 || e % 16 == 6) && e / 16 == 0)

/-- The controller path's next stage. -/
def nextA (s e : UInt64) : UInt64 :=
  if s == 0 && e == 241 then 1 else if s == 1 && e == 2 then 2 else if s == 2 && e == 3 then 3
  else if s == 3 && e == 52 then 4 else s

/-- The pilot path's next stage. -/
def nextB (s e : UInt64) : UInt64 :=
  if s == 0 && e == 53 then 1 else if s == 1 && e == 6 then 2 else s

def exchange (state event : UInt64) : UInt64 × UInt64 × UInt64 :=
  let m := (if state < 24 && state % 8 ≤ 4 then 0 else 1) + 2 * (if eventOk event then 0 else 1)
  if m == 0 then
    let a := nextA (state % 8) event
    let b := nextB (state / 8) event
    (a + 8 * b, (if a == 4 then 1 else 0) + (if b == 2 then 2 else 0), 0)
  else (0, 7, m)

/-! The joint condition. -/

/-- A digit that `need` gives: met, failed, or incomplete. -/
def needDigit (d : UInt64) : Bool := 1 ≤ d && d ≤ 3

/-- A digit that `need` of a comparison gives: met or failed. -/
def boolDigit (d : UInt64) : Bool := d == 1 || d == 2

/-- A digit that a gate gives: not applicable, met, failed, or incomplete. -/
def gateDigit (d : UInt64) : Bool := d ≤ 3

/-- The words of `visual`'s findings: twelve digits, the first met or failed and each other met,
failed, or incomplete. -/
def commonOk (w : UInt64) : Bool :=
  let c0 := boolDigit (w % 8)
  let c1 := needDigit (w / 8 % 8)
  let c2 := needDigit (w / 64 % 8)
  let c3 := needDigit (w / 512 % 8)
  let c4 := needDigit (w / 4096 % 8)
  let c5 := needDigit (w / 32768 % 8)
  let c6 := needDigit (w / 262144 % 8)
  let c7 := needDigit (w / 2097152 % 8)
  let c8 := needDigit (w / 16777216 % 8)
  let c9 := needDigit (w / 134217728 % 8)
  let c10 := needDigit (w / 1073741824 % 8)
  let c11 := needDigit (w / 8589934592 % 8)
  w < 68719476736 && c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9 && c10 && c11

def commonVerdict (w : UInt64) : UInt64 :=
  let j11 := join (w / 8589934592 % 8) 0
  let j10 := join (w / 1073741824 % 8) j11
  let j9 := join (w / 134217728 % 8) j10
  let j8 := join (w / 16777216 % 8) j9
  let j7 := join (w / 2097152 % 8) j8
  let j6 := join (w / 262144 % 8) j7
  let j5 := join (w / 32768 % 8) j6
  let j4 := join (w / 4096 % 8) j5
  let j3 := join (w / 512 % 8) j4
  let j2 := join (w / 64 % 8) j3
  let j1 := join (w / 8 % 8) j2
  join (w % 8) j1

/-- The words of `tower`'s findings: digits 5 and 7 from gates, the others from `need`. -/
def towerOk (w : UInt64) : Bool :=
  let c0 := needDigit (w % 8)
  let c1 := needDigit (w / 8 % 8)
  let c2 := needDigit (w / 64 % 8)
  let c3 := needDigit (w / 512 % 8)
  let c4 := needDigit (w / 4096 % 8)
  let c5 := gateDigit (w / 32768 % 8)
  let c6 := needDigit (w / 262144 % 8)
  let c7 := gateDigit (w / 2097152 % 8)
  w < 16777216 && c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7

/-- The words of `pilot`'s findings: digits 0 and 1 from `need`, digit 2 met or failed, and
digits 3 to 6 from gates. -/
def pilotOk (w : UInt64) : Bool :=
  let c0 := needDigit (w % 8)
  let c1 := needDigit (w / 8 % 8)
  let c2 := boolDigit (w / 64 % 8)
  let c3 := gateDigit (w / 512 % 8)
  let c4 := gateDigit (w / 4096 % 8)
  let c5 := gateDigit (w / 32768 % 8)
  let c6 := gateDigit (w / 262144 % 8)
  w < 2097152 && c0 && c1 && c2 && c3 && c4 && c5 && c6

/-- The words of the findings of the method `kind`: 1 tower, 2 pilot. -/
def methodOk (w kind : UInt64) : Bool :=
  let t := towerOk w
  let p := pilotOk w
  (kind == 1 && t) || (kind == 2 && p)

def methodVerdict (w : UInt64) : UInt64 :=
  let j7 := join (w / 2097152 % 8) 0
  let j6 := join (w / 262144 % 8) j7
  let j5 := join (w / 32768 % 8) j6
  let j4 := join (w / 4096 % 8) j5
  let j3 := join (w / 512 % 8) j4
  let j2 := join (w / 64 % 8) j3
  let j1 := join (w / 8 % 8) j2
  join (w % 8) j1

def joint (common method kind : UInt64) : UInt64 × UInt64 × UInt64 :=
  let m := (if commonOk common then 0 else 1) + 2 * ((if methodOk method kind then 0 else 1) +
    2 * (if kind == 1 || kind == 2 then 0 else 1))
  if m == 0 then
    let c := commonVerdict common
    let v := methodVerdict method
    let j1 := join v 0
    let j0 := join c j1
    (j0, c + 8 * v, 0)
  else (7, 0, m)

/-! The words of typed values. -/

def Ev.code : Ev → UInt64
  | .missing => 0
  | .yes => 1
  | .no => 2

def Finding.code : Finding → UInt64
  | .na => 0
  | .met => 1
  | .failed => 2
  | .incomplete => 3
  | .outside => 4

def Airspace.code : Airspace → UInt64
  | .missing => 0
  | .classB => 1
  | .classC => 2
  | .trsa => 3
  | .other => 4

def Maneuver.code : Maneuver → UInt64
  | .missing => 0
  | .straightIn => 1
  | .turningBase => 2
  | .willTurnBase => 3
  | .other => 4

def Service.code : Service → UInt64
  | .missing => 0
  | .basic => 1
  | .trsa => 2
  | .classC => 3
  | .classB => 4
  | .none => 5

def Separation.code : Separation → UInt64
  | .missing => 0
  | .visual => 1
  | .vertical => 2
  | .target => 3

def Method.code : Method → UInt64
  | .tower => 1
  | .pilot => 2

def bit (b : Bool) : UInt64 := if b then 1 else 0

def Event.code : Event → UInt64
  | .traffic p d t i => 1 + 16 * (bit p + 2 * bit d + 4 * bit t + 8 * bit i)
  | .sight => 2
  | .instruct => 3
  | .ack a c => 4 + 16 * (bit a + 2 * bit c)
  | .statement s u => 5 + 16 * (bit s + 2 * bit u)
  | .approve => 6

def Paths.code (p : Paths) : UInt64 := bit p.controller + 2 * bit p.pilot

def Exchange.code (x : Exchange) : UInt64 := UInt64.ofNat x.controller + 8 * UInt64.ofNat x.pilot

/-- A findings word. -/
def findingsWord (fs : List Finding) : UInt64 := fs.foldr (fun f w => f.code + 8 * w) 0

/-- The malformed mask of words with their largest valid values. -/
def maskOf (ws : List (UInt64 × UInt64)) : UInt64 := ws.foldr (fun p m => bad p.1 p.2 + 2 * m) 0

/-- The results of a call on the words of a typed row. -/
def results (fs : List Finding) : UInt64 × UInt64 × UInt64 :=
  ((verdictOf fs).code, findingsWord fs, 0)

def Visual.words (v : Visual) : List UInt64 :=
  [v.flightA, v.flightB, v.before.code, v.after.code, v.performance.code, v.wake.code,
    v.closure.code, v.routes.code, v.weather.code, v.position.code, v.sight.code,
    v.leaderSuper.code, v.airspace.code, v.rotorA.code, v.crossingA.code, v.rotorB.code,
    v.crossingB.code]

def Visual.call (v : Visual) : UInt64 × UInt64 × UInt64 :=
  visual v.flightA v.flightB v.before.code v.after.code v.performance.code v.wake.code
    v.closure.code v.routes.code v.weather.code v.position.code v.sight.code v.leaderSuper.code
    v.airspace.code v.rotorA.code v.crossingA.code v.rotorB.code v.crossingB.code

def Tower.words (t : Tower) : List UInt64 :=
  [t.communication.code, t.seesBoth.code, t.advisories.code, t.applies.code,
    t.instructions.code, t.successive.code, t.feasible.code, t.wakeRequired.code,
    t.adjacent.code, t.authorized.code]

def Tower.call (t : Tower) : UInt64 × UInt64 × UInt64 :=
  tower t.communication.code t.seesBoth.code t.advisories.code t.applies.code t.instructions.code
    t.successive.code t.feasible.code t.wakeRequired.code t.adjacent.code t.authorized.code

def Pilot.words (p : Pilot) : List UInt64 :=
  [p.communication.code, p.reachable.code, p.exchange.code, p.converging.code, p.informed.code,
    p.transfer.code, p.coordinated.code, p.mergeExpected.code, p.projected, p.instructions.code,
    p.merged.code, p.observed]

def Pilot.call (p : Pilot) : UInt64 × UInt64 × UInt64 :=
  pilot p.communication.code p.reachable.code p.exchange.code p.converging.code p.informed.code
    p.transfer.code p.coordinated.code p.mergeExpected.code p.projected p.instructions.code
    p.merged.code p.observed

def Wake.words (w : Wake) : List UInt64 := [w.required.code, w.provided.code]

def Wake.call (w : Wake) : UInt64 × UInt64 × UInt64 := wake w.required.code w.provided.code

def Advisory.words (r : Advisory) : List UInt64 :=
  [r.classD.code, r.separation, r.onA.code, r.onB.code, r.maneuverA.code, r.maneuverB.code,
    r.opposing.code, r.omitA.code, r.omitB.code, r.issuedA.code, r.issuedB.code,
    r.judgmentA.code, r.judgmentB.code, r.frequencyA.code, r.frequencyB.code, r.classA.code]

def Advisory.call (r : Advisory) : UInt64 × UInt64 × UInt64 :=
  advisory r.classD.code r.separation r.onA.code r.onB.code r.maneuverA.code r.maneuverB.code
    r.opposing.code r.omitA.code r.omitB.code r.issuedA.code r.issuedB.code r.judgmentA.code
    r.judgmentB.code r.frequencyA.code r.frequencyB.code r.classA.code

def Multiple.words (m : Multiple) : List UInt64 :=
  [m.informedA.code, m.informedB.code, m.touched.code, m.visualApplied.code,
    m.establishedA.code, m.establishedB.code, m.intersect.code, m.separatedUntilVisual.code,
    m.parallel.code, m.separation, m.orderIdentified.code, m.separatedUntilEstablished.code,
    m.sightReported.code, m.instructed.code]

def Multiple.call (m : Multiple) : UInt64 × UInt64 × UInt64 :=
  multiple m.informedA.code m.informedB.code m.touched.code m.visualApplied.code
    m.establishedA.code m.establishedB.code m.intersect.code m.separatedUntilVisual.code
    m.parallel.code m.separation m.orderIdentified.code m.separatedUntilEstablished.code
    m.sightReported.code m.instructed.code

def Overtake.words (o : Overtake) : List UInt64 :=
  [o.parallel.code, o.separation, o.adjacent.code, o.overtaking.code, o.towerVisual.code,
    o.inside.code, o.past.code, o.wakeRequired.code]

def Overtake.call (o : Overtake) : UInt64 × UInt64 × UInt64 :=
  overtake o.parallel.code o.separation o.adjacent.code o.overtaking.code o.towerVisual.code
    o.inside.code o.past.code o.wakeRequired.code

def Radar.words (r : Radar) : List UInt64 :=
  [r.service.code, r.method.code, r.visual.code, r.vertical, r.isr.code, r.resolved.code,
    r.identified.code, r.lateral, r.courseA.code, r.patternA.code, r.courseB.code,
    r.patternB.code, r.vfrRotor.code, r.otherRotor.code, r.advisoryDue.code,
    r.advisoryIssued.code, r.alertDue.code, r.alertIssued.code]

def Radar.call (r : Radar) : UInt64 × UInt64 × UInt64 :=
  radar r.service.code r.method.code r.visual.code r.vertical r.isr.code r.resolved.code
    r.identified.code r.lateral r.courseA.code r.patternA.code r.courseB.code r.patternB.code
    r.vfrRotor.code r.otherRotor.code r.advisoryDue.code r.advisoryIssued.code r.alertDue.code
    r.alertIssued.code

def Joint.words (j : Joint) : List UInt64 :=
  [findingsWord j.common, findingsWord j.findings, j.method.code]

def Joint.call (j : Joint) : UInt64 × UInt64 × UInt64 :=
  joint (findingsWord j.common) (findingsWord j.findings) j.method.code

/-- The results of `joint` on the words of a typed joint condition. -/
def Joint.results (j : Joint) : UInt64 × UInt64 × UInt64 :=
  (j.verdict.code, (verdictOf j.common).code + 8 * (verdictOf j.findings).code, 0)

def Exchange.call (x : Exchange) (e : Event) : UInt64 × UInt64 × UInt64 :=
  exchange x.code e.code

/-- The results of `exchange` on the words of a state and an event. -/
def Exchange.results (x : Exchange) (e : Event) : UInt64 × UInt64 × UInt64 :=
  ((x.step e).code, (x.step e).paths.code, 0)

end Demos.ATC.Terminal
