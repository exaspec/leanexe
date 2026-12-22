module

public import Demos.ATC.ApproachProof

@[expose] public section

/-! The arrival monitor on 64-bit words.  One call takes the key of the addressed visit, that
visit's state word, the key of the record, and five words that describe the record: the mode,
the act, and the masks of needs, says, and checks.  It returns the next state word, a reply
code, a word of failed tests, and a status word.

A key is five words: the airport, the physical strip, the aircraft, the local controller's
position, and the operation.  The state word holds 45 bits:

* bits 0 to 2, authority: clearance in force, go-around instructed or reported, approach over;
* bits 3 to 9, physical: threshold passed, landed, decelerated, exit blocked, occupied,
  incursion, exit or departure observed;
* bits 10 to 21, duties: re-evaluate, inform of misalignment, control after misalignment,
  turn-off, hold short, taxi before the transfer to ground control, taxi before entering an
  active runway, ground protection, local protection, readback, readback request,
  acknowledgment;
* bits 22 to 44, evidence: bit 22 + i is set when an observed record failed test i.

Every state word below 2^45 is well-formed, including combinations that no history produces,
and the call decodes it as flags.  The record words are these.

* mode: 0 a proposal, 1 an observation;
* act, 0 to 25 in the order of `Act`: clear, withhold, goAround, inform, verify, turnOff, taxi,
  request, change, require, protectGround, protectLocal, readback, acknowledge, intent,
  misaligned, aligned, threshold, touchdown, wrongSurface, decelerate, blocked, exit, left,
  transfer, noReply;
* needs, bits 0 to 8: shortened, runway change, not in sight, traffic information, turn-off,
  hold short, taxi before the transfer, taxi before entering an active runway, intersection;
* says, bits 0 to 9: runway first, the visit's runway named, shortened, change notice, not in
  sight, traffic information, hold short, identification, correct read back, entry onto the
  active runway in taxi directions;
* checks, bits 0 to 5: separated, anticipated, LUAW, wake, geometry, separated at the threshold.

The tests, numbered as `Test.index` numbers them: fresh 0, runway 1, runwayFirst 2, shortened 3,
change 4, unseen 5, traffic 6, alignment 7, separation 8, luaw 9, wake 10, geometry 11,
thresholdAuthority 12, threshold 13, authority 14, goAround 15, crossed 16, surface 17, hold 18,
ident 19, readback 20, exitDuties 21, transfer 22.  Bit i of the failure word is set when test i
of the record failed.  A test that does not concern the act never fails.  The status word holds
in bits 0 to 5: clearance in force, occupied, incursion, a duty outstanding, released, evidence.
It describes the state after the record: the next state for an observation, and the unchanged
state for a proposal.

Input is malformed when the state word is 2^45 or more, the mode above 1, the act above 25,
the needs word 512 or more, the says word 1024 or more, or the checks word 64 or more.

| Code | Meaning |
|---:|---|
| 0 | Malformed input. |
| 1 | Proposal: every test of the act is met. |
| 2 | Proposal: some test failed. |
| 3 | Observation recorded: every test was met. |
| 4 | Observation recorded although some test failed. |
| 5 | Record with another operation word. |
| 6 | Record with this visit's operation word and another airport, strip, aircraft, or controller. |

Codes 0, 1, 2, 5, and 6 return the state word as received.  Codes 0, 5, and 6 return a failure
word of 0, which states no test.  Codes 5 and 6 return the status word of the addressed visit's
state, and code 0 returns a status word of 0, which describes nothing since the input may not
decode.  Mask bits that the act's tests and transitions do not read are accepted and ignored,
as the specification gives every record a full judgment.

The theorems carry no premise on the host.  `series` describes the calls of a host that does the
following, and its history then describes the visit.

* It keeps one state word per visit key, 0 before the key's first call, including a new approach
  after a go-around and the visit after a runway change.  It passes that word with every call
  addressed to the key, one call at a time, and after every call, whatever the code, it stores
  the returned state word as the key's word.
* It passes the records in the order in which the events occurred, each event once, with its
  true act and unaltered judgments, and with mode 1 only for an event that occurred.  A record's
  key names the visit that it describes, and an operation word belongs to one airport, strip,
  aircraft, and controller.
* It meets the caller's obligations of `Demos/ATC/ApproachSpec.lean`.
* It treats code 0 as a record that was not recorded and resubmits a correct record before the
  next one, since the history of the theorems omits malformed calls.  It treats code 6 as a
  broken binding of an operation word, which needs reconciliation.

`final_filter` and `interleaved` show that a host may pass each visit's word every record of the
interleaved stream or only the records of that visit.  Only the first way returns code 6. -/

namespace Demos.ATC.Approach

/-! Encodings. -/

def bit (b : Bool) (w : UInt64) : UInt64 := if b then w else 0

/-- `1` when `b` holds and `0` otherwise. -/
def bitOf (b : Bool) : UInt64 := if b then 1 else 0

/-- Bit `k` of the word `w`. -/
def bitAt (w k : UInt64) : UInt64 := (w >>> k) &&& 1

def grp12 (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ : Bool) : UInt64 :=
  bit b₀ 1 + bit b₁ 2 + bit b₂ 4 + bit b₃ 8 + bit b₄ 16 + bit b₅ 32 + bit b₆ 64 + bit b₇ 128 +
    bit b₈ 256 + bit b₉ 512 + bit b₁₀ 1024 + bit b₁₁ 2048

def grp11 (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ : Bool) : UInt64 :=
  bit b₀ 1 + bit b₁ 2 + bit b₂ 4 + bit b₃ 8 + bit b₄ 16 + bit b₅ 32 + bit b₆ 64 + bit b₇ 128 +
    bit b₈ 256 + bit b₉ 512 + bit b₁₀ 1024

@[inline] def Authority.word (a : Authority) : UInt64 :=
  bit a.cleared 1 + bit a.goAround 2 + bit a.spent 4

def authorityOf (x : UInt64) : Authority := ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0⟩

@[inline] def Physical.word (p : Physical) : UInt64 :=
  bit p.crossed 1 + bit p.landed 2 + bit p.rolled 4 + bit p.blocked 8 + bit p.occupied 16 +
    bit p.incursion 32 + bit p.ended 64

def physicalOf (x : UInt64) : Physical :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0,
    x &&& 64 != 0⟩

@[inline] def Duties.word (d : Duties) : UInt64 :=
  grp12 d.reevaluate d.inform d.control d.turn d.hold d.taxi d.enter d.ground d.tower d.readback
    d.request d.ack

def dutiesOf (x : UInt64) : Duties :=
  ⟨bitAt x 0 == 1, bitAt x 1 == 1, bitAt x 2 == 1, bitAt x 3 == 1, bitAt x 4 == 1, bitAt x 5 == 1,
    bitAt x 6 == 1, bitAt x 7 == 1, bitAt x 8 == 1, bitAt x 9 == 1, bitAt x 10 == 1,
    bitAt x 11 == 1⟩

/-- Tests 0 to 11. -/
def Tests.lo (e : Tests) : UInt64 :=
  grp12 e.fresh e.runway e.runwayFirst e.shortened e.change e.unseen e.traffic e.alignment
    e.separation e.luaw e.wake e.geometry

/-- Tests 12 to 22. -/
def Tests.hi (e : Tests) : UInt64 :=
  grp11 e.thresholdAuthority e.threshold e.authority e.goAround e.crossed e.surface e.hold e.ident
    e.readback e.exitDuties e.transfer

/-- One bit for each test, test `i` in bit `i`. -/
@[inline] def Tests.word (e : Tests) : UInt64 := e.lo + 4096 * e.hi

def testsOf (lo hi : UInt64) : Tests :=
  ⟨bitAt lo 0 == 1, bitAt lo 1 == 1, bitAt lo 2 == 1, bitAt lo 3 == 1, bitAt lo 4 == 1,
    bitAt lo 5 == 1, bitAt lo 6 == 1, bitAt lo 7 == 1, bitAt lo 8 == 1, bitAt lo 9 == 1,
    bitAt lo 10 == 1, bitAt lo 11 == 1, bitAt hi 0 == 1, bitAt hi 1 == 1, bitAt hi 2 == 1,
    bitAt hi 3 == 1, bitAt hi 4 == 1, bitAt hi 5 == 1, bitAt hi 6 == 1, bitAt hi 7 == 1,
    bitAt hi 8 == 1, bitAt hi 9 == 1, bitAt hi 10 == 1⟩

def Tests.not (f : Tests) : Tests :=
  ⟨!f.fresh, !f.runway, !f.runwayFirst, !f.shortened, !f.change, !f.unseen, !f.traffic,
    !f.alignment, !f.separation, !f.luaw, !f.wake, !f.geometry, !f.thresholdAuthority, !f.threshold,
    !f.authority, !f.goAround, !f.crossed, !f.surface, !f.hold, !f.ident, !f.readback,
    !f.exitDuties, !f.transfer⟩

/-- The tests that the findings `f` failed. -/
def failedWord (f : Tests) : UInt64 := f.not.word

def Needs.word (n : Needs) : UInt64 :=
  bit n.shortened 1 + bit n.change 2 + bit n.unseen 4 + bit n.traffic 8 + bit n.turn 16 +
    bit n.hold 32 + bit n.taxi 64 + bit n.enter 128 + bit n.intersection 256

def needsOf (x : UInt64) : Needs :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0,
    x &&& 64 != 0, x &&& 128 != 0, x &&& 256 != 0⟩

def Says.word (s : Says) : UInt64 :=
  bit s.runwayFirst 1 + bit s.runway 2 + bit s.shortened 4 + bit s.change 8 + bit s.unseen 16 +
    bit s.traffic 32 + bit s.hold 64 + bit s.ident 128 + bit s.correct 256 + bit s.enter 512

def saysOf (x : UInt64) : Says :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0,
    x &&& 64 != 0, x &&& 128 != 0, x &&& 256 != 0, x &&& 512 != 0⟩

def Checks.word (c : Checks) : UInt64 :=
  bit c.separated 1 + bit c.anticipated 2 + bit c.luaw 4 + bit c.wake 8 + bit c.geometry 16 +
    bit c.threshold 32

def checksOf (x : UInt64) : Checks :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0⟩

@[inline] def Status.word (s : Status) : UInt64 :=
  bit s.cleared 1 + bit s.occupied 2 + bit s.incursion 4 + bit s.duty 8 + bit s.released 16 +
    bit s.evidence 32

def statusOf (x : UInt64) : Status :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0⟩

/-- Five fields in the bits of the state word. -/
def combine (a p d lo hi : UInt64) : UInt64 :=
  a + 8 * p + 1024 * d + 4194304 * lo + 17179869184 * hi

def pack (s : Flags) : UInt64 :=
  combine s.authority.word s.physical.word s.duties.word s.evidence.lo s.evidence.hi

def unpack (x : UInt64) : Flags :=
  ⟨authorityOf (x % 8), physicalOf (x / 8 % 128), dutiesOf (x / 1024 % 4096),
    testsOf (x / 4194304 % 4096) (x / 17179869184 % 2048)⟩

def Act.code : Act → UInt64
  | .clear => 0 | .withhold => 1 | .goAround => 2 | .inform => 3 | .verify => 4 | .turnOff => 5
  | .taxi => 6 | .request => 7 | .change => 8 | .require => 9 | .protectGround => 10
  | .protectLocal => 11 | .readback => 12 | .acknowledge => 13 | .intent => 14 | .misaligned => 15
  | .aligned => 16 | .threshold => 17 | .touchdown => 18 | .wrongSurface => 19 | .decelerate => 20
  | .blocked => 21 | .exit => 22 | .left => 23 | .transfer => 24 | .noReply => 25

def actOf (w : UInt64) : Act :=
  if w = 0 then .clear else if w = 1 then .withhold else if w = 2 then .goAround else
  if w = 3 then .inform else if w = 4 then .verify else if w = 5 then .turnOff else
  if w = 6 then .taxi else if w = 7 then .request else if w = 8 then .change else
  if w = 9 then .require else if w = 10 then .protectGround else if w = 11 then .protectLocal else
  if w = 12 then .readback else if w = 13 then .acknowledge else if w = 14 then .intent else
  if w = 15 then .misaligned else if w = 16 then .aligned else if w = 17 then .threshold else
  if w = 18 then .touchdown else if w = 19 then .wrongSurface else if w = 20 then .decelerate else
  if w = 21 then .blocked else if w = 22 then .exit else if w = 23 then .left else
  if w = 24 then .transfer else .noReply

def Test.index : Test → UInt64
  | .fresh => 0 | .runway => 1 | .runwayFirst => 2 | .shortened => 3 | .change => 4 | .unseen => 5
  | .traffic => 6 | .alignment => 7 | .separation => 8 | .luaw => 9 | .wake => 10 | .geometry => 11
  | .thresholdAuthority => 12 | .threshold => 13 | .authority => 14 | .goAround => 15
  | .crossed => 16 | .surface => 17 | .hold => 18 | .ident => 19 | .readback => 20
  | .exitDuties => 21 | .transfer => 22

/-- The words of a visit: airport, physical strip, aircraft, local controller, and operation. -/
structure Key where
  airport : UInt64
  strip : UInt64
  aircraft : UInt64
  controller : UInt64
  operation : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The visit that a key names. -/
def Key.visit (k : Key) : Visit :=
  ⟨⟨⟨k.airport.toNat⟩, ⟨k.strip.toNat⟩⟩, ⟨k.aircraft.toNat⟩, ⟨k.controller.toNat⟩,
    ⟨k.operation.toNat⟩⟩

def Key.same (a b : Key) : Bool :=
  a.airport == b.airport && a.strip == b.strip && a.aircraft == b.aircraft &&
    a.controller == b.controller && a.operation == b.operation

/-- The results of one call: the state word, the code, the failure word, and the status word. -/
structure Out where
  state : UInt64
  code : UInt64
  failed : UInt64
  status : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- One call.  See the module documentation for the words. -/
def approach (visit : Key) (state : UInt64) (record : Key) (mode act needs says checks : UInt64) :
    Out :=
  if state < 35184372088832 && mode ≤ 1 && act ≤ 25 && needs < 512 && says < 1024 &&
      checks < 64 then
    if Key.same record visit then
      let s := unpack state
      let a := actOf act
      let j : Judgment := ⟨needsOf needs, saysOf says, checksOf checks⟩
      let f := assess s a j
      if mode = 1 then
        let s' := next s a j f
        ⟨pack s', if f.ok then 3 else 4, failedWord f, s'.status.word⟩
      else ⟨state, if f.ok then 1 else 2, failedWord f, s.status.word⟩
    else ⟨state, if record.operation = visit.operation then 6 else 5, 0,
      (unpack state).status.word⟩
  else ⟨state, 0, 0, 0⟩

/-! Round trips and bits. -/

theorem bitOf_beq (b : Bool) : (bitOf b == 1) = b := by
  cases b <;> rfl

/-- The word `w` holds 12 flags in bits 0 to 11. -/
def Bits12 (w : UInt64) (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ : Bool) : Prop :=
  w < 4096 ∧ bitAt w 0 = bitOf b₀ ∧ bitAt w 1 = bitOf b₁ ∧ bitAt w 2 = bitOf b₂ ∧
    bitAt w 3 = bitOf b₃ ∧ bitAt w 4 = bitOf b₄ ∧ bitAt w 5 = bitOf b₅ ∧ bitAt w 6 = bitOf b₆ ∧
    bitAt w 7 = bitOf b₇ ∧ bitAt w 8 = bitOf b₈ ∧ bitAt w 9 = bitOf b₉ ∧ bitAt w 10 = bitOf b₁₀ ∧
    bitAt w 11 = bitOf b₁₁

instance (w : UInt64) (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ : Bool) :
    Decidable (Bits12 w b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁) := by
  unfold Bits12; infer_instance

theorem grp12_bits : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ : Bool,
    Bits12 (grp12 b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁) b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ := by
  decide +kernel

/-- The word `w` holds 11 flags in bits 0 to 10. -/
def Bits11 (w : UInt64) (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ : Bool) : Prop :=
  w < 2048 ∧ bitAt w 0 = bitOf b₀ ∧ bitAt w 1 = bitOf b₁ ∧ bitAt w 2 = bitOf b₂ ∧
    bitAt w 3 = bitOf b₃ ∧ bitAt w 4 = bitOf b₄ ∧ bitAt w 5 = bitOf b₅ ∧ bitAt w 6 = bitOf b₆ ∧
    bitAt w 7 = bitOf b₇ ∧ bitAt w 8 = bitOf b₈ ∧ bitAt w 9 = bitOf b₉ ∧ bitAt w 10 = bitOf b₁₀

instance (w : UInt64) (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ : Bool) :
    Decidable (Bits11 w b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀) := by
  unfold Bits11; infer_instance

theorem grp11_bits : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ : Bool,
    Bits11 (grp11 b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀) b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ := by
  decide +kernel

theorem Tests.lo_bits (e : Tests) :
    Bits12 e.lo e.fresh e.runway e.runwayFirst e.shortened e.change e.unseen e.traffic e.alignment
      e.separation e.luaw e.wake e.geometry :=
  grp12_bits _ _ _ _ _ _ _ _ _ _ _ _

theorem Tests.hi_bits (e : Tests) :
    Bits11 e.hi e.thresholdAuthority e.threshold e.authority e.goAround e.crossed e.surface e.hold
      e.ident e.readback e.exitDuties e.transfer :=
  grp11_bits _ _ _ _ _ _ _ _ _ _ _

theorem split_bits (lo hi : UInt64) (hlo : lo < 4096) (hhi : hi < 2048) :
    bitAt (lo + 4096 * hi) 0 = bitAt lo 0 ∧ bitAt (lo + 4096 * hi) 1 = bitAt lo 1 ∧
      bitAt (lo + 4096 * hi) 2 = bitAt lo 2 ∧ bitAt (lo + 4096 * hi) 3 = bitAt lo 3 ∧
      bitAt (lo + 4096 * hi) 4 = bitAt lo 4 ∧ bitAt (lo + 4096 * hi) 5 = bitAt lo 5 ∧
      bitAt (lo + 4096 * hi) 6 = bitAt lo 6 ∧ bitAt (lo + 4096 * hi) 7 = bitAt lo 7 ∧
      bitAt (lo + 4096 * hi) 8 = bitAt lo 8 ∧ bitAt (lo + 4096 * hi) 9 = bitAt lo 9 ∧
      bitAt (lo + 4096 * hi) 10 = bitAt lo 10 ∧ bitAt (lo + 4096 * hi) 11 = bitAt lo 11 ∧
      bitAt (lo + 4096 * hi) 12 = bitAt hi 0 ∧ bitAt (lo + 4096 * hi) 13 = bitAt hi 1 ∧
      bitAt (lo + 4096 * hi) 14 = bitAt hi 2 ∧ bitAt (lo + 4096 * hi) 15 = bitAt hi 3 ∧
      bitAt (lo + 4096 * hi) 16 = bitAt hi 4 ∧ bitAt (lo + 4096 * hi) 17 = bitAt hi 5 ∧
      bitAt (lo + 4096 * hi) 18 = bitAt hi 6 ∧ bitAt (lo + 4096 * hi) 19 = bitAt hi 7 ∧
      bitAt (lo + 4096 * hi) 20 = bitAt hi 8 ∧ bitAt (lo + 4096 * hi) 21 = bitAt hi 9 ∧
      bitAt (lo + 4096 * hi) 22 = bitAt hi 10 := by
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat] at hlo hhi
  simp only [bitAt, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight,
    UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    omega

theorem Tests.word_bit (e : Tests) (t : Test) : bitAt e.word t.index = bitOf (e.get t) := by
  obtain ⟨_, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := e.lo_bits
  obtain ⟨_, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := e.hi_bits
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22⟩ :=
    split_bits e.lo e.hi e.lo_bits.1 e.hi_bits.1
  cases t
  · rw [Tests.word, Test.index, Tests.get, s0, a0]
  · rw [Tests.word, Test.index, Tests.get, s1, a1]
  · rw [Tests.word, Test.index, Tests.get, s2, a2]
  · rw [Tests.word, Test.index, Tests.get, s3, a3]
  · rw [Tests.word, Test.index, Tests.get, s4, a4]
  · rw [Tests.word, Test.index, Tests.get, s5, a5]
  · rw [Tests.word, Test.index, Tests.get, s6, a6]
  · rw [Tests.word, Test.index, Tests.get, s7, a7]
  · rw [Tests.word, Test.index, Tests.get, s8, a8]
  · rw [Tests.word, Test.index, Tests.get, s9, a9]
  · rw [Tests.word, Test.index, Tests.get, s10, a10]
  · rw [Tests.word, Test.index, Tests.get, s11, a11]
  · rw [Tests.word, Test.index, Tests.get, s12, c0]
  · rw [Tests.word, Test.index, Tests.get, s13, c1]
  · rw [Tests.word, Test.index, Tests.get, s14, c2]
  · rw [Tests.word, Test.index, Tests.get, s15, c3]
  · rw [Tests.word, Test.index, Tests.get, s16, c4]
  · rw [Tests.word, Test.index, Tests.get, s17, c5]
  · rw [Tests.word, Test.index, Tests.get, s18, c6]
  · rw [Tests.word, Test.index, Tests.get, s19, c7]
  · rw [Tests.word, Test.index, Tests.get, s20, c8]
  · rw [Tests.word, Test.index, Tests.get, s21, c9]
  · rw [Tests.word, Test.index, Tests.get, s22, c10]

theorem Tests.word_lt (e : Tests) : e.word < 8388608 := by
  have l := e.lo_bits.1
  have u := e.hi_bits.1
  simp only [Tests.word]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at l u ⊢
  omega

theorem Tests.not_get (f : Tests) (t : Test) : f.not.get t = !f.get t := by
  cases t <;> rfl

/-- Bit `t.index` of the failure word is set exactly when the findings fail test `t`. -/
theorem failed_bit (f : Tests) (t : Test) : bitAt (failedWord f) t.index = bitOf (!f.get t) := by
  rw [failedWord, Tests.word_bit, Tests.not_get]

theorem failed_lt (f : Tests) : failedWord f < 8388608 := Tests.word_lt _

theorem duties_word (d : Duties) : dutiesOf d.word = d ∧ d.word < 4096 := by
  obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁⟩ := d
  obtain ⟨lt, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ :=
    grp12_bits b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁
  exact ⟨by simp only [dutiesOf, Duties.word, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
    bitOf_beq], lt⟩

theorem tests_word (e : Tests) : testsOf e.lo e.hi = e ∧ e.lo < 4096 ∧ e.hi < 2048 := by
  obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄, b₁₅, b₁₆, b₁₇, b₁₈, b₁₉,
    b₂₀, b₂₁, b₂₂⟩ := e
  obtain ⟨l, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
    grp12_bits b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁
  obtain ⟨u, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    grp11_bits b₁₂ b₁₃ b₁₄ b₁₅ b₁₆ b₁₇ b₁₈ b₁₉ b₂₀ b₂₁ b₂₂
  exact ⟨by simp only [testsOf, Tests.lo, Tests.hi, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    a11, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, bitOf_beq], l, u⟩

theorem authority_word (a : Authority) : authorityOf a.word = a ∧ a.word < 8 := by
  have all : ∀ x y z : Bool,
      authorityOf (Authority.word ⟨x, y, z⟩) = ⟨x, y, z⟩ ∧ (Authority.word ⟨x, y, z⟩) < 8 := by
    decide +kernel
  exact all _ _ _

theorem physical_word (p : Physical) : physicalOf p.word = p ∧ p.word < 128 := by
  have all : ∀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool,
      let q : Physical := ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩
      physicalOf q.word = q ∧ q.word < 128 := by
    decide +kernel
  exact all _ _ _ _ _ _ _

theorem needs_word (n : Needs) : needsOf n.word = n ∧ n.word < 512 := by
  have all : ∀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : Bool,
      let m : Needs := ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩
      needsOf m.word = m ∧ m.word < 512 := by
    decide +kernel
  exact all _ _ _ _ _ _ _ _ _

theorem says_word (s : Says) : saysOf s.word = s ∧ s.word < 1024 := by
  have all : ∀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ : Bool,
      let t : Says := ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩
      saysOf t.word = t ∧ t.word < 1024 := by
    decide +kernel
  exact all _ _ _ _ _ _ _ _ _ _

theorem checks_word (c : Checks) : checksOf c.word = c ∧ c.word < 64 := by
  have all : ∀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool,
      let d : Checks := ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩
      checksOf d.word = d ∧ d.word < 64 := by
    decide +kernel
  exact all _ _ _ _ _ _

theorem status_word (s : Status) : statusOf s.word = s ∧ s.word < 64 := by
  have all : ∀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool,
      let t : Status := ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩
      statusOf t.word = t ∧ t.word < 64 := by
    decide +kernel
  exact all _ _ _ _ _ _

/-- A decoder and an encoder that agree on every word below a bound agree on each such word. -/
theorem word_of_small {α : Type} {x bound : UInt64} {dec : UInt64 → α} {enc : α → UInt64}
    (all : ∀ n < bound.toNat, enc (dec (UInt64.ofNat n)) = UInt64.ofNat n) (small : x < bound) :
    enc (dec x) = x := by
  have eq := all x.toNat (by simpa [UInt64.lt_iff_toNat_lt] using small)
  rwa [UInt64.ofNat_toNat] at eq

theorem needsOf_word {x : UInt64} (small : x < 512) : (needsOf x).word = x :=
  word_of_small (by decide +kernel) small

theorem saysOf_word {x : UInt64} (small : x < 1024) : (saysOf x).word = x :=
  word_of_small (by decide +kernel) small

theorem checksOf_word {x : UInt64} (small : x < 64) : (checksOf x).word = x :=
  word_of_small (by decide +kernel) small

/-- The five fields of the state word, each below its bound, read back from the word. -/
theorem combine_parts (a p d lo hi : UInt64) (ha : a < 8) (hp : p < 128) (hd : d < 4096)
    (hlo : lo < 4096) (hhi : hi < 2048) :
    combine a p d lo hi % 8 = a ∧ combine a p d lo hi / 8 % 128 = p ∧
      combine a p d lo hi / 1024 % 4096 = d ∧ combine a p d lo hi / 4194304 % 4096 = lo ∧
      combine a p d lo hi / 17179869184 % 2048 = hi ∧ combine a p d lo hi < 35184372088832 := by
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat] at ha hp hd hlo hhi
  simp only [combine, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
    UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega

/-- The state word of any flags decodes to them and lies below 2^45. -/
theorem pack_spec (s : Flags) : unpack (pack s) = s ∧ pack s < 35184372088832 := by
  obtain ⟨ra, la⟩ := authority_word s.authority
  obtain ⟨rp, lp⟩ := physical_word s.physical
  obtain ⟨rd, ld⟩ := duties_word s.duties
  obtain ⟨re, ll, lh⟩ := tests_word s.evidence
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := combine_parts _ _ _ _ _ la lp ld ll lh
  refine ⟨?_, p₆⟩
  simp only [unpack, pack, p₁, p₂, p₃, p₄, p₅, ra, rp, rd, re]

theorem actOf_code (a : Act) : actOf a.code = a := by
  cases a <;> rfl

theorem code_le (a : Act) : a.code ≤ 25 := by
  cases a <;> decide

theorem code_actOf {w : UInt64} (small : w ≤ 25) : (actOf w).code = w := by
  have all : ∀ n < 26, (actOf (UInt64.ofNat n)).code = UInt64.ofNat n := by decide +kernel
  have eq := all w.toNat (by rw [UInt64.le_iff_toNat_le] at small; simp at small; omega)
  rwa [UInt64.ofNat_toNat] at eq

theorem Key.same_iff (a b : Key) : Key.same a b = true ↔ a = b := by
  obtain ⟨v, w, x, y, z⟩ := a
  obtain ⟨v', w', x', y', z'⟩ := b
  simp [Key.same, and_assoc]

theorem Key.visit_inj {a b : Key} : a.visit = b.visit ↔ a = b := by
  obtain ⟨v, w, x, y, z⟩ := a
  obtain ⟨v', w', x', y', z'⟩ := b
  simp [Key.visit, UInt64.toNat_inj, and_assoc]

theorem bitOf_eq_one (b : Bool) : bitOf b = 1 ↔ b = true := by
  cases b <;> decide

/-- Every state word below 2^45 is the word of the flags that it decodes to. -/
theorem authorityOf_word {x : UInt64} (small : x < 8) : (authorityOf x).word = x :=
  word_of_small (by decide +kernel) small

theorem physicalOf_word {x : UInt64} (small : x < 128) : (physicalOf x).word = x :=
  word_of_small (by decide +kernel) small

set_option maxRecDepth 100000 in
theorem dutiesOf_word {x : UInt64} (small : x < 4096) : (dutiesOf x).word = x :=
  word_of_small (by decide +kernel) small

set_option maxRecDepth 100000 in
theorem testsOf_lo {lo hi : UInt64} (small : lo < 4096) : (testsOf lo hi).lo = lo := by
  show (testsOf lo 0).lo = lo
  exact word_of_small (dec := fun x => testsOf x 0) (enc := Tests.lo) (by decide +kernel) small

set_option maxRecDepth 100000 in
theorem testsOf_hi {lo hi : UInt64} (small : hi < 2048) : (testsOf lo hi).hi = hi := by
  show (testsOf 0 hi).hi = hi
  exact word_of_small (dec := fun x => testsOf 0 x) (enc := Tests.hi) (by decide +kernel) small

theorem pack_unpack {x : UInt64} (small : x < 35184372088832) : pack (unpack x) = x := by
  have mod8 : x % 8 < 8 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega
  have mod128 : x / 8 % 128 < 128 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega
  have mod4096 : x / 1024 % 4096 < 4096 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega
  have lo : x / 4194304 % 4096 < 4096 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega
  have hi : x / 17179869184 % 2048 < 2048 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega
  simp only [pack, unpack, authorityOf_word mod8, physicalOf_word mod128, dutiesOf_word mod4096,
    testsOf_lo lo, testsOf_hi hi]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat] at small
  simp only [combine, ← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
    UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem statusOf_word {x : UInt64} (small : x < 64) : (statusOf x).word = x :=
  word_of_small (by decide +kernel) small

theorem bitAt_zero (k : UInt64) : bitAt 0 k = 0 := by
  simp [bitAt]

theorem failedWord_eq_zero (f : Tests) : failedWord f = 0 ↔ f.ok = true := by
  rw [Tests.ok_iff]
  constructor
  · intro zero t
    have bit := failed_bit f t
    rw [zero, bitAt_zero] at bit
    cases e : f.get t
    · simp [e, bitOf] at bit
    · rfl
  · intro all
    obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄, b₁₅, b₁₆, b₁₇, b₁₈,
    b₁₉, b₂₀, b₂₁, b₂₂⟩ := f
    have e0 : b₀ = true := all .fresh
    have e1 : b₁ = true := all .runway
    have e2 : b₂ = true := all .runwayFirst
    have e3 : b₃ = true := all .shortened
    have e4 : b₄ = true := all .change
    have e5 : b₅ = true := all .unseen
    have e6 : b₆ = true := all .traffic
    have e7 : b₇ = true := all .alignment
    have e8 : b₈ = true := all .separation
    have e9 : b₉ = true := all .luaw
    have e10 : b₁₀ = true := all .wake
    have e11 : b₁₁ = true := all .geometry
    have e12 : b₁₂ = true := all .thresholdAuthority
    have e13 : b₁₃ = true := all .threshold
    have e14 : b₁₄ = true := all .authority
    have e15 : b₁₅ = true := all .goAround
    have e16 : b₁₆ = true := all .crossed
    have e17 : b₁₇ = true := all .surface
    have e18 : b₁₈ = true := all .hold
    have e19 : b₁₉ = true := all .ident
    have e20 : b₂₀ = true := all .readback
    have e21 : b₂₁ = true := all .exitDuties
    have e22 : b₂₂ = true := all .transfer
    subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22
    decide

/-- A test that does not concern the act is met, whatever the flags. -/
theorem assess_inapplicable (s : Flags) (j : Judgment) {a : Act} {t : Test}
    (no : ¬ Applies a t) : (assess s a j).get t = true := by
  cases a <;> cases t <;> simp_all [Applies, assess, Tests.get, Act.replies]

/-! Every result for every word. -/

/-- The words that the call accepts: a state word below 2^45, a mode of 0 or 1, an act of 0 to 25,
needs below 512, says below 1024, and checks below 64. -/
def WellFormed (state mode act needs says checks : UInt64) : Prop :=
  state < 35184372088832 ∧ mode ≤ 1 ∧ act ≤ 25 ∧ needs < 512 ∧ says < 1024 ∧ checks < 64

theorem approach_malformed (visit record : Key) {state mode act needs says checks : UInt64}
    (bad : ¬ WellFormed state mode act needs says checks) :
    approach visit state record mode act needs says checks = ⟨state, 0, 0, 0⟩ := by
  unfold WellFormed at bad
  have off : (decide (state < 35184372088832) && decide (mode ≤ 1) && decide (act ≤ 25) &&
      decide (needs < 512) && decide (says < 1024) && decide (checks < 64)) = false := by
    simpa [and_assoc] using bad
  simp [approach, off]

theorem approach_other (visit record : Key) {state mode act needs says checks : UInt64}
    (ok : WellFormed state mode act needs says checks) (other : record ≠ visit) :
    approach visit state record mode act needs says checks =
      ⟨state, if record.operation = visit.operation then 6 else 5, 0,
        (unpack state).status.word⟩ := by
  obtain ⟨s, m, a, n, y, c⟩ := ok
  have diff : Key.same record visit = false := by
    cases h : Key.same record visit
    · rfl
    · exact absurd ((Key.same_iff _ _).mp h) other
  simp [approach, s, m, a, n, y, c, diff]

/-- A well-formed call addressed to the visit runs the typed monitor on the decoded flags,
whatever the state word, including words of flags that no history produces. -/
theorem approach_addressed (visit : Key) {state mode act needs says checks : UInt64}
    (ok : WellFormed state mode act needs says checks) :
    approach visit state visit mode act needs says checks =
      let s := unpack state
      let a := actOf act
      let j : Judgment := ⟨needsOf needs, saysOf says, checksOf checks⟩
      let f := assess s a j
      if mode = 1 then
        ⟨pack (next s a j f), if f.ok then 3 else 4, failedWord f, (next s a j f).status.word⟩
      else ⟨state, if f.ok then 1 else 2, failedWord f, s.status.word⟩ := by
  obtain ⟨s, m, a, n, y, c⟩ := ok
  have same : Key.same visit visit = true := (Key.same_iff _ _).mpr rfl
  simp only [approach, s, m, a, n, y, c, same, decide_true, Bool.and_self, ite_true]

/-- On every word tuple the code is at most 6, the failure word is below 2^23, the status word
is below 64, and the code is 0 exactly for malformed words. -/
theorem approach_bounds (visit : Key) (state : UInt64) (record : Key)
    (mode act needs says checks : UInt64) :
    let out := approach visit state record mode act needs says checks
    out.code ≤ 6 ∧ out.failed < 8388608 ∧ out.status < 64 ∧
      (out.code = 0 ↔ ¬ WellFormed state mode act needs says checks) := by
  intro out
  by_cases ok : WellFormed state mode act needs says checks
  · by_cases same : record = visit
    · subst same
      have eq := approach_addressed record ok
      simp only [out, eq]
      by_cases m1 : mode = 1
      · subst m1
        simp only [ite_true]
        refine ⟨?_, failed_lt _, (status_word _).2, ?_⟩ <;>
          cases (assess (unpack state) (actOf act)
            ⟨needsOf needs, saysOf says, checksOf checks⟩).ok <;> simp [ok]
      · simp only [m1, ite_false]
        refine ⟨?_, failed_lt _, (status_word _).2, ?_⟩ <;>
          cases (assess (unpack state) (actOf act)
            ⟨needsOf needs, saysOf says, checksOf checks⟩).ok <;> simp [ok]
    · simp only [out, approach_other visit record ok same]
      refine ⟨?_, by decide, (status_word _).2, ?_⟩ <;> split <;> simp [ok]
  · simp only [out, approach_malformed visit record ok]
    exact ⟨by decide, by decide, by decide, by simp [ok]⟩

/-- Properties of every well-formed call addressed to the visit, including state words that no
history produces: the state word stays below 2^45, the code is odd exactly when the failure word
is 0, a test that does not concern the act never sets its failure bit, a proposal returns the
state word, and an observation keeps every evidence bit and adds the failed tests. -/
theorem approach_invariants (visit : Key) {state mode act needs says checks : UInt64}
    (ok : WellFormed state mode act needs says checks) :
    let out := approach visit state visit mode act needs says checks
    out.state < 35184372088832 ∧ (out.code = 1 ∨ out.code = 3 ↔ out.failed = 0) ∧
      (∀ t, ¬ Applies (actOf act) t → bitAt out.failed t.index = 0) ∧
      (mode = 0 → out.state = state) ∧
      (mode = 1 → ∀ t, (unpack out.state).evidence.get t =
        ((unpack state).evidence.get t || bitAt out.failed t.index == 1)) := by
  intro out
  have eq := approach_addressed visit ok
  have inapp : ∀ t, ¬ Applies (actOf act) t → bitAt (failedWord (assess (unpack state) (actOf act)
      ⟨needsOf needs, saysOf says, checksOf checks⟩)) t.index = 0 := fun t no => by
    rw [failed_bit, assess_inapplicable _ _ no]
    rfl
  have zero := failedWord_eq_zero
    (assess (unpack state) (actOf act) ⟨needsOf needs, saysOf says, checksOf checks⟩)
  by_cases m1 : mode = 1
  · subst m1
    simp only [out, eq, ite_true]
    refine ⟨(pack_spec _).2, ?_, inapp, fun h => absurd h (by decide), fun _ t => ?_⟩
    · cases e : (assess (unpack state) (actOf act)
        ⟨needsOf needs, saysOf says, checksOf checks⟩).ok <;> simp_all
    · rw [(pack_spec _).1, failed_bit]
      simp only [next, Tests.record_get]
      cases (assess (unpack state) (actOf act)
        ⟨needsOf needs, saysOf says, checksOf checks⟩).get t <;> rfl
  · simp only [out, eq, m1, ite_false]
    refine ⟨ok.1, ?_, inapp, by simp, by simp⟩
    cases e : (assess (unpack state) (actOf act)
      ⟨needsOf needs, saysOf says, checksOf checks⟩).ok <;> simp_all

/-! A series of calls for one addressed visit. -/

/-- The words of one call after the addressed visit's key and state: the record's key, mode,
act, and masks. -/
structure Call where
  key : Key
  mode : UInt64
  act : UInt64
  needs : UInt64
  says : UInt64
  checks : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The record that a call's words describe, when the mode, act, and masks are valid. -/
def Call.record? (c : Call) : Option Record :=
  if c.mode ≤ 1 ∧ c.act ≤ 25 ∧ c.needs < 512 ∧ c.says < 1024 ∧ c.checks < 64 then
    some ⟨c.key.visit, if c.mode = 1 then .observe else .propose, actOf c.act,
      ⟨needsOf c.needs, saysOf c.says, checksOf c.checks⟩⟩
  else none

/-- The records of the calls with valid words, in order. -/
def history (cs : List Call) : List Record := cs.filterMap Call.record?

def answer (k : Key) (state : UInt64) (c : Call) : Out :=
  approach k state c.key c.mode c.act c.needs c.says c.checks

/-- The state word after the calls, from the state word 0. -/
def final (k : Key) (cs : List Call) : UInt64 := cs.foldl (fun s c => (answer k s c).state) 0

def outputsFrom (k : Key) : UInt64 → List Call → List Out
  | _, [] => []
  | s, c :: cs => answer k s c :: outputsFrom k (answer k s c).state cs

/-- The results of each call, from the state word 0. -/
def outputs (k : Key) (cs : List Call) : List Out := outputsFrom k 0 cs

/-- What the reply of one call means after the history `h` of the earlier calls' records, in the
terms of the specification.  `series` states the state word. -/
def Meaning (k : Key) (h : List Record) (c : Call) (o : Out) : Prop :=
  match c.record? with
  | none => o.code = 0 ∧ o.failed = 0 ∧ o.status = 0
  | some r =>
    if r.visit = k.visit then
      (o.code = 1 ∨ o.code = 2 ∨ o.code = 3 ∨ o.code = 4) ∧
        (o.code = 3 ∨ o.code = 4 ↔ r.mode = .observe) ∧
        (o.code = 1 ∨ o.code = 3 ↔ Permitted h k.visit r.act r.judgment) ∧
        o.failed < 8388608 ∧
        (∀ t, bitAt o.failed t.index = 1 ↔ ¬ Meets h k.visit r.judgment r.act t) ∧
        o.status < 64 ∧
        StatusMeans k.visit (if r.mode = .observe then h ++ [r] else h) (statusOf o.status)
    else
      o.code = (if c.key.operation = k.operation then 6 else 5) ∧ o.failed = 0 ∧
        o.status < 64 ∧ StatusMeans k.visit h (statusOf o.status)

/-- The code of a well-formed record of the addressed visit: 1 or 2 for a proposal, 3 or 4 for
an observation, odd when every test is met. -/
theorem code_of_meaning {k : Key} {h : List Record} {c : Call} {o : Out} {r : Record}
    (m : Meaning k h c o) (rec : c.record? = some r) (vis : r.visit = k.visit) :
    o.code =
      if r.mode = .observe then (if Permitted h k.visit r.act r.judgment then 3 else 4)
      else (if Permitted h k.visit r.act r.judgment then 1 else 2) := by
  simp only [Meaning, rec, vis, ite_true] at m
  obtain ⟨range, obsIff, permIff, _⟩ := m
  by_cases o' : r.mode = .observe <;> by_cases p : Permitted h k.visit r.act r.judgment <;>
    simp only [o', p, ite_true, ite_false] <;>
    rcases range with e | e | e | e <;> simp_all

theorem history_concat (cs : List Call) (c : Call) :
    history (cs ++ [c]) = history cs ++ c.record?.toList := by
  simp only [history, List.filterMap_append]
  cases h : c.record? <;> simp [h]

theorem final_concat (k : Key) (cs : List Call) (c : Call) :
    final k (cs ++ [c]) = (answer k (final k cs) c).state := by
  simp [final, List.foldl_append]

theorem record_some {c : Call} {r : Record} :
    c.record? = some r ↔
      (c.mode ≤ 1 ∧ c.act ≤ 25 ∧ c.needs < 512 ∧ c.says < 1024 ∧ c.checks < 64) ∧
        r = ⟨c.key.visit, if c.mode = 1 then .observe else .propose, actOf c.act,
          ⟨needsOf c.needs, saysOf c.says, checksOf c.checks⟩⟩ := by
  unfold Call.record?
  by_cases ok : c.mode ≤ 1 ∧ c.act ≤ 25 ∧ c.needs < 512 ∧ c.says < 1024 ∧ c.checks < 64
  · rw [ite_eq_left ok]
    constructor
    · intro h
      exact ⟨ok, (Option.some.inj h).symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  · rw [ite_eq_right ok]
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      exact absurd h ok

theorem record_none {c : Call} :
    c.record? = none ↔
      ¬ (c.mode ≤ 1 ∧ c.act ≤ 25 ∧ c.needs < 512 ∧ c.says < 1024 ∧ c.checks < 64) := by
  unfold Call.record?
  split <;> simp_all

/-- One call on the state word of a history: the next state word is the word of the history with
the call's record, and the reply has its `Meaning`. -/
theorem answer_step (k : Key) (h : List Record) (c : Call) :
    (answer k (pack (run k.visit h)) c).state = pack (run k.visit (h ++ c.record?.toList)) ∧
      Meaning k h c (answer k (pack (run k.visit h)) c) := by
  have lt : pack (run k.visit h) < 35184372088832 := (pack_spec _).2
  have back : unpack (pack (run k.visit h)) = run k.visit h := (pack_spec _).1
  cases hr : c.record? with
  | none =>
    have bad : ¬ WellFormed (pack (run k.visit h)) c.mode c.act c.needs c.says c.checks :=
      fun ⟨_, rest⟩ => record_none.mp hr rest
    rw [answer, approach_malformed k c.key bad]
    simp [Meaning, hr]
  | some r =>
    obtain ⟨⟨m, a, n, y, ch⟩, rfl⟩ := record_some.mp hr
    have wf : WellFormed (pack (run k.visit h)) c.mode c.act c.needs c.says c.checks :=
      ⟨lt, m, a, n, y, ch⟩
    obtain ⟨key, mo, ac, ne, sa, cw⟩ := c
    simp only at hr wf
    by_cases same : key = k
    · subst same
      have perm := permitted_iff key.visit h (actOf ac) ⟨needsOf ne, saysOf sa, checksOf cw⟩
      have tests := assess_iff key.visit h (actOf ac) ⟨needsOf ne, saysOf sa, checksOf cw⟩
      by_cases mode1 : mo = 1
      · subst mode1
        have obs := observe_recorded (h := h) (v := key.visit) (actOf ac)
          ⟨needsOf ne, saysOf sa, checksOf cw⟩
        simp only [ite_true] at hr
        rw [answer, approach_addressed key wf]
        simp only [back, ite_true, Option.toList_some]
        refine ⟨by rw [obs], ?_⟩
        simp only [Meaning, hr, ite_true]
        refine ⟨?_, ?_, ?_, failed_lt _, fun t => ?_, (status_word _).2, ?_⟩
        · cases (assess (run key.visit h) (actOf ac)
            ⟨needsOf ne, saysOf sa, checksOf cw⟩).ok <;> simp
        · cases (assess (run key.visit h) (actOf ac)
            ⟨needsOf ne, saysOf sa, checksOf cw⟩).ok <;> simp
        · rw [← perm]
          cases (assess (run key.visit h) (actOf ac)
            ⟨needsOf ne, saysOf sa, checksOf cw⟩).ok <;> simp
        · rw [failed_bit, bitOf_eq_one, ← tests t]
          simp
        · rw [(status_word _).1, ← obs]
          exact status_iff _ _
      · have prop : run key.visit (h ++ [⟨key.visit, .propose, actOf ac,
            ⟨needsOf ne, saysOf sa, checksOf cw⟩⟩]) = run key.visit h :=
          (propose_inert key.visit _ _).1
        simp only [mode1, ite_false] at hr
        rw [answer, approach_addressed key wf]
        simp only [back, mode1, ite_false, Option.toList_some]
        refine ⟨by rw [prop], ?_⟩
        simp only [Meaning, hr, ite_true]
        refine ⟨?_, ?_, ?_, failed_lt _, fun t => ?_, (status_word _).2, ?_⟩
        · cases (assess (run key.visit h) (actOf ac)
            ⟨needsOf ne, saysOf sa, checksOf cw⟩).ok <;> simp
        · cases (assess (run key.visit h) (actOf ac)
            ⟨needsOf ne, saysOf sa, checksOf cw⟩).ok <;> simp
        · rw [← perm]
          cases (assess (run key.visit h) (actOf ac)
            ⟨needsOf ne, saysOf sa, checksOf cw⟩).ok <;> simp
        · rw [failed_bit, bitOf_eq_one, ← tests t]
          simp
        · rw [(status_word _).1]
          exact status_iff _ _
    · have hk : key.visit ≠ k.visit := fun eq => same (Key.visit_inj.mp eq)
      rw [answer, approach_other k key wf same]
      refine ⟨?_, ?_⟩
      · simp [run_concat, hk]
      · simp only [Meaning, hr, hk, ite_false, back]
        refine ⟨by simp, by simp, (status_word _).2, ?_⟩
        rw [(status_word _).1]
        exact status_iff _ _

/-- The state word after any series of calls from 0 is the word of the flags after the history
of the calls' records. -/
theorem final_eq (k : Key) (cs : List Call) : final k cs = pack (run k.visit (history cs)) := by
  induction cs using Issued.concat_induction with
  | nil => rfl
  | concat cs c ih =>
    rw [final_concat, history_concat, ih]
    exact (answer_step k (history cs) c).1

theorem answer_meaning (k : Key) (cs : List Call) (c : Call) :
    Meaning k (history cs) c (answer k (final k cs) c) := by
  rw [final_eq]
  exact (answer_step k (history cs) c).2

theorem outputsFrom_length (k : Key) (s : UInt64) (cs : List Call) :
    (outputsFrom k s cs).length = cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [outputsFrom, ih]

theorem outputs_length (k : Key) (cs : List Call) : (outputs k cs).length = cs.length :=
  outputsFrom_length k 0 cs

theorem outputsFrom_get (k : Key) (s : UInt64) (cs : List Call) (n : Nat) (lt : n < cs.length) :
    (outputsFrom k s cs)[n]'(by rw [outputsFrom_length]; exact lt) =
      answer k ((cs.take n).foldl (fun s c => (answer k s c).state) s) cs[n] := by
  induction cs generalizing s n with
  | nil => simp at lt
  | cons c cs ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [outputsFrom, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact ih _ m (by simpa using lt)

/-- The result of call `n` is the call on the state word of the calls before it. -/
theorem outputs_get (k : Key) (cs : List Call) (n : Nat) (lt : n < cs.length) :
    (outputs k cs)[n]'(by rw [outputs_length]; exact lt) =
      answer k (final k (cs.take n)) cs[n] :=
  outputsFrom_get k 0 cs n lt

/-- At every prefix of every series from the state word 0: the state word after call `n` is the
word of the flags after the history through call `n`, with each flag's meaning, and the reply to
call `n` has its `Meaning` on the history before it. -/
theorem series (k : Key) (cs : List Call) (n : Nat) (lt : n < cs.length) :
    let out := (outputs k cs)[n]'(by rw [outputs_length]; exact lt)
    out.state = pack (run k.visit (history (cs.take (n + 1)))) ∧
      Represents k.visit (history (cs.take (n + 1))) (unpack out.state) ∧
      Meaning k (history (cs.take n)) cs[n] out := by
  intro out
  have get : out = answer k (final k (cs.take n)) cs[n] := outputs_get k cs n lt
  have next : out.state = final k (cs.take (n + 1)) := by
    rw [get, List.take_add_one, List.getElem?_eq_getElem lt, Option.toList_some, final_concat]
  refine ⟨by rw [next, final_eq], ?_, get ▸ answer_meaning k _ _⟩
  rw [next, final_eq, (pack_spec _).1]
  exact run_represents _ _

/-- The records of the calls for `k` are the records of `k`'s visit. -/
theorem history_filter (k : Key) (cs : List Call) :
    history (cs.filter fun c => c.key = k) = (history cs).filter fun r => r.visit = k.visit := by
  induction cs using Issued.concat_induction with
  | nil => rfl
  | concat cs c ih =>
    rw [List.filter_append, history_concat, List.filter_append, ← ih]
    cases hr : c.record? with
    | none =>
      by_cases same : c.key = k <;> simp [same, history_concat, hr]
    | some r =>
      obtain ⟨_, rfl⟩ := record_some.mp hr
      by_cases same : c.key = k
      · simp [same, history_concat, hr]
      · have hk : c.key.visit ≠ k.visit := fun eq => same (Key.visit_inj.mp eq)
        simp [same, hk]

/-- A call for another key changes nothing for `k`, so the state word of `k` after a series
depends only on the calls for `k`. -/
theorem final_filter (k : Key) (cs : List Call) :
    final k (cs.filter fun c => c.key = k) = final k cs := by
  rw [final_eq, final_eq, history_filter, run_filter]

/-- Two interleavings with the same calls for `k` leave `k` the same state word, and every later
call for `k` gets the same results. -/
theorem interleaved (k : Key) {cs₁ cs₂ : List Call}
    (same : (cs₁.filter fun c => c.key = k) = cs₂.filter fun c => c.key = k) (c : Call) :
    final k cs₁ = final k cs₂ ∧ answer k (final k cs₁) c = answer k (final k cs₂) c := by
  have eq : final k cs₁ = final k cs₂ := by rw [← final_filter k cs₁, same, final_filter]
  exact ⟨eq, by rw [eq]⟩

end Demos.ATC.Approach
