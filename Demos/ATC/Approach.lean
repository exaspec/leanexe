module

public import Demos.ATC.ApproachSpec

@[expose] public section

/-! The executable monitor of one arrival.  Four groups of flags hold the state: authority,
physical observations, duties, and evidence.  Each flag after an observed act is its start
condition, or its earlier value when the act does not stop it, so that `Represents` in
`Demos/ATC/ApproachProof.lean` gives each flag one predicate of `Demos/ATC/ApproachSpec.lean`.
The evidence holds one flag for each test, set when an observed record failed it.  `assess`
evaluates the tests of an act, and `step` answers a proposal without changing the flags and
answers an observation while recording it.  The definitions use structures of `Bool`s and
comparisons of enumerations, so that a later module can compile them over words.

`trace` runs a chronological list of records of any visits and processes those of one visit. -/

namespace Demos.ATC.Approach

/-- `cleared` is `Cleared`, `goAround` is `GoAround`, and `spent` is `Spent`. -/
structure Authority where
  cleared : Bool
  goAround : Bool
  spent : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `crossed` is `Crossed`, `landed` is `Landed`, `rolled` is `Decelerated`, `blocked` is
`Blocked`, `occupied` is `Occupied`, `incursion` is `Incursion`, and `ended` is `Ended`. -/
structure Physical where
  crossed : Bool
  landed : Bool
  rolled : Bool
  blocked : Bool
  occupied : Bool
  incursion : Bool
  ended : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `reevaluate` is `Reevaluate`, `inform` is `AlignInform`, `control` is `AlignControl`, `turn`
is `TurnDue`, `hold` is `HoldDue`, `taxi` is `TaxiDue`, `enter` is `EnterDue`, `ground` is
`GroundDue`, `tower` is `LocalDue`, `readback` is `ReadbackDue`, `request` is `RequestDue`, and
`ack` is `AckDue`. -/
structure Duties where
  reevaluate : Bool
  inform : Bool
  control : Bool
  turn : Bool
  hold : Bool
  taxi : Bool
  enter : Bool
  ground : Bool
  tower : Bool
  readback : Bool
  request : Bool
  ack : Bool
  deriving DecidableEq, Repr, Inhabited

/-- One `Bool` for each `Test`, in the order of `Test.all`.  The findings of a record hold
`true` for a met test, and the evidence holds `true` for a test that an observed record
failed. -/
structure Tests where
  fresh : Bool
  runway : Bool
  runwayFirst : Bool
  shortened : Bool
  change : Bool
  unseen : Bool
  traffic : Bool
  alignment : Bool
  separation : Bool
  luaw : Bool
  wake : Bool
  geometry : Bool
  thresholdAuthority : Bool
  threshold : Bool
  authority : Bool
  goAround : Bool
  crossed : Bool
  surface : Bool
  hold : Bool
  ident : Bool
  readback : Bool
  exitDuties : Bool
  transfer : Bool
  deriving DecidableEq, Repr, Inhabited

def Tests.get (f : Tests) : Test → Bool
  | .fresh => f.fresh
  | .runway => f.runway
  | .runwayFirst => f.runwayFirst
  | .shortened => f.shortened
  | .change => f.change
  | .unseen => f.unseen
  | .traffic => f.traffic
  | .alignment => f.alignment
  | .separation => f.separation
  | .luaw => f.luaw
  | .wake => f.wake
  | .geometry => f.geometry
  | .thresholdAuthority => f.thresholdAuthority
  | .threshold => f.threshold
  | .authority => f.authority
  | .goAround => f.goAround
  | .crossed => f.crossed
  | .surface => f.surface
  | .hold => f.hold
  | .ident => f.ident
  | .readback => f.readback
  | .exitDuties => f.exitDuties
  | .transfer => f.transfer

def Tests.none : Tests :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false⟩

/-- The evidence `e` with the tests that the findings `f` failed. -/
def Tests.record (e f : Tests) : Tests :=
  ⟨e.fresh || !f.fresh, e.runway || !f.runway, e.runwayFirst || !f.runwayFirst,
    e.shortened || !f.shortened, e.change || !f.change, e.unseen || !f.unseen,
    e.traffic || !f.traffic, e.alignment || !f.alignment, e.separation || !f.separation,
    e.luaw || !f.luaw, e.wake || !f.wake, e.geometry || !f.geometry,
    e.thresholdAuthority || !f.thresholdAuthority, e.threshold || !f.threshold,
    e.authority || !f.authority, e.goAround || !f.goAround, e.crossed || !f.crossed,
    e.surface || !f.surface, e.hold || !f.hold, e.ident || !f.ident, e.readback || !f.readback,
    e.exitDuties || !f.exitDuties, e.transfer || !f.transfer⟩

/-- Every test is met. -/
def Tests.ok (f : Tests) : Bool :=
  f.fresh && f.runway && f.runwayFirst && f.shortened && f.change && f.unseen && f.traffic &&
    f.alignment && f.separation && f.luaw && f.wake && f.geometry && f.thresholdAuthority &&
    f.threshold && f.authority && f.goAround && f.crossed && f.surface && f.hold && f.ident &&
    f.readback && f.exitDuties && f.transfer

/-- Some test is set. -/
def Tests.any (f : Tests) : Bool :=
  f.fresh || f.runway || f.runwayFirst || f.shortened || f.change || f.unseen || f.traffic ||
    f.alignment || f.separation || f.luaw || f.wake || f.geometry || f.thresholdAuthority ||
    f.threshold || f.authority || f.goAround || f.crossed || f.surface || f.hold || f.ident ||
    f.readback || f.exitDuties || f.transfer

structure Flags where
  authority : Authority
  physical : Physical
  duties : Duties
  evidence : Tests
  deriving DecidableEq, Repr, Inhabited

def initial : Flags :=
  ⟨⟨false, false, false⟩, ⟨false, false, false, false, false, false, false⟩,
    ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩,
    Tests.none⟩

/-- The acts that end a landing clearance whatever they name. -/
def Act.endsClearance (a : Act) : Bool :=
  a == .withhold || a == .goAround || a == .intent || a == .change || a == .exit || a == .left ||
    a == .wrongSurface

/-- The acts that end the approach. -/
def Act.endsApproach (a : Act) : Bool :=
  a == .goAround || a == .intent || a == .change || a == .touchdown || a == .wrongSurface ||
    a == .exit || a == .left

/-- An exit or a departure from the runway environment. -/
def Act.away (a : Act) : Bool := a == .exit || a == .left

/-- The clearances and instructions of `Act.instructions`. -/
def Act.instructs (a : Act) : Bool :=
  a == .clear || a == .withhold || a == .goAround || a == .change || a == .turnOff ||
    a == .taxi || a == .request || a == .transfer

/-- A reply of the pilot. -/
def Act.replies (a : Act) : Bool := a == .acknowledge || a == .readback

/-- A pending duty of 3-10-9 that must be met before the exit. -/
def Duties.exitDue (d : Duties) : Bool := d.turn || d.hold || d.enter || d.ground || d.tower

/-- The tests of an act before it occurs. -/
def assess (s : Flags) (a : Act) (j : Judgment) : Tests :=
  let landing := a == .clear
  let phrased := a == .clear || a == .withhold
  let touch := a == .touchdown
  let over := a == .threshold
  ⟨!(phrased || a == .change) || !s.authority.spent,
    !phrased || j.says.runway,
    !phrased || j.says.runwayFirst,
    !phrased || !j.needs.shortened || j.says.shortened,
    !landing || !j.needs.change || j.says.change,
    !landing || !j.needs.unseen || j.says.unseen,
    !landing || !j.needs.traffic || j.says.traffic,
    !landing || !(s.duties.inform || s.duties.control),
    !landing || j.checks.separated || j.checks.anticipated,
    !landing || j.checks.luaw,
    !landing || j.checks.wake,
    !landing || j.checks.geometry,
    !over || s.authority.cleared || s.authority.goAround,
    !over || j.checks.threshold,
    !touch || s.authority.cleared,
    !touch || !s.authority.goAround,
    !touch || s.physical.crossed,
    !(a == .wrongSurface),
    !(a == .turnOff || a == .taxi) || !s.duties.hold || j.says.hold,
    !a.replies || j.says.ident,
    (!(a == .acknowledge) || !s.duties.readback) && (!(a == .readback) || j.says.correct),
    !(a == .exit) || !s.duties.exitDue,
    !(a == .transfer) || !s.duties.taxi⟩

/-- The flags after an observed act whose findings are `f`. -/
def next (s : Flags) (a : Act) (j : Judgment) (f : Tests) : Flags :=
  let touch := a == .touchdown
  let away := a.away
  let rb := s.duties.readback
  let held := (a == .turnOff || a == .taxi) && j.says.hold
  let heard := a == .readback && j.heard
  let named := a == .clear && j.says.runway
  ⟨⟨(named && !s.authority.spent) ||
        (s.authority.cleared && !(a.endsClearance || (a == .clear && !j.says.runway))),
      s.authority.goAround || a == .goAround || a == .intent,
      s.authority.spent || a.endsApproach⟩,
    ⟨s.physical.crossed || a == .threshold, s.physical.landed || touch,
      s.physical.rolled || a == .decelerate,
      a == .blocked || (s.physical.blocked && !away),
      a == .threshold || touch || a == .decelerate || a == .blocked ||
        (s.physical.occupied && !away),
      (touch && !s.authority.cleared) || a == .wrongSurface || (s.physical.incursion && !away),
      s.physical.ended || away⟩,
    ⟨(a == .withhold && !s.authority.spent) ||
        (s.duties.reevaluate && !(named && !s.authority.spent)),
      a == .misaligned || (s.duties.inform && !(a == .inform)),
      a == .misaligned || (s.duties.control && !(a == .goAround || a == .change || a == .aligned)),
      (a == .require && j.needs.turn) || (s.duties.turn && !(a == .turnOff)),
      (a == .require && j.needs.hold) || (s.duties.hold && !held),
      (a == .require && j.needs.taxi) || (s.duties.taxi && !(a == .taxi)),
      (a == .require && j.needs.enter) || (s.duties.enter && !(a == .taxi && j.says.enter)),
      (a == .require && j.needs.intersection) || (s.duties.ground && !(a == .protectGround)),
      (a == .require && j.needs.intersection) || (s.duties.tower && !(a == .protectLocal)),
      held || (a == .readback && !j.says.correct) || (rb && !heard),
      ((a == .acknowledge || a == .readback || a == .noReply) && !heard &&
          (rb || (a == .readback && !j.says.correct))) ||
        (s.duties.request && !(a == .request || heard)),
      a.instructs || (s.duties.ack && !((a == .acknowledge && j.says.ident) || heard))⟩,
    s.evidence.record f⟩

/-- Some duty is outstanding. -/
@[inline] def Duties.any (d : Duties) : Bool :=
  d.reevaluate || d.inform || d.control || d.turn || d.hold || d.taxi || d.enter || d.ground ||
    d.tower || d.readback || d.request || d.ack

/-- The distinct results: authority, occupancy, incursion, duties, release, and evidence. -/
structure Status where
  cleared : Bool
  occupied : Bool
  incursion : Bool
  duty : Bool
  released : Bool
  evidence : Bool
  deriving DecidableEq, Repr, Inhabited

def Flags.status (s : Flags) : Status :=
  let duty := s.duties.any
  ⟨s.authority.cleared, s.physical.occupied, s.physical.incursion, duty,
    s.physical.ended && !s.physical.occupied && !s.physical.incursion && !s.authority.cleared &&
      !duty,
    s.evidence.any⟩

/-- One record of the visit: the next flags and the findings.  A proposal leaves the flags
unchanged, and an observation records its act and its failed tests whatever the findings. -/
def step (s : Flags) (m : Mode) (a : Act) (j : Judgment) : Flags × Tests :=
  let f := assess s a j
  (match m with
    | .propose => s
    | .observe => next s a j f,
   f)

def absorb (v : Visit) (m : Flags × List Tests) (r : Record) : Flags × List Tests :=
  if r.visit = v then
    let o := step m.1 r.mode r.act r.judgment
    (o.1, m.2 ++ [o.2])
  else m

def trace (v : Visit) (h : List Record) : Flags × List Tests :=
  h.foldl (absorb v) (initial, [])

/-- The flags of `v` after the history `h`. -/
def run (v : Visit) (h : List Record) : Flags := (trace v h).1

/-- The findings for each record of `v` in `h`, in order. -/
def replies (v : Visit) (h : List Record) : List Tests := (trace v h).2

end Demos.ATC.Approach
