module

public import Demos.ATC.DepartSpec

@[expose] public section

/-! The executable monitor of one departure visit.  The fields of `Flags` hold the state of the
visit, `next` records an observed act, and `assess` evaluates the tests of an act against the
flags and the caller's judgment.  `step` answers a proposal without changing the flags and
answers an observation while recording it.  The definitions use structures of `Bool`s and matches on
enumerations, so that a later module can compile them over words.

`trace` runs a chronological list of records of any visits and processes those of one visit.
The other records leave the flags and the replies unchanged.  The history theorems of
`Demos/ATC/DepartProof.lean` concern the flags that `run` produces, which are those that satisfy
`Flags.reachable`.  A call that receives stored flags needs its own statement for the others. -/

namespace Demos.ATC.Depart

/-- The state of one visit.  `Represents` in `Demos/ATC/DepartProof.lean` gives each flag its
meaning on the history: `clearance` is `ClearanceActive`, `instructed` is `Instructed`,
`position` is `InPosition`, `occupied` is `Occupied`, `started` is `Started`, `spent` is `Spent`,
and `conflict` is `Conflict`. -/
structure Flags where
  clearance : Bool
  instructed : Bool
  position : Bool
  occupied : Bool
  started : Bool
  spent : Bool
  conflict : Bool
  deriving DecidableEq, Repr, Inhabited

def initial : Flags := ⟨false, false, false, false, false, false, false⟩

/-- The flags after an observed act. -/
def next (s : Flags) (a : Act) : Flags :=
  match a with
  | .lineUp =>
    { s with instructed := true, position := true, conflict := s.clearance || s.conflict }
  | .clear => { s with clearance := true, instructed := true }
  | .cancel => { s with clearance := false, instructed := false, conflict := false }
  | .enter => { s with occupied := true }
  | .roll => { s with position := false, occupied := true, started := true, spent := true }
  | .reject =>
    { s with clearance := false, position := false, occupied := true, started := true,
             spent := true, conflict := false }
  | .exit =>
    { s with clearance := false, position := false, occupied := false, spent := true,
             conflict := false }

/-- The combinations of flags that some history produces, as `reachable_iff` in
`Demos/ATC/DepartProof.lean` states: a clearance in force comes with an instruction in force, a
started roll spends the visit, an instruction in force without a clearance in force or the line
up and wait position belongs to a spent visit, and a conflict needs a clearance in force and
either the position or a started roll that occupies the runway. -/
def Flags.reachable (s : Flags) : Bool :=
  (!s.clearance || s.instructed) && (!s.started || s.spent) &&
    (!s.instructed || s.clearance || s.position || s.spent) && (!s.conflict || s.clearance) &&
    (!s.conflict || s.position || (s.started && s.occupied))

/-- A takeoff clearance in force for a visit that is not spent. -/
def clearanceFresh (s : Flags) : Bool := s.clearance && !s.spent

/-- Current takeoff authority: a clearance in force for a visit that is not spent, with no
conflicting instruction outstanding. -/
def rollAuthority (s : Flags) : Bool := clearanceFresh s && !s.conflict

/-- Established separation at the start of the roll (3-9-6).  Assurance does not count. -/
def rollSeparation (j : Judgment) : Bool := j.separated

/-- Both conditions of a takeoff roll. -/
def rollPermitted (s : Flags) (j : Judgment) : Bool := rollAuthority s && rollSeparation j

/-- Authority to enter the runway. -/
def entryAuthority (s : Flags) : Bool := s.instructed && !s.spent

/-- The separation condition of a takeoff clearance (3-9-5). -/
def issueSeparation (j : Judgment) : Bool := j.separated || j.assured

/-- The safety condition of a cancellation (3-9-11), which applies once the roll has started. -/
def cancelSafety (s : Flags) (j : Judgment) : Bool := !s.started || j.safety

/-- One result for each `Test`, `true` when the test is met. -/
structure Findings where
  fresh : Bool
  separation : Bool
  outstanding : Bool
  reason : Bool
  need : Bool
  safety : Bool
  entry : Bool
  authority : Bool
  conflict : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Every test met. -/
def met : Findings := ⟨true, true, true, true, true, true, true, true, true⟩

/-- The tests of an act before it occurs.  A test that does not concern the act is met. -/
def assess (s : Flags) (a : Act) (j : Judgment) : Findings :=
  match a with
  | .lineUp => { met with fresh := !s.spent, conflict := !s.clearance }
  | .clear =>
    { met with fresh := !s.spent, separation := issueSeparation j, conflict := !s.conflict }
  | .cancel =>
    { met with outstanding := s.clearance, reason := j.reason, need := j.need,
               safety := cancelSafety s j }
  | .enter => { met with entry := entryAuthority s }
  | .roll =>
    { met with authority := rollAuthority s, conflict := !s.conflict,
               separation := rollSeparation j }
  | .reject => met
  | .exit => met

def Findings.get (f : Findings) : Test → Bool
  | .fresh => f.fresh
  | .separation => f.separation
  | .outstanding => f.outstanding
  | .reason => f.reason
  | .need => f.need
  | .safety => f.safety
  | .entry => f.entry
  | .authority => f.authority
  | .conflict => f.conflict

/-- Every test is met. -/
def Findings.ok (f : Findings) : Bool :=
  f.fresh && f.separation && f.outstanding && f.reason && f.need && f.safety && f.entry &&
    f.authority && f.conflict

/-- One record of the visit: the next flags and the findings.  A proposal leaves the flags
unchanged, and an observation records its act whatever the findings. -/
def step (s : Flags) (m : Mode) (a : Act) (j : Judgment) : Flags × Findings :=
  (match m with
    | .propose => s
    | .observe => next s a,
   assess s a j)

/-- The flags of `v` and its replies so far, after one more record. -/
def absorb (v : Visit) (m : Flags × List Findings) (r : Record) : Flags × List Findings :=
  if r.visit = v then
    let o := step m.1 r.mode r.act r.judgment
    (o.1, m.2 ++ [o.2])
  else m

def trace (v : Visit) (h : List Record) : Flags × List Findings :=
  h.foldl (absorb v) (initial, [])

/-- The flags of `v` after the history `h`. -/
def run (v : Visit) (h : List Record) : Flags := (trace v h).1

/-- The findings for each record of `v` in `h`, in order. -/
def replies (v : Visit) (h : List Record) : List Findings := (trace v h).2

end Demos.ATC.Depart
