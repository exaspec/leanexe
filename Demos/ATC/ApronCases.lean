module

public import Demos.ATC.ApronProof

@[expose] public section

/-! Cases of the apron checker.  Event lists run oldest first, and `after` gives the history,
newest first.  A negative case changes or removes facts of an authorized proposal and shows every
finding that results. -/

namespace Demos.ATC.Apron.Cases

/-- A covered airport with an operating tower and procedures in place.  The operator holds local
authority over the gates and readiness evidence, the ramp tower holds local authority over the
ramp, and the airport assigns escorts and supplies evidence that radio is impractical.
Agreements, operational necessity, measures, and signals last beyond an exit; the inspection
crew's operations need positive control; and the aircraft, the other aircraft, and the tug need
local evidence at a gate or on the ramp. -/
def field : Airport :=
  ⟨true, true, true, .operator, .rampTower, .operator, .airport, .airport,
    ⟨false, true, false, false, false, true, false, true, false, true, false⟩,
    ⟨false, false, false, false, true, false⟩, ⟨true, true, true, false, false, false⟩⟩

def after (events : List Fact) : List Fact := events.reverse

/-- The findings of the entry of `p` into `pl` after `events`. -/
def check (a : Airport) (events : List Fact) (p : Party) (pl : Place) : Findings :=
  decide a (run a (after events)) p pl

/-- `p` is in `pl` after `events` without the evidence that its entry would need now. -/
def lapsedAfter (a : Airport) (events : List Fact) (p : Party) (pl : Place) : Bool :=
  lapsed a (run a (after events)) p pl

def ok : Findings := ⟨false, false, false, false, false, false, false, false, false, false, false⟩

/-- The findings with only `k`. -/
def only (k : Finding) : Findings :=
  ⟨k = .permission, k = .availability, k = .readiness, k = .instruction, k = .procedures,
    k = .necessity, k = .training, k = .control, k = .escortAuthority, k = .escortTraining,
    k = .unknown⟩

/-- A grant without the terms of an instruction. -/
def basic (p : Party) (pl : Place) (i : Item) (s : Source) : Grant :=
  ⟨p, pl, i, s, .other, false, false, p, false, false, false, .outside⟩

/-- A movement instruction by radio from the tower that applies from `scope`: a specific proceed
that states the holds. -/
def instruct (p : Party) (scope : Place) : Grant :=
  ⟨p, .movement, .instruction, .tower, .radio, false, false, p, false, true, true, scope⟩

/-- Local permission and availability from `s`, and readiness evidence from the operator. -/
def local3 (p : Party) (pl : Place) (s : Source) : List Fact :=
  [.grant (basic p pl .permission s), .grant (basic p pl .available s),
    .grant (basic p pl .ready .operator)]

/-! ## One described visit -/

/-- The aircraft at its gate. -/
def gate : List Fact := local3 .aircraft .parking .operator ++ [.enter .aircraft .parking]

/-- The tug comes onto the ramp, the aircraft is pushed back onto the ramp, and the tug leaves the
areas of the model. -/
def pushback : List Fact :=
  local3 .tug .ramp .rampTower ++ [.enter .tug .ramp] ++ local3 .aircraft .ramp .rampTower ++
    [.enter .aircraft .ramp, .clear .aircraft .parking, .enter .tug .outside, .clear .tug .ramp]

/-- The tower determines the aircraft's position on the ramp and gives it a movement instruction
that applies from the ramp, and the aircraft crosses into the movement area. -/
def taxiOut : List Fact :=
  [.locate .aircraft, .grant (instruct .aircraft .ramp), .enter .aircraft .movement,
    .clear .aircraft .ramp]

/-- The aircraft leaves the movement area for the ramp under a new local permission. -/
def taxiIn : List Fact :=
  local3 .aircraft .ramp .rampTower ++ [.enter .aircraft .ramp, .clear .aircraft .movement]

/-- The tug tows the aircraft from the ramp to the gate. -/
def towIn : List Fact :=
  local3 .tug .ramp .rampTower ++ [.enter .tug .ramp, .clear .tug .outside] ++
    local3 .tug .parking .operator ++ local3 .aircraft .parking .operator ++
    [.enter .tug .parking, .enter .aircraft .parking, .clear .aircraft .ramp, .clear .tug .ramp]

def trip : List Fact := gate ++ pushback ++ taxiOut ++ taxiIn ++ towIn

/-- Every entry of the trip had the evidence that it needed, so the trip holds no unresolved
entry. -/
theorem trip_evidenced : evidenced field (after trip) = true := by decide +kernel

theorem trip_clean (p : Party) (pl : Place) : ¬ Unresolved field (after trip) p pl :=
  evidenced_clean ((evidenced_iff field _).mp trip_evidenced) p pl

/-- The crossing into the movement area was authorized, and the same proposal before the
instruction was not: the boundary needs the tower's instruction. -/
theorem trip_boundary :
    Authorized field (after (gate ++ pushback ++ [.locate .aircraft,
      .grant (instruct .aircraft .ramp)])) .aircraft .movement ∧
    check field (gate ++ pushback) .aircraft .movement = only .instruction := by
  refine ⟨(clean_iff _ _ _ _).mp (by decide +kernel), by decide +kernel⟩

/-- At the end the aircraft is at its gate, off the ramp and the movement area, and its movement
instruction ended when it left the movement area. -/
theorem trip_end :
    Present (after trip) .aircraft .parking ∧ ¬ Present (after trip) .aircraft .movement ∧
      ¬ Present (after trip) .aircraft .ramp ∧
      ¬ Effective field (after trip) .aircraft .movement .instruction := by
  have rep := run_represents field (after trip)
  refine ⟨(rep.present _ _).mp (by decide +kernel), fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact absurd ((rep.present _ _).mpr x) (by decide +kernel)
  · exact absurd ((rep.present _ _).mpr x) (by decide +kernel)
  · exact absurd ((rep.on _ _ _).mpr x) (by decide +kernel)

/-! ## The scope of an instruction -/

/-- An instruction given at the gate applies after the pushback when its terms name the ramp as
its scope; with the gate as its scope it does not, and a fresh instruction that applies from the
ramp gives the missing evidence.  An instruction without a determined position confers nothing,
an exit from the movement area ends the instruction, so a return needs a new one, and a
withdrawal ends it earlier. -/
theorem scopes :
    check field (gate ++ [.locate .aircraft, .grant (instruct .aircraft .ramp)] ++ pushback)
      .aircraft .movement = ok ∧
    check field (gate ++ [.locate .aircraft, .grant (instruct .aircraft .parking)] ++ pushback)
      .aircraft .movement = only .instruction ∧
    check field (gate ++ [.locate .aircraft, .grant (instruct .aircraft .parking)] ++ pushback ++
      [.locate .aircraft, .grant (instruct .aircraft .ramp)]) .aircraft .movement = ok ∧
    check field (gate ++ pushback ++ [.grant (instruct .aircraft .ramp)]) .aircraft .movement =
      only .instruction ∧
    check field (gate ++ pushback ++ taxiOut ++ taxiIn) .aircraft .movement =
      only .instruction ∧
    check field (gate ++ pushback ++ [.locate .aircraft, .grant (instruct .aircraft .ramp),
      .revoke .aircraft .movement .instruction]) .aircraft .movement = only .instruction := by
  decide +kernel

/-- The aircraft returns from the ramp to the gate. -/
def toGate : List Fact :=
  local3 .aircraft .parking .operator ++ [.enter .aircraft .parking, .clear .aircraft .ramp]

/-- The aircraft comes back from the gate onto the ramp. -/
def toRamp' : List Fact :=
  local3 .aircraft .ramp .rampTower ++ [.enter .aircraft .ramp, .clear .aircraft .parking]

/-- The aircraft, with an instruction that applies from the ramp, returns to the gate and comes
back onto the ramp.  The instruction still applies unless the host reports its withdrawal when its
scope ended at the return, as obligation (3) requires. -/
theorem scope_withdrawal :
    check field (gate ++ pushback ++ [.locate .aircraft, .grant (instruct .aircraft .ramp)] ++
      toGate ++ toRamp') .aircraft .movement = ok ∧
    check field (gate ++ pushback ++ [.locate .aircraft, .grant (instruct .aircraft .ramp)] ++
      toGate ++ [.revoke .aircraft .movement .instruction] ++ toRamp') .aircraft .movement =
      only .instruction := by
  decide +kernel

/-! ## Pedestrians and ground vehicles -/

/-- An escort vehicle with radio and an instruction; a work party of pedestrians without radio,
assigned to the escort and reported accompanied by it as it enters; and the inspection crew's
vehicle with radio, a specific proceed that states the holds, and evidence of positive control,
each with training and operational necessity. -/
def crews : List Fact :=
  [.trained .escort true, .radio .escort, .grant (basic .escort .movement .necessity .airport),
    .enter .escort .outside, .locate .escort, .grant (instruct .escort .outside),
    .enter .escort .movement, .clear .escort .outside,
    .trained .crew true, .grant (basic .crew .movement .necessity .airport),
    .grant (basic .crew .movement .escort .airport), .enter .crew .outside, .locate .crew,
    .grant (instruct .crew .outside), .accompany .crew .movement, .enter .crew .movement,
    .clear .crew .outside,
    .trained .inspection true, .radio .inspection,
    .grant (basic .inspection .movement .necessity .airport), .enter .inspection .outside,
    .locate .inspection, .grant (instruct .inspection .outside),
    .grant (basic .inspection .movement .positive .tower), .enter .inspection .movement,
    .clear .inspection .outside]

theorem crews_evidenced : evidenced field (after crews) = true := by decide +kernel

/-- The escort leaves the movement area and returns under a fresh instruction. -/
def escortReturns : List Fact :=
  [.enter .escort .outside, .clear .escort .movement, .locate .escort,
    .grant (instruct .escort .outside), .enter .escort .movement, .clear .escort .outside]

/-- Accompaniment is evidence of its own.  The escort's return does not restore it: the work party
is without control until a fresh report of accompaniment, which may rest on the continuing
assignment.  A reported loss of accompaniment ends it.  The escort's radio loss leaves the
accompaniment in place but ends the control that it gives, and leaves the escort without its own
control.  A lapse of the escort's training is a finding of its own. -/
theorem accompaniment :
    check field crews .crew .movement = ok ∧
    check field (crews ++ escortReturns) .crew .movement = only .control ∧
    lapsedAfter field (crews ++ escortReturns) .crew .movement = true ∧
    check field (crews ++ escortReturns ++ [.accompany .crew .movement]) .crew .movement = ok ∧
    check field (crews ++ [.loseEscort .crew]) .crew .movement = only .control ∧
    check field (crews ++ [.loseRadio .escort]) .crew .movement =
      { only .control with escortAuthority := true } ∧
    check field (crews ++ [.trained .escort false]) .crew .movement = only .escortTraining ∧
    check field (crews ++ [.trained .crew false]) .crew .movement = only .training ∧
    check field (crews ++ [.loseRadio .escort, .radio .escort]) .crew .movement = ok := by
  decide +kernel

/-- An airport whose escort assignments last beyond an exit. -/
def keepsEscorts : Airport :=
  { field with lasting := { field.lasting with escort := true } }

/-- The work party leaves the movement area and returns with the escort.  Under the field's terms
its escort assignment ended at its exit; where the airport lets assignments last, a fresh report
of accompaniment rests on the continuing assignment. -/
def crewReturns : List Fact :=
  [.enter .crew .outside, .clear .crew .movement, .locate .crew, .grant (instruct .crew .outside),
    .accompany .crew .movement, .enter .crew .movement, .clear .crew .outside]

theorem continuing_assignment :
    check field (crews ++ crewReturns) .crew .movement = only .control ∧
    check keepsEscorts (crews ++ crewReturns) .crew .movement = ok ∧
    check keepsEscorts (crews ++ crewReturns.filter (· != .accompany .crew .movement)) .crew
      .movement = only .control := by
  decide +kernel

/-- Measures that the Administrator authorized give control only with evidence that two-way radio
is operationally impractical; a grant of measures alone does not.  A light direction, an agreement
for movement, and an escort without accompaniment are no control. -/
theorem controls :
    check field (crews ++ [.loseEscort .crew,
      .grant (basic .crew .movement .measures .administrator)]) .crew .movement = only .control ∧
    check field (crews ++ [.loseEscort .crew,
      .grant (basic .crew .movement .measures .administrator),
      .grant (basic .crew .movement .impractical .airport)]) .crew .movement = ok ∧
    check field (crews ++ [.loseEscort .crew,
      .grant (basic .crew .movement .measures .airport),
      .grant (basic .crew .movement .impractical .airport)]) .crew .movement = only .control ∧
    check field (crews ++ [.loseEscort .crew, .locate .crew,
      .grant { instruct .crew .movement with medium := .light }]) .crew .movement =
      only .control ∧
    check field (crews ++ [.loseEscort .crew,
      .grant (basic .crew .movement .agreement .airport)]) .crew .movement = only .control := by
  decide +kernel

/-- The inspection crew's airfield checks need a specific proceed that states the holds, by radio
or light from the tower, and evidence of positive control; the vehicle's own radio is not a
further requirement, and an agreement never suffices.  The vehicle's control under §139.329 is a
separate requirement, met here by measures with evidence that radio is impractical. -/
def inspect (g : Grant) (positive : Bool) : List Fact :=
  [.trained .inspection true, .grant (basic .inspection .movement .necessity .airport),
    .grant (basic .inspection .movement .measures .administrator),
    .grant (basic .inspection .movement .impractical .airport), .enter .inspection .outside,
    .locate .inspection, .grant g] ++
    (if positive then [.grant (basic .inspection .movement .positive .tower)] else [])

/-- Where the airport says that the work party's operations need positive control, its instruction
needs a specific proceed that states the holds and evidence of positive control, and an agreement
does not suffice; under the field's terms neither applies, and an agreement from the airport
serves in place of an instruction. -/
theorem positive_control :
    check field (crews ++ [.locate .crew,
      .grant { instruct .crew .movement with proceed := false, holds := false }]) .crew
      .movement = ok ∧
    check { field with checks := { field.checks with crew := true } } (crews ++ [.locate .crew,
      .grant { instruct .crew .movement with proceed := false, holds := false }]) .crew
      .movement = only .instruction ∧
    check { field with checks := { field.checks with crew := true } } crews .crew .movement =
      only .instruction ∧
    check { field with checks := { field.checks with crew := true } } (crews ++
      [.grant (basic .crew .movement .positive .tower)]) .crew .movement = ok ∧
    check field (crews ++ [.revoke .crew .movement .instruction,
      .grant (basic .crew .movement .agreement .airport)]) .crew .movement = ok ∧
    check { field with checks := { field.checks with crew := true } } (crews ++
      [.revoke .crew .movement .instruction, .grant (basic .crew .movement .agreement .airport),
        .grant (basic .crew .movement .positive .tower)]) .crew .movement =
      only .instruction := by
  decide +kernel

theorem airfield_checks :
    check field (inspect (instruct .inspection .outside) true) .inspection .movement = ok ∧
    check field (inspect { instruct .inspection .outside with medium := .light } true)
      .inspection .movement = ok ∧
    check field (inspect (instruct .inspection .outside) false) .inspection .movement =
      only .instruction ∧
    check field (inspect { instruct .inspection .outside with proceed := false } true)
      .inspection .movement = only .instruction ∧
    check field (inspect { instruct .inspection .outside with holds := false } true)
      .inspection .movement = only .instruction ∧
    check field (inspect (basic .inspection .movement .agreement .airport) true) .inspection
      .movement = only .instruction ∧
    check field (inspect { instruct .inspection .outside with source := .airport } true)
      .inspection .movement = only .instruction := by
  decide +kernel

/-- The tug on the ramp crosses into the movement area under the tower's instruction and
§139.329; the instruction alone does not suffice. -/
def tugReady : List Fact :=
  local3 .tug .ramp .rampTower ++ [.enter .tug .ramp, .trained .tug true, .radio .tug,
    .grant (basic .tug .movement .necessity .airport), .locate .tug]

theorem tug_crossing :
    check field (tugReady ++ [.grant (instruct .tug .ramp)]) .tug .movement = ok ∧
    check field (local3 .tug .ramp .rampTower ++ [.enter .tug .ramp, .locate .tug,
      .grant (instruct .tug .ramp)]) .tug .movement =
      ⟨false, false, false, false, false, true, true, true, false, false, false⟩ := by
  decide +kernel

/-- A report of accompaniment before the escort is on the movement area does not count, and a
party without an escort assignment has only the control finding, with no finding about an
escort. -/
theorem accompaniment_order :
    check field (crews ++ [.enter .escort .outside, .clear .escort .movement,
      .accompany .crew .movement, .locate .escort, .grant (instruct .escort .outside),
      .enter .escort .movement, .clear .escort .outside]) .crew .movement = only .control ∧
    check field (tugReady ++ [.loseRadio .tug, .grant (instruct .tug .ramp)]) .tug .movement =
      only .control := by
  decide +kernel

/-! ## Disputes -/

/-- The aircraft on the movement area under the tower's instruction. -/
def onMovement : List Fact := gate ++ pushback ++ taxiOut

/-- An instruction from the ramp tower conflicts with the tower's instruction: it neither
establishes nor ends the movement authority, which is withheld until a host-verified resolution or
a fresh instruction from the tower.  An unverified claim against the instruction, such as a
purported withdrawal, does the same.  The aircraft stays present.  A ramp permission from the
control tower disputes the tug's permission in the same way, and a dispute of the aircraft's
instruction leaves the tug's ramp items untouched. -/
theorem dispute :
    lapsedAfter field onMovement .aircraft .movement = false ∧
    check field (onMovement ++ [.grant { instruct .aircraft .ramp with source := .rampTower }])
      .aircraft .movement = only .instruction ∧
    lapsedAfter field (onMovement ++
      [.grant { instruct .aircraft .ramp with source := .rampTower }]) .aircraft .movement =
      true ∧
    check field (onMovement ++ [.grant { instruct .aircraft .ramp with source := .rampTower },
      .resolve .aircraft .movement .instruction]) .aircraft .movement = ok ∧
    check field (onMovement ++ [.grant { instruct .aircraft .ramp with source := .rampTower },
      .locate .aircraft, .grant (instruct .aircraft .movement)]) .aircraft .movement = ok ∧
    check field (onMovement ++ [.dispute .aircraft .movement .instruction]) .aircraft .movement =
      only .instruction ∧
    check field (onMovement ++ [.dispute .aircraft .movement .instruction,
      .resolve .aircraft .movement .instruction]) .aircraft .movement = ok ∧
    check field (tugReady ++ [.grant (basic .tug .ramp .permission .tower)]) .tug .ramp =
      only .permission ∧
    check field (onMovement ++ local3 .tug .ramp .rampTower ++
      [.grant { instruct .aircraft .ramp with source := .rampTower }]) .tug .ramp = ok := by
  decide +kernel

/-- A dispute keeps the physical presence and an unresolved entry: the aircraft entered the
movement area without an instruction, a conflicting instruction came, and the entry stays
unresolved and the aircraft present until it is observed clear. -/
theorem dispute_keeps_records :
    Unresolved field (after (gate ++ pushback ++ [.enter .aircraft .movement,
      .grant { instruct .aircraft .ramp with source := .rampTower }])) .aircraft .movement ∧
    Present (after (gate ++ pushback ++ [.enter .aircraft .movement,
      .grant { instruct .aircraft .ramp with source := .rampTower }])) .aircraft .movement := by
  have rep := run_represents field (after (gate ++ pushback ++ [.enter .aircraft .movement,
    .grant { instruct .aircraft .ramp with source := .rampTower }]))
  exact ⟨(rep.unresolved _ _).mp (by decide +kernel), (rep.present _ _).mp (by decide +kernel)⟩

/-! ## Following -/

/-- Another aircraft on the movement area under the tower's direct instruction, observed operating
in accordance with it. -/
def traffic : List Fact :=
  local3 .traffic .ramp .rampTower ++ [.enter .traffic .ramp, .locate .traffic,
    .grant (instruct .traffic .ramp), .enter .traffic .movement, .clear .traffic .ramp,
    .compliance .traffic true]

/-- A following instruction behind `q`. -/
def behind (q : Party) (distinct : Bool) : Grant :=
  { instruct .aircraft .ramp with follows := true, leader := q, distinct := distinct }

/-- A following instruction authorizes the aircraft behind another aircraft observed on the
movement area, operating in accordance with an undisputed direct instruction, and named
unambiguously; without observed compliance, with compliance observed before the leader entered
the movement area, behind an ambiguous leader, behind a leader whose instruction is disputed, or
behind a ground vehicle, it does not.  A following instruction behind a ground vehicle rests on a
basis outside this model: its verdict is `outside`, and the proposal has an `unknown` finding
beside the missing instruction. -/
theorem following :
    check field (traffic ++ [.compliance .traffic false] ++ gate ++ pushback ++
      [.locate .aircraft, .grant (behind .traffic true)]) .aircraft .movement =
      only .instruction ∧
    check field (traffic ++ gate ++ pushback ++ [.locate .aircraft, .grant (behind .traffic true)])
      .aircraft .movement = ok ∧
    check field (traffic.filter (· != .compliance .traffic true) ++ gate ++ pushback ++
      [.locate .aircraft, .grant (behind .traffic true)]) .aircraft .movement =
      only .instruction ∧
    check field (traffic ++ gate ++ pushback ++
      [.locate .aircraft, .grant (behind .traffic false)]) .aircraft .movement =
      only .instruction ∧
    check field (traffic ++ [.dispute .traffic .movement .instruction] ++
      gate ++ pushback ++ [.locate .aircraft, .grant (behind .traffic true)]) .aircraft
      .movement = only .instruction ∧
    check field (local3 .traffic .ramp .rampTower ++ [.enter .traffic .ramp, .locate .traffic,
      .grant (instruct .traffic .ramp), .compliance .traffic true, .enter .traffic .movement,
      .clear .traffic .ramp] ++ gate ++ pushback ++
      [.locate .aircraft, .grant (behind .traffic true)]) .aircraft .movement =
      only .instruction ∧
    check field (crews ++ [.compliance .escort true] ++ gate ++ pushback ++
      [.locate .aircraft, .grant (behind .escort true)]) .aircraft .movement =
      { only .instruction with unknown := true } ∧
    (run field (after (crews ++ [.compliance .escort true] ++ gate ++ pushback ++
      [.locate .aircraft]))).judge field (Fact.grant (behind .escort true)).act = .outside := by
  decide +kernel

/-- The aircraft follows the other aircraft onto the movement area. -/
def followed : List Fact :=
  traffic ++ gate ++ pushback ++ [.locate .aircraft, .grant (behind .traffic true),
    .enter .aircraft .movement, .clear .aircraft .ramp]

/-- A following instruction ends when its leader leaves the movement area or the leader's own
instruction ends: after the leader leaves, has its instruction withdrawn, or receives a new one,
the following aircraft is refused and is there without the evidence that it needs, and the
leader's return does not restore the following instruction. -/
theorem leader_leaves :
    check field followed .aircraft .movement = ok ∧
    lapsedAfter field followed .aircraft .movement = false ∧
    check field (followed ++ [.enter .traffic .ramp, .clear .traffic .movement]) .aircraft
      .movement = only .instruction ∧
    lapsedAfter field (followed ++ [.enter .traffic .ramp, .clear .traffic .movement])
      .aircraft .movement = true ∧
    check field (followed ++ [.revoke .traffic .movement .instruction]) .aircraft .movement =
      only .instruction ∧
    check field (followed ++ [.locate .traffic, .grant (instruct .traffic .movement)]) .aircraft
      .movement = only .instruction ∧
    check field (followed ++ [.enter .traffic .ramp, .clear .traffic .movement,
      .locate .traffic, .grant (instruct .traffic .ramp), .enter .traffic .movement,
      .clear .traffic .ramp, .compliance .traffic true]) .aircraft .movement = only .instruction := by
  decide +kernel

/-- A following instruction to `p` behind `q`, applying from the ramp. -/
def follows (p q : Party) : Grant :=
  { instruct p .ramp with follows := true, leader := q, distinct := true }

/-- The tug follows the other aircraft, which itself follows the addressed aircraft: a chained
following instruction rests on a basis outside this model. -/
def chained : List Fact :=
  onMovement ++ [.compliance .aircraft true] ++ local3 .traffic .ramp .rampTower ++
    [.enter .traffic .ramp, .locate .traffic, .grant (follows .traffic .aircraft),
      .enter .traffic .movement, .clear .traffic .ramp, .compliance .traffic true] ++ tugReady

/-- The other aircraft follows the escort vehicle, a basis outside this model. -/
def behindEscort : List Fact :=
  crews ++ [.compliance .escort true] ++ local3 .traffic .ramp .rampTower ++
    [.enter .traffic .ramp, .locate .traffic, .grant (follows .traffic .escort),
      .enter .traffic .movement, .clear .traffic .ramp, .compliance .traffic true] ++ tugReady

/-- The other aircraft follows the addressed aircraft, which was not observed operating in
accordance with its instruction. -/
def refusedChain : List Fact :=
  onMovement ++ local3 .traffic .ramp .rampTower ++
    [.enter .traffic .ramp, .locate .traffic, .grant (follows .traffic .aircraft),
      .enter .traffic .movement, .clear .traffic .ramp, .compliance .traffic true] ++ tugReady

/-- The other aircraft enters the movement area under an airport agreement, without an
instruction. -/
def agreedTraffic : List Fact :=
  local3 .traffic .ramp .rampTower ++ [.enter .traffic .ramp,
    .grant (basic .traffic .movement .agreement .airport), .enter .traffic .movement,
    .clear .traffic .ramp, .compliance .traffic true]

/-- A following instruction behind an aircraft whose latest trusted instruction is itself a
following one, whether that instruction was valid, outside this model, or refused, and one behind
an aircraft that holds an agreement without an effective instruction, rest on bases outside this
model: the verdict is `outside`, and the proposal has an `unknown` finding beside the missing
instruction.  Once the other aircraft holds a direct instruction again and is observed complying,
the tug's following instruction behind it is valid. -/
theorem chained_following :
    check field chained .traffic .movement = ok ∧
    (run field (after chained)).judge field (Fact.grant (follows .tug .traffic)).act = .outside ∧
    check field (chained ++ [.grant (follows .tug .traffic)]) .tug .movement =
      { only .instruction with unknown := true } ∧
    check field (behindEscort ++ [.grant (follows .tug .traffic)]) .tug .movement =
      { only .instruction with unknown := true } ∧
    check field (refusedChain ++ [.grant (follows .tug .traffic)]) .tug .movement =
      { only .instruction with unknown := true } ∧
    check field (agreedTraffic ++ gate ++ pushback ++
      [.locate .aircraft, .grant (behind .traffic true)]) .aircraft .movement =
      { only .instruction with unknown := true } ∧
    check field (chained ++ [.locate .traffic, .grant (instruct .traffic .movement),
      .compliance .traffic true, .grant (follows .tug .traffic)]) .tug .movement = ok := by
  decide +kernel

/-- A dispute of the leader's instruction after the following instruction was issued withholds
the following instruction until the dispute is resolved. -/
theorem leader_disputed :
    check field (followed ++ [.dispute .traffic .movement .instruction]) .aircraft .movement =
      only .instruction ∧
    lapsedAfter field (followed ++ [.dispute .traffic .movement .instruction]) .aircraft
      .movement = true ∧
    check field (followed ++ [.dispute .traffic .movement .instruction,
      .resolve .traffic .movement .instruction]) .aircraft .movement = ok := by
  decide +kernel

/-! ## Local findings, order, and binding -/

/-- The aircraft at the gate with every ramp fact; each case removes one. -/
def toRamp (perm avail ready : Bool) : List Fact :=
  gate ++ (if perm then [.grant (basic .aircraft .ramp .permission .rampTower)] else []) ++
    (if avail then [.grant (basic .aircraft .ramp .available .rampTower)] else []) ++
    (if ready then [.grant (basic .aircraft .ramp .ready .operator)] else [])

/-- Each local requirement is a finding of its own, and each comes only from its holder: the
gate's operator does not grant the ramp, and the control tower does not supply readiness. -/
theorem local_findings :
    check field (toRamp true true true) .aircraft .ramp = ok ∧
    check field (toRamp false true true) .aircraft .ramp = only .permission ∧
    check field (toRamp true false true) .aircraft .ramp = only .availability ∧
    check field (toRamp true true false) .aircraft .ramp = only .readiness ∧
    check field (gate ++ [.grant (basic .aircraft .ramp .permission .operator),
      .grant (basic .aircraft .ramp .available .rampTower),
      .grant (basic .aircraft .ramp .ready .operator)]) .aircraft .ramp = only .permission ∧
    check field (gate ++ [.grant (basic .aircraft .ramp .permission .rampTower),
      .grant (basic .aircraft .ramp .available .rampTower),
      .grant (basic .aircraft .ramp .ready .tower)]) .aircraft .ramp = only .readiness := by
  decide +kernel

/-- A ground vehicle in a safety area needs §139.329 there, with no movement instruction. -/
theorem safety_area :
    check field (tugReady ++ [.grant (basic .tug .safety .necessity .airport)]) .tug .safety =
      ok ∧
    check field tugReady .tug .safety = only .necessity := by
  decide +kernel

/-- No rule of the model authorizes an aircraft in a safety area, an aircraft on the movement
area without an operating tower, or a ground vehicle at an airport that part 139 does not
cover. -/
theorem unknown_findings :
    check field (gate ++ pushback) .aircraft .safety = only .unknown ∧
    check { field with tower := false } (gate ++ pushback) .aircraft .movement = only .unknown ∧
    check { field with covered := false } (tugReady ++ [.grant (instruct .tug .ramp)]) .tug
      .movement = only .unknown := by
  decide +kernel

/-- Without an operating tower, prearranged signs or signals or two-way radio control a
pedestrian or ground vehicle under §139.329(d), no tower instruction is required, and an escort
is no control. -/
theorem without_tower :
    check { field with tower := false }
      [.trained .crew true, .grant (basic .crew .movement .necessity .airport),
        .grant (basic .crew .movement .signals .airport)] .crew .movement = ok ∧
    check { field with tower := false }
      [.trained .crew true, .grant (basic .crew .movement .necessity .airport)] .crew
      .movement = only .control ∧
    check { field with tower := false }
      [.trained .crew true, .radio .crew, .grant (basic .crew .movement .necessity .airport)]
      .crew .movement = ok ∧
    check { field with tower := false } crews .crew .movement = only .control := by
  decide +kernel

/-- An instruction before the tower determined the party's position confers nothing, and one
issued after the aircraft entered without one does not resolve that entry: the entry stays
unresolved until the aircraft is observed clear, although the instruction gives the evidence for
the aircraft's presence from its issue. -/
theorem out_of_order :
    check field ([.grant (instruct .tug .ramp)] ++ tugReady) .tug .movement =
      only .instruction ∧
    lapsedAfter field (gate ++ pushback ++ [.enter .aircraft .movement, .locate .aircraft,
      .grant (instruct .aircraft .ramp)]) .aircraft .movement = false ∧
    ((run field (after (gate ++ pushback ++ [.enter .aircraft .movement, .locate .aircraft,
      .grant (instruct .aircraft .ramp)]))).cell .aircraft .movement).unresolved = true := by
  decide +kernel

/-- Authority bound to another party, place, item, or issuer confers nothing: an instruction to
the tug, an instruction for a safety area, a conditional instruction, an instruction from the ramp
tower, and a ramp permission from the control tower. -/
theorem other_bindings :
    check field (gate ++ pushback ++ [.locate .aircraft, .grant (instruct .tug .ramp)]) .aircraft
      .movement = only .instruction ∧
    check field (gate ++ pushback ++ [.locate .aircraft,
      .grant { instruct .aircraft .ramp with place := .safety }]) .aircraft .movement =
      only .instruction ∧
    check field (gate ++ pushback ++ [.locate .aircraft,
      .grant { instruct .aircraft .ramp with conditional := true }]) .aircraft .movement =
      only .instruction ∧
    check field (gate ++ pushback ++ [.locate .aircraft,
      .grant { instruct .aircraft .ramp with source := .rampTower }]) .aircraft .movement =
      only .instruction ∧
    check field (gate ++ [.grant (basic .aircraft .ramp .permission .tower),
      .grant (basic .aircraft .ramp .available .rampTower),
      .grant (basic .aircraft .ramp .ready .operator)]) .aircraft .ramp = only .permission := by
  decide +kernel

/-- An entry onto the ramp without local evidence is unresolved, and the aircraft stays on the
ramp without the evidence that it needs until it is observed clear.  A re-observation of the
aircraft on the movement area after its instruction was withdrawn is no new entry. -/
theorem ramp_entry :
    Unresolved field (after (gate ++ [.enter .aircraft .ramp, .clear .aircraft .parking]))
      .aircraft .ramp ∧
    lapsedAfter field (gate ++ [.enter .aircraft .ramp, .clear .aircraft .parking]) .aircraft
      .ramp = true ∧
    evidenced field (after (gate ++ pushback ++ taxiOut ++
      [.revoke .aircraft .movement .instruction, .enter .aircraft .movement])) = true :=
  ⟨((run_represents field _).unresolved _ _).mp (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

end Demos.ATC.Apron.Cases
