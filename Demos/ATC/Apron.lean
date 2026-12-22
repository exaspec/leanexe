module

public import Demos.ATC.ApronSpec

@[expose] public section

/-! The executable checker, built from per-key functions.  The host keeps a board: a cell for each
party and place, and a status for each party.  For each fact it computes the verdict of a grant
(`verdict`) and the findings of an entry (`findings`), then applies `cellStep` to every cell and
`statusStep` to every status (`apply`).  A proposal reads the findings of one party and place, with
the escort's view at that place (`decide`), and records nothing. -/

namespace Demos.ATC.Apron

/-- A Boolean for each place. -/
structure Places where
  outside : Bool
  parking : Bool
  ramp : Bool
  movement : Bool
  safety : Bool
  deriving DecidableEq, Repr, Inhabited

def Places.has (s : Places) : Place → Bool
  | .outside => s.outside
  | .parking => s.parking
  | .ramp => s.ramp
  | .movement => s.movement
  | .safety => s.safety

def Places.put (s : Places) (pl : Place) (v : Bool) : Places :=
  match pl with
  | .outside => { s with outside := v }
  | .parking => { s with parking := v }
  | .ramp => { s with ramp := v }
  | .movement => { s with movement := v }
  | .safety => { s with safety := v }

/-- What the board knows about one party: two-way radio, current training, a position that the
tower determined, and where the party is. -/
structure Status where
  radio : Bool
  trained : Bool
  located : Bool
  present : Places
  deriving DecidableEq, Repr, Inhabited

def Items.mark (s : Items) (i : Item) (v : Bool) : Items :=
  match i with
  | .instruction => { s with instruction := v }
  | .agreement => { s with agreement := v }
  | .permission => { s with permission := v }
  | .available => { s with available := v }
  | .ready => { s with ready := v }
  | .necessity => { s with necessity := v }
  | .escort => { s with escort := v }
  | .measures => { s with measures := v }
  | .impractical => { s with impractical := v }
  | .signals => { s with signals := v }
  | .positive => { s with positive := v }

/-- The items after an exit: only those that the airport lets last remain. -/
def Items.keep (s : Items) (a : Airport) : Items :=
  ⟨false, s.agreement && a.lasting.agreement, s.permission && a.lasting.permission,
    s.available && a.lasting.available, s.ready && a.lasting.ready,
    s.necessity && a.lasting.necessity, s.escort && a.lasting.escort,
    s.measures && a.lasting.measures, s.impractical && a.lasting.impractical,
    s.signals && a.lasting.signals, s.positive && a.lasting.positive⟩

/-- What the board knows about one party at one place: an unresolved entry, the items in effect,
the items in dispute, the terms of the movement instruction, whether no event of its leader has
ended a following instruction since its issue, accompaniment, observed compliance, whether the
latest trusted movement instruction is a following one, and whether it rests on a basis outside
this model. -/
structure Cell where
  unresolved : Bool
  on : Items
  contested : Items
  terms : Terms
  steady : Bool
  accompanied : Bool
  complies : Bool
  following : Bool
  foreign : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The kinds of fact. -/
inductive Kind where
  | enter
  | clear
  | grant
  | revoke
  | resolve
  | dispute
  | radio
  | trained
  | loseRadio
  | loseEscort
  | accompany
  | locate
  | compliance
  deriving DecidableEq, Repr, Inhabited

/-- A fact as one record: its kind, its party, place, and item, its grant, and a report's value.
Fields that the kind does not use hold their defaults. -/
structure Act where
  kind : Kind
  party : Party
  place : Place
  item : Item
  grant : Grant
  current : Bool
  deriving DecidableEq, Repr, Inhabited

def Fact.act : Fact → Act
  | .enter p pl => ⟨.enter, p, pl, default, default, false⟩
  | .clear p pl => ⟨.clear, p, pl, default, default, false⟩
  | .grant g => ⟨.grant, default, default, default, g, false⟩
  | .revoke p pl i => ⟨.revoke, p, pl, i, default, false⟩
  | .resolve p pl i => ⟨.resolve, p, pl, i, default, false⟩
  | .dispute p pl i => ⟨.dispute, p, pl, i, default, false⟩
  | .radio p => ⟨.radio, p, default, default, default, false⟩
  | .trained p v => ⟨.trained, p, default, default, default, v⟩
  | .loseRadio p => ⟨.loseRadio, p, default, default, default, false⟩
  | .loseEscort p => ⟨.loseEscort, p, default, default, default, false⟩
  | .accompany p pl => ⟨.accompany, p, pl, default, default, false⟩
  | .locate p => ⟨.locate, p, default, default, default, false⟩
  | .compliance p v => ⟨.compliance, p, default, default, default, v⟩

/-- The verdict on a grant: untrusted; trusted, but a following instruction on a basis outside
this model (`Outside`); trusted, but a following instruction whose aircraft leader fails the other
checks of `Leads`; or valid. -/
inductive Verdict where
  | untrusted
  | outside
  | refused
  | valid
  deriving DecidableEq, Repr, Inhabited

def inForce (c : Cell) (i : Item) : Bool := c.on.get i && !c.contested.get i

/-- The checks of `Trusted`, with `located` whether the tower determined the position of the
grant's party. -/
def trusted (a : Airport) (g : Grant) (located : Bool) : Bool :=
  match g.item with
  | .instruction =>
    g.place == .movement && g.source == .tower && (g.medium == .radio || g.medium == .light) &&
      !g.conditional && located && (!a.checks.member g.party || (g.proceed && g.holds))
  | .agreement => g.place == .movement && g.source == .airport
  | .permission =>
    g.source != .tower &&
      ((g.place == .parking && g.source == a.gate) || (g.place == .ramp && g.source == a.ramp))
  | .available =>
    g.source != .tower &&
      ((g.place == .parking && g.source == a.gate) || (g.place == .ramp && g.source == a.ramp))
  | .ready =>
    g.source != .tower && g.source == a.readiness && (g.place == .parking || g.place == .ramp)
  | .measures => g.source == .administrator && (g.place == .movement || g.place == .safety)
  | .positive => g.source == .tower && g.place == .movement
  | .escort => g.source == a.assignments && (g.place == .movement || g.place == .safety)
  | .impractical =>
    g.source == a.impracticality && (g.place == .movement || g.place == .safety)
  | _ => g.source == .airport && (g.place == .movement || g.place == .safety)

/-- The checks of `Leads`, with `here` whether the leader is on the movement area and `leader` its
cell there. -/
def leads (g : Grant) (here : Bool) (leader : Cell) : Bool :=
  g.leader != g.party && g.leader.flies && g.distinct && here && leader.on.instruction &&
    !leader.terms.follows && !leader.contested.instruction && leader.complies

def verdict (a : Airport) (g : Grant) (located here : Bool) (leader : Cell) : Verdict :=
  if trusted a g located then
    if g.item == .instruction && g.follows then
      if !g.leader.flies || leader.following ||
          (!leader.on.instruction && inForce leader .agreement) then .outside
      else if leads g here leader then .valid
      else .refused
    else .valid
  else .untrusted

/-- The cell of `p` at `pl` after the act `x`, with `here` whether `p` was in `pl`, `v` the
verdict of a grant, and `clean` whether the findings of an entry were clean.  An entry of `p`
records an unresolved entry when `p` was absent and the findings were not clean.  An exit ends the
unresolved entry, the items that do not last, the movement instruction with its marks, the
accompaniment, and on the movement area the compliance.  The escort's entry or exit ends every
accompaniment at its place, and an entry of `p` onto the movement area ends its compliance.  A
trusted grant replaces the item and lifts its dispute and, for a movement instruction, records its
terms when it is valid, whether it is a following one, and whether its basis is outside this
model; an untrusted grant or an unverified claim disputes the item; any grant of a movement
instruction ends the compliance.  A withdrawal ends the item and, for a movement instruction, its
marks and the compliance; a resolution lifts a dispute.  Reports of accompaniment, of its loss,
and of compliance set and clear their flags.  A departure of a leader from the movement area or an
end of its instruction ends the following instructions behind it. -/
def cellStep (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool) (x : Act)
    (v : Verdict) (clean : Bool) : Cell :=
  match x.kind with
  | .enter =>
    { c with
      unresolved := if x.party = p ∧ x.place = pl then c.unresolved || (!here && !clean)
        else c.unresolved
      accompanied := if x.party = .escort ∧ x.place = pl then false else c.accompanied
      complies := if x.party = p ∧ x.place = .movement ∧ pl = .movement then false
        else c.complies }
  | .clear =>
    { c with
      unresolved := if x.party = p ∧ x.place = pl then false else c.unresolved
      on := if x.party = p ∧ x.place = pl then c.on.keep a else c.on
      following := if x.party = p ∧ x.place = pl then false else c.following
      foreign := if x.party = p ∧ x.place = pl then false else c.foreign
      accompanied := if x.place = pl ∧ (x.party = p ∨ x.party = .escort) then false
        else c.accompanied
      complies := if x.party = p ∧ x.place = pl ∧ pl = .movement then false else c.complies
      steady := if x.place = .movement ∧ pl = .movement ∧ c.terms.leader = x.party then false
        else c.steady }
  | .grant =>
    let g := x.grant
    { c with
      on := if g.party = p ∧ g.place = pl then
          (if v = .untrusted then c.on else c.on.mark g.item (v == .valid))
        else c.on
      contested := if g.party = p ∧ g.place = pl then c.contested.mark g.item (v == .untrusted)
        else c.contested
      terms := if g.party = p ∧ g.place = pl ∧ g.item = .instruction ∧ v = .valid then g.terms
        else c.terms
      steady := if g.party = p ∧ g.place = pl ∧ g.item = .instruction ∧ v = .valid then true
        else if g.item = .instruction ∧ g.place = .movement ∧ pl = .movement ∧
            c.terms.leader = g.party ∧ (v = .outside ∨ v = .refused ∨ v = .valid) then false
        else c.steady
      complies := if g.party = p ∧ g.place = pl ∧ g.item = .instruction ∧ pl = .movement then
          false
        else c.complies
      following := if g.party = p ∧ g.place = pl ∧ g.item = .instruction then
          (if v = .untrusted then c.following else g.follows)
        else c.following
      foreign := if g.party = p ∧ g.place = pl ∧ g.item = .instruction then
          (if v = .untrusted then c.foreign else v == .outside)
        else c.foreign }
  | .revoke =>
    { c with
      on := if x.party = p ∧ x.place = pl then c.on.mark x.item false else c.on
      complies := if x.party = p ∧ x.place = pl ∧ x.item = .instruction ∧ pl = .movement then
          false
        else c.complies
      following := if x.party = p ∧ x.place = pl ∧ x.item = .instruction then false
        else c.following
      foreign := if x.party = p ∧ x.place = pl ∧ x.item = .instruction then false
        else c.foreign
      steady := if x.item = .instruction ∧ x.place = .movement ∧ pl = .movement ∧
          c.terms.leader = x.party then false
        else c.steady }
  | .resolve =>
    { c with
      contested := if x.party = p ∧ x.place = pl then c.contested.mark x.item false
        else c.contested }
  | .dispute =>
    { c with
      contested := if x.party = p ∧ x.place = pl then c.contested.mark x.item true
        else c.contested }
  | .loseEscort =>
    { c with accompanied := if x.party = p then false else c.accompanied }
  | .accompany =>
    { c with accompanied := if x.party = p ∧ x.place = pl then true else c.accompanied }
  | .compliance =>
    { c with complies := if x.party = p ∧ pl = .movement then x.current else c.complies }
  | _ => c

/-- The status of `p` after the act `x`. -/
def statusStep (p : Party) (s : Status) (x : Act) : Status :=
  if x.party = p then
    match x.kind with
    | .enter => { s with located := false, present := s.present.put x.place true }
    | .clear => { s with located := false, present := s.present.put x.place false }
    | .radio => { s with radio := true }
    | .trained => { s with trained := x.current }
    | .loseRadio => { s with radio := false }
    | .locate => { s with located := true }
    | _ => s
  else s

/-- The findings of a proposal, one flag for each. -/
structure Findings where
  permission : Bool
  availability : Bool
  readiness : Bool
  instruction : Bool
  procedures : Bool
  necessity : Bool
  training : Bool
  control : Bool
  escortAuthority : Bool
  escortTraining : Bool
  unknown : Bool
  deriving DecidableEq, Repr, Inhabited

def Findings.get (f : Findings) : Finding → Bool
  | .permission => f.permission
  | .availability => f.availability
  | .readiness => f.readiness
  | .instruction => f.instruction
  | .procedures => f.procedures
  | .necessity => f.necessity
  | .training => f.training
  | .control => f.control
  | .escortAuthority => f.escortAuthority
  | .escortTraining => f.escortTraining
  | .unknown => f.unknown

/-- No finding. -/
def Findings.clean (f : Findings) : Bool :=
  !(f.permission || f.availability || f.readiness || f.instruction || f.procedures ||
    f.necessity || f.training || f.control || f.escortAuthority || f.escortTraining || f.unknown)

/-- No finding other than training. -/
def Findings.ready (f : Findings) : Bool :=
  !(f.permission || f.availability || f.readiness || f.instruction || f.procedures ||
    f.necessity || f.control || f.escortAuthority || f.escortTraining || f.unknown)

/-- What a proposal needs to know about the escort at the place: whether its own requirements
other than training hold, its radio, its training, and its presence there. -/
structure Escort where
  ready : Bool
  radio : Bool
  trained : Bool
  here : Bool
  deriving DecidableEq, Repr, Inhabited

def measured (c : Cell) : Bool := inForce c .measures && inForce c .impractical

def controlled (a : Airport) (p : Party) (c : Cell) (s : Status) (e : Escort) : Bool :=
  if a.tower then
    s.radio || (p != .escort && inForce c .escort && c.accompanied && e.radio && e.here) ||
      measured c
  else s.radio || inForce c .signals

/-- The checks of `Instructed` from the cell of `p` on the movement area, its status, and whether
the instruction of the leader of a following instruction is in dispute. -/
def instructed (a : Airport) (p : Party) (c : Cell) (s : Status) (disputed : Bool) : Bool :=
  (inForce c .instruction && (s.present.has c.terms.scope || s.present.movement) &&
      (!c.terms.follows || (c.steady && !disputed)) &&
      (!a.checks.member p || inForce c .positive)) ||
    (!a.checks.member p && inForce c .agreement)

/-- The local requirements apply to the use of `place` by `p`. -/
def nonmovement (a : Airport) (p : Party) (place : Place) : Bool :=
  a.localUse.member p && (place == .parking || place == .ramp)

/-- §139.329 governs the entry of `p` into `place`. -/
def regulated (a : Airport) (p : Party) (place : Place) : Bool :=
  !p.flies && (place == .movement || place == .safety) && a.covered

/-- `p` relies on the escort for control. -/
def uses (a : Airport) (p : Party) (place : Place) (c : Cell) (s : Status) : Bool :=
  regulated a p place && a.tower && p != .escort && inForce c .escort && !s.radio &&
    !measured c

/-- No rule of the model authorizes the entry. -/
def unknown (a : Airport) (p : Party) (place : Place) : Bool :=
  (p.flies && (place == .safety || (place == .movement && !a.tower))) ||
    (!p.flies && (place == .movement || place == .safety) && !a.covered)

/-- The findings of the entry of `p` into `place` from its cell there, its status, the escort's
view at that place, and whether the instruction of its leader is in dispute. -/
def findings (a : Airport) (p : Party) (place : Place) (c : Cell) (s : Status) (e : Escort)
    (disputed : Bool) : Findings :=
  { permission := nonmovement a p place && !inForce c .permission
    availability := nonmovement a p place && !inForce c .available
    readiness := nonmovement a p place && !inForce c .ready
    instruction := place == .movement && a.tower && !instructed a p c s disputed
    procedures := regulated a p place && !a.procedures
    necessity := regulated a p place && !inForce c .necessity
    training := regulated a p place && !s.trained
    control := regulated a p place && !controlled a p c s e
    escortAuthority := uses a p place c s && !e.ready
    escortTraining := uses a p place c s && !e.trained
    unknown := unknown a p place ||
      (place == .movement && a.tower && !instructed a p c s disputed && c.foreign) }

/-- The board: a cell for each party and place, and a status for each party. -/
structure Board where
  cell : Party → Place → Cell
  status : Party → Status

def Board.empty : Board := ⟨fun _ _ => default, fun _ => default⟩

/-- Whether the instruction of the leader named in the cell of `p` at `place` is in dispute. -/
def Board.disputed (b : Board) (p : Party) (place : Place) : Bool :=
  (b.cell (b.cell p place).terms.leader .movement).contested.instruction

/-- The escort's view at `place` from its cell and status there and whether the instruction of
its own leader is in dispute: its own findings, with any view of an escort of its own, which no
requirement of the escort reads. -/
def escortAt (a : Airport) (place : Place) (c : Cell) (s : Status) (disputed : Bool) : Escort :=
  ⟨(findings a .escort place c s ⟨false, false, false, false⟩ disputed).ready, s.radio, s.trained,
    s.present.has place⟩

/-- The escort's view at `place` on the board. -/
def Board.escort (a : Airport) (b : Board) (place : Place) : Escort :=
  escortAt a place (b.cell .escort place) (b.status .escort) (b.disputed .escort place)

/-- The findings of the entry of `p` into `place` on the board. -/
def decide (a : Airport) (b : Board) (p : Party) (place : Place) : Findings :=
  findings a p place (b.cell p place) (b.status p) (b.escort a place) (b.disputed p place)

/-- The verdict that the host computes for an act: the verdict of a grant, and `untrusted` for
any other act. -/
def Board.judge (a : Airport) (b : Board) (x : Act) : Verdict :=
  if x.kind = .grant then
    verdict a x.grant (b.status x.grant.party).located (b.status x.grant.leader).present.movement
      (b.cell x.grant.leader .movement)
  else .untrusted

/-- Whether the findings of an entry were clean, and `false` for any other act. -/
def Board.entered (a : Airport) (b : Board) (x : Act) : Bool :=
  if x.kind = .enter then (decide a b x.party x.place).clean else false

/-- The host procedure for one act: the verdict and the cleanliness from the board before it,
then `cellStep` on every cell and `statusStep` on every status. -/
def apply (a : Airport) (b : Board) (x : Act) : Board :=
  let v := b.judge a x
  let clean := b.entered a x
  ⟨fun q r => cellStep a q r (b.cell q r) ((b.status q).present.has r) x v clean,
    fun q => statusStep q (b.status q) x⟩

/-- The board after one fact. -/
def step (a : Airport) (b : Board) (f : Fact) : Board := apply a b f.act

/-- The board after a history, newest first. -/
def run (a : Airport) : List Fact → Board
  | [] => Board.empty
  | f :: h => step a (run a h) f

/-- `p` is in `place` and the findings of its entry there are not clean now. -/
def lapsed (a : Airport) (b : Board) (p : Party) (place : Place) : Bool :=
  (b.status p).present.has place && !(decide a b p place).clean

/-- Every observed entry of the history had the evidence that it needed when it happened; a
re-observation of a party where it already was is no entry. -/
def evidenced (a : Airport) : List Fact → Bool
  | [] => true
  | .enter p place :: h =>
    (((run a h).status p).present.has place || (decide a (run a h) p place).clean) &&
      evidenced a h
  | _ :: h => evidenced a h

end Demos.ATC.Apron
