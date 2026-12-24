module

public import Demos.ATC.ApronCases

@[expose] public section

/-! The apron checker on machine words.  The host keeps a word board: the words of a cell for each
party and place and the words of a status for each party.  The calls take words:
`grantVerdict` gives the verdict of a grant, `escortView` the escort's view at a place, `proposal`
the findings of an entry, `updateCell` the next words of one cell, and `updateStatus` the next
words of one status.  Each call checks the whole word of every tag and flag and the canonical
form of a fact before it decodes, returns a code of its own for malformed words, and otherwise
computes the source functions of `Demos/ATC/Apron.lean` on the decoded values.
`WordBoard.apply` is the host procedure for one fact: the verdict and the cleanliness of an entry
from the board before the fact, then `updateCell` on every cell and `updateStatus` on every
status.

| Word | Values |
|---|---|
| party | 0 aircraft, 1 traffic, 2 tug, 3 escort, 4 inspection, 5 crew |
| place | 0 outside, 1 parking, 2 ramp, 3 movement, 4 safety |
| item | 0 instruction, 1 agreement, 2 permission, 3 available, 4 ready, 5 necessity, 6 escort, |
| | 7 measures, 8 impractical, 9 signals, 10 positive |
| source | 0 tower, 1 ramp tower, 2 airport, 3 operator, 4 administrator |
| medium | 0 radio, 1 light, 2 other |
| kind | 0 enter, 1 clear, 2 grant, 3 revoke, 4 resolve, 5 dispute, 6 radio, 7 trained, |
| | 8 loseRadio, 9 loseEscort, 10 accompany, 11 locate, 12 compliance |
| verdict | 0 untrusted, 1 outside, 2 refused, 3 valid |
| flag | 0 false, 1 true |

The `current` word reports training at kind 7 and evidence of compliance at kind 12.  A value
of 0 at kind 12 ends reliance on the last observation for a new following instruction.  The
other kinds require `current` to be 0.

| Code | Meaning |
|---|---|
| 0 | the words were well formed and the result is the source function's |
| 1 | malformed airport words |
| 2 | malformed party or place word |
| 3 | malformed cell words |
| 4 | malformed status words |
| 5 | malformed fact words: a tag or flag out of range, the grant's words among them, or a |
| | field that the fact's kind does not use that is not 0 |
| 6 | malformed grant words of `grantVerdict` |
| 7 | malformed escort view words |
| 8 | malformed flag word |
| 9 | malformed verdict word |

On malformed words `grantVerdict` returns the verdict 0 (untrusted), `escortView` an empty
view, `proposal` every finding, and `updateCell` and `updateStatus` the cell or status words as
received. -/

namespace Demos.ATC.Apron

/-! ## Words of the enumerations -/

def partyWord : Party → UInt64
  | .aircraft => 0
  | .traffic => 1
  | .tug => 2
  | .escort => 3
  | .inspection => 4
  | .crew => 5

def partyOf (w : UInt64) : Party :=
  if w = 0 then .aircraft else if w = 1 then .traffic else if w = 2 then .tug
  else if w = 3 then .escort else if w = 4 then .inspection else .crew

def placeWord : Place → UInt64
  | .outside => 0
  | .parking => 1
  | .ramp => 2
  | .movement => 3
  | .safety => 4

def placeOf (w : UInt64) : Place :=
  if w = 0 then .outside else if w = 1 then .parking else if w = 2 then .ramp
  else if w = 3 then .movement else .safety

def itemWord : Item → UInt64
  | .instruction => 0
  | .agreement => 1
  | .permission => 2
  | .available => 3
  | .ready => 4
  | .necessity => 5
  | .escort => 6
  | .measures => 7
  | .impractical => 8
  | .signals => 9
  | .positive => 10

def itemOf (w : UInt64) : Item :=
  if w = 0 then .instruction else if w = 1 then .agreement else if w = 2 then .permission
  else if w = 3 then .available else if w = 4 then .ready else if w = 5 then .necessity
  else if w = 6 then .escort else if w = 7 then .measures else if w = 8 then .impractical
  else if w = 9 then .signals else .positive

def sourceWord : Source → UInt64
  | .tower => 0
  | .rampTower => 1
  | .airport => 2
  | .operator => 3
  | .administrator => 4

def sourceOf (w : UInt64) : Source :=
  if w = 0 then .tower else if w = 1 then .rampTower else if w = 2 then .airport
  else if w = 3 then .operator else .administrator

def mediumWord : Medium → UInt64
  | .radio => 0
  | .light => 1
  | .other => 2

def mediumOf (w : UInt64) : Medium := if w = 0 then .radio else if w = 1 then .light else .other

def kindWord : Kind → UInt64
  | .enter => 0
  | .clear => 1
  | .grant => 2
  | .revoke => 3
  | .resolve => 4
  | .dispute => 5
  | .radio => 6
  | .trained => 7
  | .loseRadio => 8
  | .loseEscort => 9
  | .accompany => 10
  | .locate => 11
  | .compliance => 12

def kindOf (w : UInt64) : Kind :=
  if w = 0 then .enter else if w = 1 then .clear else if w = 2 then .grant
  else if w = 3 then .revoke else if w = 4 then .resolve else if w = 5 then .dispute
  else if w = 6 then .radio else if w = 7 then .trained else if w = 8 then .loseRadio
  else if w = 9 then .loseEscort else if w = 10 then .accompany else if w = 11 then .locate
  else .compliance

def verdictWord : Verdict → UInt64
  | .untrusted => 0
  | .outside => 1
  | .refused => 2
  | .valid => 3

def verdictOf (w : UInt64) : Verdict :=
  if w = 0 then .untrusted else if w = 1 then .outside else if w = 2 then .refused else .valid

def bit (b : Bool) : UInt64 := if b then 1 else 0

def flagOf (w : UInt64) : Bool := w == 1

/-! ## Words of the records -/

structure ItemsWords where
  instruction : UInt64
  agreement : UInt64
  permission : UInt64
  available : UInt64
  ready : UInt64
  necessity : UInt64
  escort : UInt64
  measures : UInt64
  impractical : UInt64
  signals : UInt64
  positive : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeItems (s : Items) : ItemsWords :=
  ⟨bit s.instruction, bit s.agreement, bit s.permission, bit s.available, bit s.ready,
    bit s.necessity, bit s.escort, bit s.measures, bit s.impractical, bit s.signals,
    bit s.positive⟩

def itemsOf (w : ItemsWords) : Items :=
  ⟨flagOf w.instruction, flagOf w.agreement, flagOf w.permission, flagOf w.available,
    flagOf w.ready, flagOf w.necessity, flagOf w.escort, flagOf w.measures, flagOf w.impractical,
    flagOf w.signals, flagOf w.positive⟩

def sameItems (x y : ItemsWords) : Bool :=
  x.instruction == y.instruction && x.agreement == y.agreement &&
    x.permission == y.permission && x.available == y.available && x.ready == y.ready &&
    x.necessity == y.necessity && x.escort == y.escort && x.measures == y.measures &&
    x.impractical == y.impractical && x.signals == y.signals && x.positive == y.positive

structure PartiesWords where
  aircraft : UInt64
  traffic : UInt64
  tug : UInt64
  escort : UInt64
  inspection : UInt64
  crew : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeParties (s : Parties) : PartiesWords :=
  ⟨bit s.aircraft, bit s.traffic, bit s.tug, bit s.escort, bit s.inspection, bit s.crew⟩

def partiesOf (w : PartiesWords) : Parties :=
  ⟨flagOf w.aircraft, flagOf w.traffic, flagOf w.tug, flagOf w.escort, flagOf w.inspection,
    flagOf w.crew⟩

def sameParties (x y : PartiesWords) : Bool :=
  x.aircraft == y.aircraft && x.traffic == y.traffic && x.tug == y.tug &&
    x.escort == y.escort && x.inspection == y.inspection && x.crew == y.crew

structure PlacesWords where
  outside : UInt64
  parking : UInt64
  ramp : UInt64
  movement : UInt64
  safety : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodePlaces (s : Places) : PlacesWords :=
  ⟨bit s.outside, bit s.parking, bit s.ramp, bit s.movement, bit s.safety⟩

def placesOf (w : PlacesWords) : Places :=
  ⟨flagOf w.outside, flagOf w.parking, flagOf w.ramp, flagOf w.movement, flagOf w.safety⟩

def samePlaces (x y : PlacesWords) : Bool :=
  x.outside == y.outside && x.parking == y.parking && x.ramp == y.ramp &&
    x.movement == y.movement && x.safety == y.safety

/-- The word of `s` for `pl`. -/
def PlacesWords.at (s : PlacesWords) : Place → UInt64
  | .outside => s.outside
  | .parking => s.parking
  | .ramp => s.ramp
  | .movement => s.movement
  | .safety => s.safety

structure TermsWords where
  follows : UInt64
  leader : UInt64
  scope : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeTerms (t : Terms) : TermsWords := ⟨bit t.follows, partyWord t.leader, placeWord t.scope⟩

def termsOf (w : TermsWords) : Terms := ⟨flagOf w.follows, partyOf w.leader, placeOf w.scope⟩

def sameTerms (x y : TermsWords) : Bool :=
  x.follows == y.follows && x.leader == y.leader && x.scope == y.scope

structure GrantWords where
  party : UInt64
  place : UInt64
  item : UInt64
  source : UInt64
  medium : UInt64
  conditional : UInt64
  follows : UInt64
  leader : UInt64
  distinct : UInt64
  proceed : UInt64
  holds : UInt64
  scope : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeGrant (g : Grant) : GrantWords :=
  ⟨partyWord g.party, placeWord g.place, itemWord g.item, sourceWord g.source,
    mediumWord g.medium, bit g.conditional, bit g.follows, partyWord g.leader, bit g.distinct,
    bit g.proceed, bit g.holds, placeWord g.scope⟩

def grantOf (w : GrantWords) : Grant :=
  ⟨partyOf w.party, placeOf w.place, itemOf w.item, sourceOf w.source, mediumOf w.medium,
    flagOf w.conditional, flagOf w.follows, partyOf w.leader, flagOf w.distinct,
    flagOf w.proceed, flagOf w.holds, placeOf w.scope⟩

def sameGrant (x y : GrantWords) : Bool :=
  x.party == y.party && x.place == y.place && x.item == y.item && x.source == y.source &&
    x.medium == y.medium && x.conditional == y.conditional && x.follows == y.follows &&
    x.leader == y.leader && x.distinct == y.distinct && x.proceed == y.proceed &&
    x.holds == y.holds && x.scope == y.scope

structure AirportWords where
  covered : UInt64
  tower : UInt64
  procedures : UInt64
  gate : UInt64
  ramp : UInt64
  readiness : UInt64
  assignments : UInt64
  impracticality : UInt64
  lasting : ItemsWords
  checks : PartiesWords
  localUse : PartiesWords
  deriving DecidableEq, Repr, Inhabited

def encodeAirport (a : Airport) : AirportWords :=
  ⟨bit a.covered, bit a.tower, bit a.procedures, sourceWord a.gate, sourceWord a.ramp,
    sourceWord a.readiness, sourceWord a.assignments, sourceWord a.impracticality,
    encodeItems a.lasting, encodeParties a.checks, encodeParties a.localUse⟩

def airportOf (w : AirportWords) : Airport :=
  ⟨flagOf w.covered, flagOf w.tower, flagOf w.procedures, sourceOf w.gate, sourceOf w.ramp,
    sourceOf w.readiness, sourceOf w.assignments, sourceOf w.impracticality, itemsOf w.lasting,
    partiesOf w.checks, partiesOf w.localUse⟩

def sameAirport (x y : AirportWords) : Bool :=
  x.covered == y.covered && x.tower == y.tower && x.procedures == y.procedures &&
    x.gate == y.gate && x.ramp == y.ramp && x.readiness == y.readiness &&
    x.assignments == y.assignments && x.impracticality == y.impracticality &&
    sameItems x.lasting y.lasting && sameParties x.checks y.checks &&
    sameParties x.localUse y.localUse

structure StatusWords where
  radio : UInt64
  trained : UInt64
  located : UInt64
  present : PlacesWords
  deriving DecidableEq, Repr, Inhabited

def encodeStatus (s : Status) : StatusWords :=
  ⟨bit s.radio, bit s.trained, bit s.located, encodePlaces s.present⟩

def statusOf (w : StatusWords) : Status :=
  ⟨flagOf w.radio, flagOf w.trained, flagOf w.located, placesOf w.present⟩

def sameStatus (x y : StatusWords) : Bool :=
  x.radio == y.radio && x.trained == y.trained && x.located == y.located &&
    samePlaces x.present y.present

structure CellWords where
  unresolved : UInt64
  on : ItemsWords
  contested : ItemsWords
  terms : TermsWords
  steady : UInt64
  accompanied : UInt64
  complies : UInt64
  following : UInt64
  foreign : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeCell (c : Cell) : CellWords :=
  ⟨bit c.unresolved, encodeItems c.on, encodeItems c.contested, encodeTerms c.terms,
    bit c.steady, bit c.accompanied, bit c.complies, bit c.following, bit c.foreign⟩

def cellOf (w : CellWords) : Cell :=
  ⟨flagOf w.unresolved, itemsOf w.on, itemsOf w.contested, termsOf w.terms, flagOf w.steady,
    flagOf w.accompanied, flagOf w.complies, flagOf w.following, flagOf w.foreign⟩

def sameCell (x y : CellWords) : Bool :=
  x.unresolved == y.unresolved && sameItems x.on y.on && sameItems x.contested y.contested &&
    sameTerms x.terms y.terms && x.steady == y.steady && x.accompanied == y.accompanied &&
    x.complies == y.complies && x.following == y.following && x.foreign == y.foreign

structure ActWords where
  kind : UInt64
  party : UInt64
  place : UInt64
  item : UInt64
  grant : GrantWords
  current : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeAct (x : Act) : ActWords :=
  ⟨kindWord x.kind, partyWord x.party, placeWord x.place, itemWord x.item, encodeGrant x.grant,
    bit x.current⟩

def actOf (w : ActWords) : Act :=
  ⟨kindOf w.kind, partyOf w.party, placeOf w.place, itemOf w.item, grantOf w.grant,
    flagOf w.current⟩

def sameAct (x y : ActWords) : Bool :=
  x.kind == y.kind && x.party == y.party && x.place == y.place && x.item == y.item &&
    sameGrant x.grant y.grant && x.current == y.current

/-- The grant of an act whose kind uses none. -/
@[inline] def blankGrant : Grant :=
  ⟨.aircraft, .outside, .instruction, .tower, .radio, false, false, .aircraft, false, false,
    false, .outside⟩

/-- The act with every field that its kind does not use set to its first value. -/
def normAct (x : Act) : Act :=
  if x.kind = .grant then ⟨.grant, .aircraft, .outside, .instruction, x.grant, false⟩
  else if x.kind = .enter ∨ x.kind = .clear ∨ x.kind = .accompany then
    ⟨x.kind, x.party, x.place, .instruction, blankGrant, false⟩
  else if x.kind = .revoke ∨ x.kind = .resolve ∨ x.kind = .dispute then
    ⟨x.kind, x.party, x.place, x.item, blankGrant, false⟩
  else if x.kind = .trained ∨ x.kind = .compliance then
    ⟨x.kind, x.party, .outside, .instruction, blankGrant, x.current⟩
  else ⟨x.kind, x.party, .outside, .instruction, blankGrant, false⟩

structure EscortWords where
  ready : UInt64
  radio : UInt64
  trained : UInt64
  here : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeEscort (e : Escort) : EscortWords := ⟨bit e.ready, bit e.radio, bit e.trained, bit e.here⟩

def escortOf (w : EscortWords) : Escort :=
  ⟨flagOf w.ready, flagOf w.radio, flagOf w.trained, flagOf w.here⟩

def sameEscort (x y : EscortWords) : Bool :=
  x.ready == y.ready && x.radio == y.radio && x.trained == y.trained && x.here == y.here

structure FindingsWords where
  permission : UInt64
  availability : UInt64
  readiness : UInt64
  instruction : UInt64
  procedures : UInt64
  necessity : UInt64
  training : UInt64
  control : UInt64
  escortAuthority : UInt64
  escortTraining : UInt64
  unknown : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeFindings (f : Findings) : FindingsWords :=
  ⟨bit f.permission, bit f.availability, bit f.readiness, bit f.instruction, bit f.procedures,
    bit f.necessity, bit f.training, bit f.control, bit f.escortAuthority, bit f.escortTraining,
    bit f.unknown⟩

/-- Every finding: the reply to malformed proposal words. -/
@[inline] def everyFinding : FindingsWords := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

/-! ## Checks of the words -/

def flagOk (w : UInt64) : Bool := w ≤ 1

def partyOk (w : UInt64) : Bool := partyWord (partyOf w) == w

def placeOk (w : UInt64) : Bool := placeWord (placeOf w) == w

def verdictOk (w : UInt64) : Bool := verdictWord (verdictOf w) == w

def airportOk (w : AirportWords) : Bool := sameAirport (encodeAirport (airportOf w)) w

def grantOk (w : GrantWords) : Bool := sameGrant (encodeGrant (grantOf w)) w

def statusOk (w : StatusWords) : Bool := sameStatus (encodeStatus (statusOf w)) w

def cellOk (w : CellWords) : Bool := sameCell (encodeCell (cellOf w)) w

def actOk (w : ActWords) : Bool := sameAct (encodeAct (normAct (actOf w))) w

def escortOk (w : EscortWords) : Bool := sameEscort (encodeEscort (escortOf w)) w

/-! ## The calls -/

/-- The verdict of a grant, with `located` the word of whether the tower determined the position
of the grant's party, `here` whether the leader is on the movement area, and `leader` the
leader's cell there. -/
def grantVerdict (a : AirportWords) (g : GrantWords) (located here : UInt64)
    (leader : CellWords) : UInt64 × UInt64 :=
  if airportOk a then
    if grantOk g then
      if flagOk located && flagOk here then
        if cellOk leader then
          (verdictWord (verdict (airportOf a) (grantOf g) (flagOf located) (flagOf here)
            (cellOf leader)), 0)
        else (0, 3)
      else (0, 8)
    else (0, 6)
  else (0, 1)

/-- The escort's view at the place `pl` from its cell and status there and whether the
instruction of its own leader is in dispute. -/
def escortView (a : AirportWords) (pl : UInt64) (c : CellWords) (s : StatusWords)
    (disputed : UInt64) : EscortWords × UInt64 :=
  if airportOk a then
    if placeOk pl then
      if cellOk c then
        if statusOk s then
          if flagOk disputed then
            (encodeEscort (escortAt (airportOf a) (placeOf pl) (cellOf c) (statusOf s)
              (flagOf disputed)), 0)
          else (⟨0, 0, 0, 0⟩, 8)
        else (⟨0, 0, 0, 0⟩, 4)
      else (⟨0, 0, 0, 0⟩, 3)
    else (⟨0, 0, 0, 0⟩, 2)
  else (⟨0, 0, 0, 0⟩, 1)

/-- The findings of the entry of the party `p` into the place `pl` from its cell there, its
status, the escort's view at `pl`, and whether the instruction of its leader is in dispute. -/
def proposal (a : AirportWords) (p pl : UInt64) (c : CellWords) (s : StatusWords)
    (e : EscortWords) (disputed : UInt64) : FindingsWords × UInt64 :=
  if airportOk a then
    if partyOk p && placeOk pl then
      if cellOk c then
        if statusOk s then
          if escortOk e then
            if flagOk disputed then
              (encodeFindings (findings (airportOf a) (partyOf p) (placeOf pl) (cellOf c)
                (statusOf s) (escortOf e) (flagOf disputed)), 0)
            else (everyFinding, 8)
          else (everyFinding, 7)
        else (everyFinding, 4)
      else (everyFinding, 3)
    else (everyFinding, 2)
  else (everyFinding, 1)

/-- The next words of the cell of the party `p` at the place `pl` after the fact `x`, with `here`
whether `p` was in `pl`, `v` the verdict of a grant, and `clean` whether the findings of an
entry were clean. -/
def updateCell (a : AirportWords) (p pl : UInt64) (c : CellWords) (here : UInt64)
    (x : ActWords) (v clean : UInt64) : CellWords × UInt64 :=
  if airportOk a then
    if partyOk p && placeOk pl then
      if cellOk c then
        if actOk x then
          if verdictOk v then
            if flagOk here && flagOk clean then
              (encodeCell (cellStep (airportOf a) (partyOf p) (placeOf pl) (cellOf c)
                (flagOf here) (actOf x) (verdictOf v) (flagOf clean)), 0)
            else (c, 8)
          else (c, 9)
        else (c, 5)
      else (c, 3)
    else (c, 2)
  else (c, 1)

/-- The next words of the status of the party `p` after the fact `x`. -/
def updateStatus (p : UInt64) (s : StatusWords) (x : ActWords) : StatusWords × UInt64 :=
  if partyOk p then
    if statusOk s then
      if actOk x then (encodeStatus (statusStep (partyOf p) (statusOf s) (actOf x)), 0)
      else (s, 5)
    else (s, 4)
  else (s, 2)


/-! ## Decoding encoded words -/

theorem partyOf_word (x : Party) : partyOf (partyWord x) = x := by cases x <;> rfl
theorem placeOf_word (x : Place) : placeOf (placeWord x) = x := by cases x <;> rfl
theorem itemOf_word (x : Item) : itemOf (itemWord x) = x := by cases x <;> rfl
theorem sourceOf_word (x : Source) : sourceOf (sourceWord x) = x := by cases x <;> rfl
theorem mediumOf_word (x : Medium) : mediumOf (mediumWord x) = x := by cases x <;> rfl
theorem kindOf_word (x : Kind) : kindOf (kindWord x) = x := by cases x <;> rfl
theorem verdictOf_word (x : Verdict) : verdictOf (verdictWord x) = x := by cases x <;> rfl
theorem flagOf_bit (b : Bool) : flagOf (bit b) = b := by cases b <;> rfl

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide

theorem itemsOf_encode (x : Items) : itemsOf (encodeItems x) = x := by
  cases x
  simp only [itemsOf, encodeItems, flagOf_bit]

theorem partiesOf_encode (x : Parties) : partiesOf (encodeParties x) = x := by
  cases x
  simp only [partiesOf, encodeParties, flagOf_bit]

theorem placesOf_encode (x : Places) : placesOf (encodePlaces x) = x := by
  cases x
  simp only [placesOf, encodePlaces, flagOf_bit]

theorem termsOf_encode (x : Terms) : termsOf (encodeTerms x) = x := by
  cases x
  simp only [termsOf, encodeTerms, flagOf_bit, partyOf_word, placeOf_word]

theorem grantOf_encode (x : Grant) : grantOf (encodeGrant x) = x := by
  cases x
  simp only [grantOf, encodeGrant, flagOf_bit, partyOf_word, placeOf_word, itemOf_word,
    sourceOf_word, mediumOf_word]

theorem airportOf_encode (x : Airport) : airportOf (encodeAirport x) = x := by
  cases x
  simp only [airportOf, encodeAirport, flagOf_bit, sourceOf_word, itemsOf_encode,
    partiesOf_encode]

theorem statusOf_encode (x : Status) : statusOf (encodeStatus x) = x := by
  cases x
  simp only [statusOf, encodeStatus, flagOf_bit, placesOf_encode]

theorem cellOf_encode (x : Cell) : cellOf (encodeCell x) = x := by
  cases x
  simp only [cellOf, encodeCell, flagOf_bit, itemsOf_encode, termsOf_encode]

theorem actOf_encode (x : Act) : actOf (encodeAct x) = x := by
  cases x
  simp only [actOf, encodeAct, flagOf_bit, kindOf_word, partyOf_word, placeOf_word,
    itemOf_word, grantOf_encode]

theorem escortOf_encode (x : Escort) : escortOf (encodeEscort x) = x := by
  cases x
  simp only [escortOf, encodeEscort, flagOf_bit]

/-! ## Comparisons of words -/

theorem sameItems_iff {x y : ItemsWords} : sameItems x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameItems, and_assoc]

theorem sameParties_iff {x y : PartiesWords} : sameParties x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameParties, and_assoc]

theorem samePlaces_iff {x y : PlacesWords} : samePlaces x y = true ↔ x = y := by
  cases x
  cases y
  simp [samePlaces, and_assoc]

theorem sameTerms_iff {x y : TermsWords} : sameTerms x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameTerms, and_assoc]

theorem sameGrant_iff {x y : GrantWords} : sameGrant x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameGrant, and_assoc]

theorem sameAirport_iff {x y : AirportWords} : sameAirport x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameAirport, and_assoc, sameItems_iff, sameParties_iff]

theorem sameStatus_iff {x y : StatusWords} : sameStatus x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameStatus, and_assoc, samePlaces_iff]

theorem sameCell_iff {x y : CellWords} : sameCell x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameCell, and_assoc, sameItems_iff, sameTerms_iff]

theorem sameAct_iff {x y : ActWords} : sameAct x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameAct, and_assoc, sameGrant_iff]

theorem sameEscort_iff {x y : EscortWords} : sameEscort x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameEscort, and_assoc]

/-! ## The checks accept exactly the encodings -/

theorem le_one {w : UInt64} (h : w ≤ 1) : w = 0 ∨ w = 1 := by
  have h' := UInt64.le_iff_toNat_le.mp h
  have small : w.toNat = 0 ∨ w.toNat = 1 := by
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  rcases small with z | o
  · exact .inl (UInt64.toNat_inj.mp (z.trans rfl))
  · exact .inr (UInt64.toNat_inj.mp (o.trans rfl))

theorem flagOk_iff {w : UInt64} : flagOk w = true ↔ ∃ b, bit b = w := by
  unfold flagOk
  rw [decide_eq_true_iff]
  constructor
  · intro h
    rcases le_one h with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    exact bit_le b

theorem bit_flagOf {w : UInt64} (h : flagOk w = true) : bit (flagOf w) = w := by
  obtain ⟨b, rfl⟩ := flagOk_iff.mp h
  rw [flagOf_bit]

theorem partyOk_iff {w : UInt64} : partyOk w = true ↔ ∃ x, partyWord x = w := by
  unfold partyOk
  rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, partyOf_word]⟩

theorem placeOk_iff {w : UInt64} : placeOk w = true ↔ ∃ x, placeWord x = w := by
  unfold placeOk
  rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, placeOf_word]⟩

theorem verdictOk_iff {w : UInt64} : verdictOk w = true ↔ ∃ x, verdictWord x = w := by
  unfold verdictOk
  rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, verdictOf_word]⟩

theorem airportOk_iff {w : AirportWords} : airportOk w = true ↔ ∃ x, encodeAirport x = w := by
  unfold airportOk
  rw [sameAirport_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, airportOf_encode]⟩

theorem grantOk_iff {w : GrantWords} : grantOk w = true ↔ ∃ x, encodeGrant x = w := by
  unfold grantOk
  rw [sameGrant_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, grantOf_encode]⟩

theorem statusOk_iff {w : StatusWords} : statusOk w = true ↔ ∃ x, encodeStatus x = w := by
  unfold statusOk
  rw [sameStatus_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, statusOf_encode]⟩

theorem cellOk_iff {w : CellWords} : cellOk w = true ↔ ∃ x, encodeCell x = w := by
  unfold cellOk
  rw [sameCell_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, cellOf_encode]⟩

theorem escortOk_iff {w : EscortWords} : escortOk w = true ↔ ∃ x, encodeEscort x = w := by
  unfold escortOk
  rw [sameEscort_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, escortOf_encode]⟩

theorem normAct_act (f : Fact) : normAct f.act = f.act := by cases f <;> rfl

/-- The act of a fact in normal form. -/
theorem normAct_fact (x : Act) : ∃ f : Fact, f.act = normAct x := by
  rcases x with ⟨k, p, pl, i, g, v⟩
  cases k
  · exact ⟨.enter p pl, rfl⟩
  · exact ⟨.clear p pl, rfl⟩
  · exact ⟨.grant g, rfl⟩
  · exact ⟨.revoke p pl i, rfl⟩
  · exact ⟨.resolve p pl i, rfl⟩
  · exact ⟨.dispute p pl i, rfl⟩
  · exact ⟨.radio p, rfl⟩
  · exact ⟨.trained p v, rfl⟩
  · exact ⟨.loseRadio p, rfl⟩
  · exact ⟨.loseEscort p, rfl⟩
  · exact ⟨.accompany p pl, rfl⟩
  · exact ⟨.locate p, rfl⟩
  · exact ⟨.compliance p v, rfl⟩

/-- Fact words pass their check exactly when they are the words of a fact. -/
theorem actOk_iff {w : ActWords} : actOk w = true ↔ ∃ f : Fact, encodeAct f.act = w := by
  unfold actOk
  rw [sameAct_iff]
  constructor
  · intro h
    obtain ⟨f, e⟩ := normAct_fact (actOf w)
    exact ⟨f, by rw [e, h]⟩
  · rintro ⟨f, rfl⟩
    rw [actOf_encode, normAct_act]

theorem actOf_ok {w : ActWords} (h : actOk w = true) : ∃ f : Fact, actOf w = f.act := by
  obtain ⟨f, rfl⟩ := actOk_iff.mp h
  exact ⟨f, actOf_encode _⟩

/-! ## The calls on the words of values -/

theorem airportOk_encode (x : Airport) : airportOk (encodeAirport x) = true :=
  airportOk_iff.mpr ⟨x, rfl⟩
theorem grantOk_encode (x : Grant) : grantOk (encodeGrant x) = true := grantOk_iff.mpr ⟨x, rfl⟩
theorem statusOk_encode (x : Status) : statusOk (encodeStatus x) = true := statusOk_iff.mpr ⟨x, rfl⟩
theorem cellOk_encode (x : Cell) : cellOk (encodeCell x) = true := cellOk_iff.mpr ⟨x, rfl⟩
theorem escortOk_encode (x : Escort) : escortOk (encodeEscort x) = true :=
  escortOk_iff.mpr ⟨x, rfl⟩
theorem actOk_encode (f : Fact) : actOk (encodeAct f.act) = true := actOk_iff.mpr ⟨f, rfl⟩
theorem flagOk_bit (b : Bool) : flagOk (bit b) = true := flagOk_iff.mpr ⟨b, rfl⟩
theorem partyOk_word (x : Party) : partyOk (partyWord x) = true := partyOk_iff.mpr ⟨x, rfl⟩
theorem placeOk_word (x : Place) : placeOk (placeWord x) = true := placeOk_iff.mpr ⟨x, rfl⟩
theorem verdictOk_word (x : Verdict) : verdictOk (verdictWord x) = true :=
  verdictOk_iff.mpr ⟨x, rfl⟩

theorem grantVerdict_values (a : Airport) (g : Grant) (located here : Bool) (leader : Cell) :
    grantVerdict (encodeAirport a) (encodeGrant g) (bit located) (bit here) (encodeCell leader) =
      (verdictWord (verdict a g located here leader), 0) := by
  simp only [grantVerdict, airportOk_encode, grantOk_encode, flagOk_bit, Bool.and_self,
    cellOk_encode, ite_true, airportOf_encode, grantOf_encode, flagOf_bit, cellOf_encode]

theorem escortView_values (a : Airport) (pl : Place) (c : Cell) (s : Status) (disputed : Bool) :
    escortView (encodeAirport a) (placeWord pl) (encodeCell c) (encodeStatus s) (bit disputed) =
      (encodeEscort (escortAt a pl c s disputed), 0) := by
  simp only [escortView, airportOk_encode, placeOk_word, cellOk_encode, statusOk_encode,
    flagOk_bit, ite_true, airportOf_encode, placeOf_word, cellOf_encode, statusOf_encode,
    flagOf_bit]

theorem proposal_values (a : Airport) (p : Party) (pl : Place) (c : Cell) (s : Status)
    (e : Escort) (disputed : Bool) :
    proposal (encodeAirport a) (partyWord p) (placeWord pl) (encodeCell c) (encodeStatus s)
        (encodeEscort e) (bit disputed) =
      (encodeFindings (findings a p pl c s e disputed), 0) := by
  simp only [proposal, airportOk_encode, partyOk_word, placeOk_word, Bool.and_self,
    cellOk_encode, statusOk_encode, escortOk_encode, flagOk_bit, ite_true, airportOf_encode,
    partyOf_word, placeOf_word, cellOf_encode, statusOf_encode, escortOf_encode, flagOf_bit]

theorem updateCell_values (a : Airport) (p : Party) (pl : Place) (c : Cell) (here : Bool)
    (f : Fact) (v : Verdict) (clean : Bool) :
    updateCell (encodeAirport a) (partyWord p) (placeWord pl) (encodeCell c) (bit here)
        (encodeAct f.act) (verdictWord v) (bit clean) =
      (encodeCell (cellStep a p pl c here f.act v clean), 0) := by
  simp only [updateCell, airportOk_encode, partyOk_word, placeOk_word, Bool.and_self,
    cellOk_encode, actOk_encode, verdictOk_word, flagOk_bit, ite_true, airportOf_encode,
    partyOf_word, placeOf_word, cellOf_encode, actOf_encode, verdictOf_word, flagOf_bit]

theorem updateStatus_values (p : Party) (s : Status) (f : Fact) :
    updateStatus (partyWord p) (encodeStatus s) (encodeAct f.act) =
      (encodeStatus (statusStep p s f.act), 0) := by
  simp only [updateStatus, partyOk_word, statusOk_encode, actOk_encode, ite_true, partyOf_word,
    statusOf_encode, actOf_encode]


/-! ## The host procedure on words -/

def findingsOf (w : FindingsWords) : Findings :=
  ⟨flagOf w.permission, flagOf w.availability, flagOf w.readiness, flagOf w.instruction,
    flagOf w.procedures, flagOf w.necessity, flagOf w.training, flagOf w.control,
    flagOf w.escortAuthority, flagOf w.escortTraining, flagOf w.unknown⟩

theorem findingsOf_encode (x : Findings) : findingsOf (encodeFindings x) = x := by
  cases x
  simp only [findingsOf, encodeFindings, flagOf_bit]

/-- The word of finding `k`. -/
def FindingsWords.get (w : FindingsWords) : Finding → UInt64
  | .permission => w.permission
  | .availability => w.availability
  | .readiness => w.readiness
  | .instruction => w.instruction
  | .procedures => w.procedures
  | .necessity => w.necessity
  | .training => w.training
  | .control => w.control
  | .escortAuthority => w.escortAuthority
  | .escortTraining => w.escortTraining
  | .unknown => w.unknown

theorem encodeFindings_get (f : Findings) (k : Finding) :
    (encodeFindings f).get k = bit (f.get k) := by
  cases k <;> rfl

theorem encodePlaces_at (s : Places) (r : Place) : (encodePlaces s).at r = bit (s.has r) := by
  cases r <;> rfl

theorem bit_one (b : Bool) : bit b = 1 ↔ b = true := by cases b <;> decide

/-- The host's words: the words of a cell for each party and place and of a status for each
party. -/
structure WordBoard where
  cell : Party → Place → CellWords
  status : Party → StatusWords

def encodeBoard (b : Board) : WordBoard :=
  ⟨fun p pl => encodeCell (b.cell p pl), fun p => encodeStatus (b.status p)⟩

/-- The board words before the first fact. -/
def WordBoard.empty : WordBoard := encodeBoard Board.empty

/-- The word of whether the instruction of the leader named in the cell of `p` at `pl` is in
dispute, which the host reads from the leader's cell on the movement area. -/
def WordBoard.disputed (b : WordBoard) (p : Party) (pl : Place) : UInt64 :=
  (b.cell (partyOf (b.cell p pl).terms.leader) .movement).contested.instruction

/-- The verdict word for the fact words `x`: the reply of `grantVerdict` for a grant, with the
words of the grant's party's status and of the leader's status and cell, and 0 otherwise. -/
def WordBoard.verdict (a : AirportWords) (b : WordBoard) (x : ActWords) : UInt64 :=
  if x.kind = 2 then
    (grantVerdict a x.grant (b.status (partyOf x.grant.party)).located
      (b.status (partyOf x.grant.leader)).present.movement
      (b.cell (partyOf x.grant.leader) .movement)).1
  else 0

/-- The escort's view at `pl`: the reply of `escortView` on the escort's words there. -/
def WordBoard.view (a : AirportWords) (b : WordBoard) (pl : Place) : EscortWords :=
  (escortView a (placeWord pl) (b.cell .escort pl) (b.status .escort) (b.disputed .escort pl)).1

/-- The findings of the entry of `p` into `pl`: the reply of `proposal` on the words of `p` at
`pl`, the escort's view there, and the dispute word of `p`'s leader. -/
def WordBoard.findings (a : AirportWords) (b : WordBoard) (p : Party) (pl : Place) :
    FindingsWords :=
  (proposal a (partyWord p) (placeWord pl) (b.cell p pl) (b.status p) (b.view a pl)
    (b.disputed p pl)).1

/-- The clean word of findings: 1 when no finding word is 1. -/
def cleanWord (w : FindingsWords) : UInt64 := bit (findingsOf w).clean

/-- The clean word for the fact words `x`: the clean word of the findings of an entry, and 0
otherwise. -/
def WordBoard.clean (a : AirportWords) (b : WordBoard) (x : ActWords) : UInt64 :=
  if x.kind = 0 then cleanWord (b.findings a (partyOf x.party) (placeOf x.place)) else 0

/-- The host procedure for the fact words `x`: the verdict and clean words from the board before
the fact, then `updateCell` on every cell and `updateStatus` on every status. -/
def WordBoard.apply (a : AirportWords) (b : WordBoard) (x : ActWords) : WordBoard :=
  let v := b.verdict a x
  let clean := b.clean a x
  ⟨fun q r => (updateCell a (partyWord q) (placeWord r) (b.cell q r) ((b.status q).present.at r)
      x v clean).1,
    fun q => (updateStatus (partyWord q) (b.status q) x).1⟩

/-- The host's words after a history, newest first. -/
def runWords (a : Airport) : List Fact → WordBoard
  | [] => WordBoard.empty
  | f :: h => (runWords a h).apply (encodeAirport a) (encodeAct f.act)

theorem disputed_encode (b : Board) (p : Party) (pl : Place) :
    (encodeBoard b).disputed p pl = bit (b.disputed p pl) := by
  simp only [WordBoard.disputed, encodeBoard, encodeCell, encodeTerms, partyOf_word,
    encodeItems, Board.disputed]

theorem view_encode (a : Airport) (b : Board) (pl : Place) :
    (encodeBoard b).view (encodeAirport a) pl = encodeEscort (b.escort a pl) := by
  rw [WordBoard.view, disputed_encode]
  simp only [encodeBoard]
  rw [escortView_values]
  rfl

theorem findings_encode (a : Airport) (b : Board) (p : Party) (pl : Place) :
    (encodeBoard b).findings (encodeAirport a) p pl = encodeFindings (decide a b p pl) := by
  rw [WordBoard.findings, view_encode, disputed_encode]
  simp only [encodeBoard]
  rw [proposal_values]
  rfl

theorem verdict_encode (a : Airport) (b : Board) (f : Fact) :
    (encodeBoard b).verdict (encodeAirport a) (encodeAct f.act) =
      verdictWord (b.judge a f.act) := by
  unfold WordBoard.verdict
  cases f
  case grant g =>
    simp only [Fact.act, encodeAct, kindWord, ite_true, encodeBoard, encodeStatus, encodePlaces]
    rw [show (encodeGrant g).party = partyWord g.party from rfl,
      show (encodeGrant g).leader = partyWord g.leader from rfl, partyOf_word, partyOf_word,
      grantVerdict_values]
    rfl
  all_goals simp [Fact.act, encodeAct, kindWord, Board.judge, verdictWord]

theorem clean_encode (a : Airport) (b : Board) (f : Fact) :
    (encodeBoard b).clean (encodeAirport a) (encodeAct f.act) = bit (b.entered a f.act) := by
  unfold WordBoard.clean
  cases f
  case enter p pl =>
    simp only [Fact.act, encodeAct, kindWord, ite_true, partyOf_word, placeOf_word,
      findings_encode, cleanWord, findingsOf_encode]
    rfl
  all_goals simp [Fact.act, encodeAct, kindWord, Board.entered, bit]

/-- The host procedure on the words of a board is the words of the board after the fact. -/
theorem apply_encode (a : Airport) (b : Board) (f : Fact) :
    (encodeBoard b).apply (encodeAirport a) (encodeAct f.act) = encodeBoard (step a b f) := by
  unfold WordBoard.apply
  rw [verdict_encode, clean_encode]
  dsimp only
  rw [encodeBoard, encodeBoard]
  congr 1
  · funext q r
    show (updateCell _ _ _ (encodeCell (b.cell q r)) ((encodeStatus (b.status q)).present.at r)
      _ _ _).1 = _
    rw [show (encodeStatus (b.status q)).present.at r = bit ((b.status q).present.has r) from
      encodePlaces_at _ _, updateCell_values]
    rfl
  · funext q
    show (updateStatus _ (encodeStatus (b.status q)) _).1 = _
    rw [updateStatus_values]
    rfl

/-- The host's words after any history are the words of the board after it. -/
theorem runWords_encode (a : Airport) : ∀ h : List Fact, runWords a h = encodeBoard (run a h)
  | [] => rfl
  | f :: h => by rw [runWords, runWords_encode a h, apply_encode]; rfl

/-- After any history, the presence word of each party and place is 1 exactly when the party was
observed there and not observed clear since. -/
theorem words_present (a : Airport) (h : List Fact) (p : Party) (pl : Place) :
    ((runWords a h).status p).present.at pl = 1 ↔ Present h p pl := by
  rw [runWords_encode, ← (run_represents a h).present]
  show (encodePlaces ((run a h).status p).present).at pl = 1 ↔ _
  rw [encodePlaces_at, bit_one]

/-- After any history, the unresolved word of each party and place is 1 exactly when the party
entered without the evidence that its entry needed and has not been observed clear since. -/
theorem words_unresolved (a : Airport) (h : List Fact) (p : Party) (pl : Place) :
    ((runWords a h).cell p pl).unresolved = 1 ↔ Unresolved a h p pl := by
  rw [runWords_encode, ← (run_represents a h).unresolved]
  exact bit_one _

/-- After any history, each finding word of a proposal is 1 exactly when its requirement fails,
and the clean word is 1 exactly when the entry has the evidence that it needs. -/
theorem words_findings (a : Airport) (h : List Fact) (p : Party) (pl : Place) (k : Finding) :
    ((runWords a h).findings (encodeAirport a) p pl).get k = 1 ↔ Missing a h p pl k := by
  rw [runWords_encode, findings_encode, encodeFindings_get, bit_one]
  exact decide_iff a h p pl k

theorem words_clean (a : Airport) (h : List Fact) (p : Party) (pl : Place) :
    cleanWord ((runWords a h).findings (encodeAirport a) p pl) = 1 ↔ Authorized a h p pl := by
  rw [runWords_encode, findings_encode, cleanWord, findingsOf_encode, bit_one]
  exact clean_iff a h p pl

def ItemsWords.list (s : ItemsWords) : List UInt64 :=
  [s.instruction, s.agreement, s.permission, s.available, s.ready, s.necessity, s.escort,
    s.measures, s.impractical, s.signals, s.positive]

def PartiesWords.list (s : PartiesWords) : List UInt64 :=
  [s.aircraft, s.traffic, s.tug, s.escort, s.inspection, s.crew]

def PlacesWords.list (s : PlacesWords) : List UInt64 :=
  [s.outside, s.parking, s.ramp, s.movement, s.safety]

def TermsWords.list (t : TermsWords) : List UInt64 := [t.follows, t.leader, t.scope]

def GrantWords.list (g : GrantWords) : List UInt64 :=
  [g.party, g.place, g.item, g.source, g.medium, g.conditional, g.follows, g.leader, g.distinct,
    g.proceed, g.holds, g.scope]

def AirportWords.list (a : AirportWords) : List UInt64 :=
  [a.covered, a.tower, a.procedures, a.gate, a.ramp, a.readiness, a.assignments,
    a.impracticality] ++ a.lasting.list ++ a.checks.list ++ a.localUse.list

def StatusWords.list (s : StatusWords) : List UInt64 :=
  [s.radio, s.trained, s.located] ++ s.present.list

def CellWords.list (c : CellWords) : List UInt64 :=
  [c.unresolved] ++ c.on.list ++ c.contested.list ++ c.terms.list ++
    [c.steady, c.accompanied, c.complies, c.following, c.foreign]

def ActWords.list (x : ActWords) : List UInt64 :=
  [x.kind, x.party, x.place, x.item] ++ x.grant.list ++ [x.current]

def EscortWords.list (e : EscortWords) : List UInt64 := [e.ready, e.radio, e.trained, e.here]

def FindingsWords.list (f : FindingsWords) : List UInt64 :=
  [f.permission, f.availability, f.readiness, f.instruction, f.procedures, f.necessity,
    f.training, f.control, f.escortAuthority, f.escortTraining, f.unknown]

end Demos.ATC.Apron
