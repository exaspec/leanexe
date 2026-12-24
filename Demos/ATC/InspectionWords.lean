module

public import Demos.ATC.InspectionCases

@[expose] public section

/-! The criteria on machine words.  The host keeps the words of the evidence of each key of its
inventory.  `update` gives the evidence words after one event, `assess` the grade of one finding
of one key, and `combine` the worse of two grades.  Each call checks the whole word of every kind,
point, tag, value, flag, finding, and grade, and the canonical form of an event, before it
decodes, returns a code of its own for malformed words, and otherwise computes the source
functions `advance`, `grade` and `fits`, and `Grade.worse` on the decoded values.  The checks
test the range of each word; they do not test whether a history could produce the evidence
words.

| Record | Words, in order, with the row of the table below that each uses |
|---|---|
| key | kind (kind), identifier (any word), second identifier (any word) |
| evidence | key (3 words), the values of the 21 points in point order (value), raised, due, |
| | missed, acted, irregular (flag) |
| event | tag (tag), key (3 words), point (point), judgment (flag) |
| airport | covered, manual, designated (value) |

| Word | Values |
|---|---|
| kind | 0 daily, 1 manual, 2 unusual, 3 accident, 4 person, 5 instruction, 6 construction, |
| | 7 irregularity, 8 contaminant, 9 drift, 10 objects, 11 lighting, 12 hazard, 13 rescue, |
| | 14 other, 15 notice, 16 snow, 17 clearing, 18 equipment, 19 communication, 20 personnel, |
| | 21 reporting, 22 strikes, 23 systems, 24 plan, 25 planRemoval, 26 planPlacement, |
| | 27 planMaterials, 28 planCommencement, 29 planNotification |
| point | 0 requires, 1 present, 2 content, 3 retention, 4 dated, 5 familiarity, 6 emergency, |
| | 7 notam, 8 pedestrians, 9 discrepancy, 10 qualified, 11 category, 12 safety, 13 recipient, |
| | 14 channel, 15 removal, 16 placement, 17 materials, 18 commencement, 19 available, |
| | 20 insufficient |
| value | 0 unknown, 1 yes, 2 no, 3 conflict |
| tag | 0 raise, 1 discharge, 2 lapse, 3 judge |
| finding | 0 inspection, 1 inspectionRecord, 2 qualification, 3 instruction, 4 familiarity, |
| | 5 emergency, 6 notam, 7 pedestrians, 8 discrepancy, 9 trainingRecord, 10 element, |
| | 11 collection, 12 dissemination, 13 channel, 14 disseminationRecord, 15 removal, |
| | 16 placement, 17 materials, 18 commencement, 19 notification |
| grade | 0 met, 1 failed, 2 pending, 3 unknown, 4 inconsistent |
| flag | 0 false, 1 true |

| Code | Meaning |
|---|---|
| 0 | the words were well formed and the result is the source function's |
| 1 | malformed airport words |
| 2 | malformed evidence words |
| 3 | malformed event words: a tag, kind, point, or flag out of range, or a raise, discharge, |
| | or lapse with a point or a value word other than 0 |
| 4 | malformed finding word |
| 5 | malformed report evidence words |
| 6 | the finding does not fit the key: it does not apply to the key's kind, or the key's |
| | second identifier or report key is wrong |
| 7 | malformed grade word |

`update` checks the evidence (code 2) before the event (code 3); `assess` checks the airport (1),
the finding (4), the evidence (2), the report evidence (5), and the fit (6) in that order.

| Kinds of key | Findings that apply |
|---|---|
| daily, manual, unusual, accident | inspection, inspectionRecord |
| person | qualification |
| instruction | instruction, familiarity, emergency, notam, pedestrians, discrepancy, |
| | trainingRecord |
| construction to other (the nine conditions), second identifier 0 | collection |
| notice | dissemination, channel, disseminationRecord |
| clearing | notification, channel, disseminationRecord |
| snow | removal, placement, materials, commencement |
| equipment to planNotification (the elements) | element |

A finding fits a key when this table applies it to the key's kind and, for a condition, the key's
second identifier is 0, and for a dissemination or a notification, the report key answers the key
(`Key.answers`) and was triggered when the key was.  Under trusted inputs 1 and 2 a condition
key has second identifier 0, and the report key that the host passes is the only condition that
can trigger the key, so a finding that this table applies fits; code 6 for such a finding shows a
departure from those inputs.  No theorem states this consequence of the trusted inputs.

On malformed words, and on a finding that does not fit, `assess` and `combine` return the grade
word 3 (unknown) and `update` returns the evidence words as received. -/

namespace Demos.ATC.Inspection

/-! ## Words of the enumerations -/

def kindWord : Kind → UInt64
  | .daily => 0 | .manual => 1 | .unusual => 2 | .accident => 3 | .person => 4
  | .instruction => 5 | .construction => 6 | .irregularity => 7 | .contaminant => 8
  | .drift => 9 | .objects => 10 | .lighting => 11 | .hazard => 12 | .rescue => 13
  | .other => 14 | .notice => 15 | .snow => 16 | .clearing => 17 | .equipment => 18
  | .communication => 19 | .personnel => 20 | .reporting => 21 | .strikes => 22
  | .systems => 23 | .plan => 24 | .planRemoval => 25 | .planPlacement => 26
  | .planMaterials => 27 | .planCommencement => 28 | .planNotification => 29

def kindOf (w : UInt64) : Kind :=
  if w = 0 then .daily else if w = 1 then .manual else if w = 2 then .unusual
  else if w = 3 then .accident else if w = 4 then .person else if w = 5 then .instruction
  else if w = 6 then .construction else if w = 7 then .irregularity
  else if w = 8 then .contaminant else if w = 9 then .drift else if w = 10 then .objects
  else if w = 11 then .lighting else if w = 12 then .hazard else if w = 13 then .rescue
  else if w = 14 then .other else if w = 15 then .notice else if w = 16 then .snow
  else if w = 17 then .clearing else if w = 18 then .equipment
  else if w = 19 then .communication else if w = 20 then .personnel
  else if w = 21 then .reporting else if w = 22 then .strikes else if w = 23 then .systems
  else if w = 24 then .plan else if w = 25 then .planRemoval
  else if w = 26 then .planPlacement else if w = 27 then .planMaterials
  else if w = 28 then .planCommencement else .planNotification

def pointWord : Point → UInt64
  | .requires => 0 | .present => 1 | .content => 2 | .retention => 3 | .dated => 4
  | .familiarity => 5 | .emergency => 6 | .notam => 7 | .pedestrians => 8
  | .discrepancy => 9 | .qualified => 10 | .category => 11 | .safety => 12
  | .recipient => 13 | .channel => 14 | .removal => 15 | .placement => 16
  | .materials => 17 | .commencement => 18 | .available => 19 | .insufficient => 20

def pointOf (w : UInt64) : Point :=
  if w = 0 then .requires else if w = 1 then .present else if w = 2 then .content
  else if w = 3 then .retention else if w = 4 then .dated else if w = 5 then .familiarity
  else if w = 6 then .emergency else if w = 7 then .notam else if w = 8 then .pedestrians
  else if w = 9 then .discrepancy else if w = 10 then .qualified
  else if w = 11 then .category else if w = 12 then .safety else if w = 13 then .recipient
  else if w = 14 then .channel else if w = 15 then .removal else if w = 16 then .placement
  else if w = 17 then .materials else if w = 18 then .commencement
  else if w = 19 then .available else .insufficient

def valueWord : Value → UInt64
  | .unknown => 0 | .yes => 1 | .no => 2 | .conflict => 3

def valueOf (w : UInt64) : Value :=
  if w = 0 then .unknown else if w = 1 then .yes else if w = 2 then .no else .conflict

def tagWord : Tag → UInt64
  | .raise => 0 | .discharge => 1 | .lapse => 2 | .judge => 3

def tagOf (w : UInt64) : Tag :=
  if w = 0 then .raise else if w = 1 then .discharge else if w = 2 then .lapse else .judge

def findingWord : Finding → UInt64
  | .inspection => 0 | .inspectionRecord => 1 | .qualification => 2 | .instruction => 3
  | .familiarity => 4 | .emergency => 5 | .notam => 6 | .pedestrians => 7
  | .discrepancy => 8 | .trainingRecord => 9 | .element => 10 | .collection => 11
  | .dissemination => 12 | .channel => 13 | .disseminationRecord => 14 | .removal => 15
  | .placement => 16 | .materials => 17 | .commencement => 18 | .notification => 19

def findingOf (w : UInt64) : Finding :=
  if w = 0 then .inspection else if w = 1 then .inspectionRecord
  else if w = 2 then .qualification else if w = 3 then .instruction
  else if w = 4 then .familiarity else if w = 5 then .emergency else if w = 6 then .notam
  else if w = 7 then .pedestrians else if w = 8 then .discrepancy
  else if w = 9 then .trainingRecord else if w = 10 then .element
  else if w = 11 then .collection else if w = 12 then .dissemination
  else if w = 13 then .channel else if w = 14 then .disseminationRecord
  else if w = 15 then .removal else if w = 16 then .placement else if w = 17 then .materials
  else if w = 18 then .commencement else .notification

def gradeWord : Grade → UInt64
  | .met => 0 | .failed => 1 | .pending => 2 | .unknown => 3 | .inconsistent => 4

def gradeOf (w : UInt64) : Grade :=
  if w = 0 then .met else if w = 1 then .failed else if w = 2 then .pending
  else if w = 3 then .unknown else .inconsistent

def bit (b : Bool) : UInt64 := if b then 1 else 0

def flagOf (w : UInt64) : Bool := w == 1

/-! ## Words of the records -/

structure KeyWords where
  kind : UInt64
  id : UInt64
  other : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeKey (k : Key) : KeyWords := ⟨kindWord k.kind, k.id, k.other⟩

def keyOf (w : KeyWords) : Key := ⟨kindOf w.kind, w.id, w.other⟩

def sameKey (x y : KeyWords) : Bool := x.kind == y.kind && x.id == y.id && x.other == y.other

structure ValuesWords where
  requires : UInt64
  present : UInt64
  content : UInt64
  retention : UInt64
  dated : UInt64
  familiarity : UInt64
  emergency : UInt64
  notam : UInt64
  pedestrians : UInt64
  discrepancy : UInt64
  qualified : UInt64
  category : UInt64
  safety : UInt64
  recipient : UInt64
  channel : UInt64
  removal : UInt64
  placement : UInt64
  materials : UInt64
  commencement : UInt64
  available : UInt64
  insufficient : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeValues (s : Values) : ValuesWords :=
  ⟨valueWord s.requires, valueWord s.present, valueWord s.content, valueWord s.retention,
    valueWord s.dated, valueWord s.familiarity, valueWord s.emergency, valueWord s.notam,
    valueWord s.pedestrians, valueWord s.discrepancy, valueWord s.qualified,
    valueWord s.category, valueWord s.safety, valueWord s.recipient, valueWord s.channel,
    valueWord s.removal, valueWord s.placement, valueWord s.materials,
    valueWord s.commencement, valueWord s.available, valueWord s.insufficient⟩

def valuesOf (w : ValuesWords) : Values :=
  ⟨valueOf w.requires, valueOf w.present, valueOf w.content, valueOf w.retention,
    valueOf w.dated, valueOf w.familiarity, valueOf w.emergency, valueOf w.notam,
    valueOf w.pedestrians, valueOf w.discrepancy, valueOf w.qualified, valueOf w.category,
    valueOf w.safety, valueOf w.recipient, valueOf w.channel, valueOf w.removal,
    valueOf w.placement, valueOf w.materials, valueOf w.commencement, valueOf w.available,
    valueOf w.insufficient⟩

def sameValues (x y : ValuesWords) : Bool :=
  x.requires == y.requires && x.present == y.present && x.content == y.content &&
    x.retention == y.retention && x.dated == y.dated && x.familiarity == y.familiarity &&
    x.emergency == y.emergency && x.notam == y.notam && x.pedestrians == y.pedestrians &&
    x.discrepancy == y.discrepancy && x.qualified == y.qualified &&
    x.category == y.category && x.safety == y.safety && x.recipient == y.recipient &&
    x.channel == y.channel && x.removal == y.removal && x.placement == y.placement &&
    x.materials == y.materials && x.commencement == y.commencement &&
    x.available == y.available && x.insufficient == y.insufficient

structure EvidenceWords where
  key : KeyWords
  values : ValuesWords
  raised : UInt64
  due : UInt64
  missed : UInt64
  acted : UInt64
  irregular : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeEvidence (e : Evidence) : EvidenceWords :=
  ⟨encodeKey e.key, encodeValues e.values, bit e.raised, bit e.due, bit e.missed, bit e.acted,
    bit e.irregular⟩

def evidenceOf (w : EvidenceWords) : Evidence :=
  ⟨keyOf w.key, valuesOf w.values, flagOf w.raised, flagOf w.due, flagOf w.missed,
    flagOf w.acted, flagOf w.irregular⟩

def sameEvidence (x y : EvidenceWords) : Bool :=
  sameKey x.key y.key && sameValues x.values y.values && x.raised == y.raised &&
    x.due == y.due && x.missed == y.missed && x.acted == y.acted && x.irregular == y.irregular

structure ActWords where
  tag : UInt64
  key : KeyWords
  point : UInt64
  value : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeAct (x : Act) : ActWords :=
  ⟨tagWord x.tag, encodeKey x.key, pointWord x.point, bit x.value⟩

def actOf (w : ActWords) : Act := ⟨tagOf w.tag, keyOf w.key, pointOf w.point, flagOf w.value⟩

def sameAct (x y : ActWords) : Bool :=
  x.tag == y.tag && sameKey x.key y.key && x.point == y.point && x.value == y.value

/-- The canonical act: a raise, discharge, or lapse carries the point `requires` and the value
false. -/
def normAct (x : Act) : Act := if x.tag == .judge then x else ⟨x.tag, x.key, .requires, false⟩

structure AirportWords where
  covered : UInt64
  manual : UInt64
  designated : UInt64
  deriving DecidableEq, Repr, Inhabited

def KeyWords.list (k : KeyWords) : List UInt64 := [k.kind, k.id, k.other]

def ValuesWords.list (s : ValuesWords) : List UInt64 :=
  [s.requires, s.present, s.content, s.retention, s.dated, s.familiarity, s.emergency, s.notam,
    s.pedestrians, s.discrepancy, s.qualified, s.category, s.safety, s.recipient, s.channel,
    s.removal, s.placement, s.materials, s.commencement, s.available, s.insufficient]

def EvidenceWords.list (e : EvidenceWords) : List UInt64 :=
  e.key.list ++ e.values.list ++ [e.raised, e.due, e.missed, e.acted, e.irregular]

def ActWords.list (x : ActWords) : List UInt64 := [x.tag] ++ x.key.list ++ [x.point, x.value]

def AirportWords.list (a : AirportWords) : List UInt64 := [a.covered, a.manual, a.designated]

def encodeAirport (a : Airport) : AirportWords :=
  ⟨valueWord a.covered, valueWord a.manual, valueWord a.designated⟩

def airportOf (w : AirportWords) : Airport :=
  ⟨valueOf w.covered, valueOf w.manual, valueOf w.designated⟩

def sameAirport (x y : AirportWords) : Bool :=
  x.covered == y.covered && x.manual == y.manual && x.designated == y.designated

/-! ## Checks -/

def findingOk (w : UInt64) : Bool := findingWord (findingOf w) == w

def gradeOk (w : UInt64) : Bool := gradeWord (gradeOf w) == w

def airportOk (w : AirportWords) : Bool := sameAirport (encodeAirport (airportOf w)) w

def evidenceOk (w : EvidenceWords) : Bool := sameEvidence (encodeEvidence (evidenceOf w)) w

def actOk (w : ActWords) : Bool := sameAct (encodeAct (normAct (actOf w))) w

/-! ## The calls -/

/-- The evidence words after the event `x`.  The key of `x` is matched against the evidence's
own key, and the key of a raise also against the report key of a dissemination or a notification;
every other event returns the evidence unchanged. -/
def update (e : EvidenceWords) (x : ActWords) : EvidenceWords × UInt64 :=
  if evidenceOk e then
    if actOk x then (encodeEvidence (advance (evidenceOf e) (actOf x)), 0)
    else (e, 3)
  else (e, 2)

/-- The grade word of the finding `f` of the key of `e`, with `r` the evidence of the report key
for every finding of a dissemination or a notification key, and any well-formed evidence for every
finding of another key. -/
def assess (a : AirportWords) (f : UInt64) (e r : EvidenceWords) : UInt64 × UInt64 :=
  if airportOk a then
    if findingOk f then
      if evidenceOk e then
        if evidenceOk r then
          if fits (findingOf f) (evidenceOf e) (evidenceOf r) then
            (gradeWord (grade (airportOf a) (findingOf f) (evidenceOf e) (evidenceOf r)), 0)
          else (3, 6)
        else (3, 5)
      else (3, 2)
    else (3, 4)
  else (3, 1)

/-- The word of the worse of two grades. -/
def combine (g h : UInt64) : UInt64 × UInt64 :=
  if gradeOk g && gradeOk h then (gradeWord ((gradeOf g).worse (gradeOf h)), 0) else (3, 7)

/-! ## Decoding encoded words -/

theorem kindOf_word (x : Kind) : kindOf (kindWord x) = x := by cases x <;> rfl
theorem pointOf_word (x : Point) : pointOf (pointWord x) = x := by cases x <;> rfl
theorem valueOf_word (x : Value) : valueOf (valueWord x) = x := by cases x <;> rfl
theorem tagOf_word (x : Tag) : tagOf (tagWord x) = x := by cases x <;> rfl
theorem findingOf_word (x : Finding) : findingOf (findingWord x) = x := by cases x <;> rfl
theorem gradeOf_word (x : Grade) : gradeOf (gradeWord x) = x := by cases x <;> rfl
theorem flagOf_bit (b : Bool) : flagOf (bit b) = b := by cases b <;> rfl

theorem keyOf_encode (x : Key) : keyOf (encodeKey x) = x := by
  cases x
  simp only [keyOf, encodeKey, kindOf_word]

theorem valuesOf_encode (x : Values) : valuesOf (encodeValues x) = x := by
  cases x
  simp only [valuesOf, encodeValues, valueOf_word]

theorem evidenceOf_encode (x : Evidence) : evidenceOf (encodeEvidence x) = x := by
  cases x
  simp only [evidenceOf, encodeEvidence, keyOf_encode, valuesOf_encode, flagOf_bit]

theorem actOf_encode (x : Act) : actOf (encodeAct x) = x := by
  cases x
  simp only [actOf, encodeAct, tagOf_word, keyOf_encode, pointOf_word, flagOf_bit]

theorem airportOf_encode (x : Airport) : airportOf (encodeAirport x) = x := by
  cases x
  simp only [airportOf, encodeAirport, valueOf_word]

/-! ## Comparisons of words -/

theorem sameKey_iff {x y : KeyWords} : sameKey x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameKey, and_assoc]

theorem sameValues_iff {x y : ValuesWords} : sameValues x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameValues, and_assoc]

theorem sameEvidence_iff {x y : EvidenceWords} : sameEvidence x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameEvidence, and_assoc, sameKey_iff, sameValues_iff]

theorem sameAct_iff {x y : ActWords} : sameAct x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameAct, and_assoc, sameKey_iff]

theorem sameAirport_iff {x y : AirportWords} : sameAirport x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameAirport, and_assoc]

/-! ## The checks accept exactly the encodings -/

theorem findingOk_iff {w : UInt64} : findingOk w = true ↔ ∃ x, findingWord x = w := by
  unfold findingOk
  rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, findingOf_word]⟩

theorem gradeOk_iff {w : UInt64} : gradeOk w = true ↔ ∃ x, gradeWord x = w := by
  unfold gradeOk
  rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, gradeOf_word]⟩

theorem airportOk_iff {w : AirportWords} : airportOk w = true ↔ ∃ x, encodeAirport x = w := by
  unfold airportOk
  rw [sameAirport_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, airportOf_encode]⟩

theorem evidenceOk_iff {w : EvidenceWords} :
    evidenceOk w = true ↔ ∃ x, encodeEvidence x = w := by
  unfold evidenceOk
  rw [sameEvidence_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, evidenceOf_encode]⟩

theorem normAct_act (f : Event) : normAct f.act = f.act := by cases f <;> rfl

/-- The act of an event in normal form. -/
theorem normAct_event (x : Act) : ∃ f : Event, f.act = normAct x := by
  rcases x with ⟨t, k, p, b⟩
  cases t
  · exact ⟨.raise k, rfl⟩
  · exact ⟨.discharge k, rfl⟩
  · exact ⟨.lapse k, rfl⟩
  · exact ⟨.judge k p b, rfl⟩

/-- Event words pass their check exactly when they are the words of an event. -/
theorem actOk_iff {w : ActWords} : actOk w = true ↔ ∃ f : Event, encodeAct f.act = w := by
  unfold actOk
  rw [sameAct_iff]
  constructor
  · intro h
    obtain ⟨f, e⟩ := normAct_event (actOf w)
    exact ⟨f, by rw [e, h]⟩
  · rintro ⟨f, rfl⟩
    rw [actOf_encode, normAct_act]

theorem airportOk_encode (x : Airport) : airportOk (encodeAirport x) = true :=
  airportOk_iff.mpr ⟨x, rfl⟩
theorem evidenceOk_encode (x : Evidence) : evidenceOk (encodeEvidence x) = true :=
  evidenceOk_iff.mpr ⟨x, rfl⟩
theorem actOk_encode (f : Event) : actOk (encodeAct f.act) = true := actOk_iff.mpr ⟨f, rfl⟩
theorem findingOk_word (x : Finding) : findingOk (findingWord x) = true :=
  findingOk_iff.mpr ⟨x, rfl⟩
theorem gradeOk_word (x : Grade) : gradeOk (gradeWord x) = true := gradeOk_iff.mpr ⟨x, rfl⟩

/-! ## The calls on the words of values -/

theorem update_values (e : Evidence) (f : Event) :
    update (encodeEvidence e) (encodeAct f.act) = (encodeEvidence (advance e f.act), 0) := by
  simp only [update, evidenceOk_encode, actOk_encode, ite_true, evidenceOf_encode,
    actOf_encode]

theorem assess_values (a : Airport) (f : Finding) (e r : Evidence) :
    assess (encodeAirport a) (findingWord f) (encodeEvidence e) (encodeEvidence r) =
      if fits f e r then (gradeWord (grade a f e r), 0) else (3, 6) := by
  simp only [assess, airportOk_encode, findingOk_word, evidenceOk_encode, ite_true,
    airportOf_encode, findingOf_word, evidenceOf_encode]

theorem combine_values (g h : Grade) :
    combine (gradeWord g) (gradeWord h) = (gradeWord (g.worse h), 0) := by
  simp only [combine, gradeOk_word, Bool.and_self, ite_true, gradeOf_word]

/-- An event that neither triggers the evidence's key nor carries it returns the evidence words
unchanged, with code 0. -/
theorem update_other (e : Evidence) (f : Event) (n : f.touches e.key = false) :
    update (encodeEvidence e) (encodeAct f.act) = (encodeEvidence e, 0) := by
  rw [update_values, advance_untouched _ _ n]

/-! ## The host procedure on words -/

/-- The words of the evidence of `k` before any event: the key's words and every other word 0. -/
def blankWords (k : KeyWords) : EvidenceWords :=
  ⟨k, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

theorem blankWords_encode (k : Key) : blankWords (encodeKey k) = encodeEvidence (blank k) := rfl

/-- The host's evidence words for `k` after a history, newest first: `update` with each event's
words, oldest first, from `blankWords`. -/
def runWords (k : Key) : List Event → EvidenceWords
  | [] => blankWords (encodeKey k)
  | f :: h => (update (runWords k h) (encodeAct f.act)).1

theorem runWords_encode (k : Key) : ∀ h : List Event, runWords k h = encodeEvidence (run k h)
  | [] => rfl
  | f :: h => by rw [runWords, runWords_encode k h, update_values, run]

/-- The host's evidence words of `k` after a history are those after the history's events that
touch `k`: its triggers and the events of its own key. -/
theorem runWords_only (k : Key) (h : List Event) :
    runWords k h = runWords k (h.filter fun f => f.touches k) := by
  rw [runWords_encode, runWords_encode, run_eq, run_eq, ← only_own]

/-- For a key other than a dissemination or a notification, `assess` gives the same reply with any
well-formed report evidence. -/
theorem assess_report_free (a : Airport) (f : Finding) (e r r' : Evidence)
    (hk : e.key.kind.relayed = false) :
    assess (encodeAirport a) (findingWord f) (encodeEvidence e) (encodeEvidence r) =
      assess (encodeAirport a) (findingWord f) (encodeEvidence e) (encodeEvidence r') := by
  obtain ⟨hf, hg⟩ := report_free a f e r r' hk
  rw [assess_values, assess_values, ← hf]
  split
  · next h => rw [hg h]
  · rfl

/-- After any history, the host's evidence words for `k` are the words of the specification's
evidence of `k`. -/
theorem runWords_spec (k : Key) (h : List Event) :
    runWords k h = encodeEvidence (Evidence.of h k) := by
  rw [runWords_encode, run_eq]

/-- After any history, `assess` on the host's words of `k` and `r` returns the word of the
specification's grade with code 0 when the finding fits, and the grade word 3 with code 6
otherwise. -/
theorem assess_spec (a : Airport) (f : Finding) (h : List Event) (k r : Key) :
    assess (encodeAirport a) (findingWord f) (runWords k h) (runWords r h) =
      if fits f (Evidence.of h k) (Evidence.of h r) then (gradeWord (Graded a f h k r), 0)
      else (3, 6) := by
  rw [runWords_spec, runWords_spec, assess_values]
  rfl

end Demos.ATC.Inspection
