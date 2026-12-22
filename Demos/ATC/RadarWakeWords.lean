module

public import Demos.ATC.RadarWakeCases

@[expose] public section

/-! The radar wake checks on machine words.  Every input is one unsigned 64-bit word.  Each call
checks every code word against its range before it decodes, returns a code of its own for the
first malformed input in argument order, and otherwise computes the source function of
`Demos/ATC/RadarWake.lean` on the decoded values.  Distances, the gap, identities, and visits are
any words.

| Word | Values |
|---|---|
| table | 0 Table 5-5-1 (directly behind), 1 Table 5-5-2 (on approach) |
| category | 0 A, 1 B, 2 C, 3 D, 4 E, 5 F, 6 G, 7 H, 8 I |
| fact | 0 unknown, 1 yes, 2 no, 3 conflict |
| clause | 0 3-9-6(f), 1 (g), 2 (h), 3 (i), 4 (j), 5 (k), 6 (l), 7 (m), 8 3-9-7, 9 3-9-8, 10 3-9-9 |
| kind | 0 hold-for-wake notification, 1 traffic advisory, 2 other communication |
| flag | 0 false, 1 true |
| distance | 0 meets, 1 short, 2 straddle, 3 missing, 4 inconsistent, 5 none |
| applicability | 0 applies, 1 not applicable, 2 not at threshold, 3 unknown, 4 inconsistent |
| grade | 0 met, 1 failed, 2 pending, 3 unknown, 4 inconsistent, 5 out of scope |
| geometry | 0 below 700 ft (single runway), 1 from 700 to under 2500 ft, 2 2500 ft or more |

| Code | Meaning |
|---|---|
| 0 | the words were well formed and the results are the source functions' |
| 1 | malformed table word |
| 2 | malformed category word |
| 3 | malformed fact word |
| 4 | malformed clause word |
| 5 | malformed kind word |
| 6 | malformed flag word |

On malformed words every distance, applicability, and grade word of the result is 3 (missing or
unknown), the presence bit, the minimum, and the match bit are 0, and the geometry word is the
geometry of the gap, which any word encodes. -/

namespace Demos.ATC.RadarWake

open Demos.ATC (WakeClass)

/-! ## Words of the enumerations -/

def tableWord : Table → UInt64
  | .directlyBehind => 0 | .onApproach => 1

def tableOf (w : UInt64) : Table := if w = 0 then .directlyBehind else .onApproach

def categoryWord : WakeClass → UInt64
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5 | .G => 6 | .H => 7 | .I => 8

def categoryOf (w : UInt64) : WakeClass :=
  if w = 0 then .A else if w = 1 then .B else if w = 2 then .C else if w = 3 then .D
  else if w = 4 then .E else if w = 5 then .F else if w = 6 then .G else if w = 7 then .H
  else .I

def factWord : Fact → UInt64
  | .unknown => 0 | .yes => 1 | .no => 2 | .conflict => 3

def factOf (w : UInt64) : Fact :=
  if w = 0 then .unknown else if w = 1 then .yes else if w = 2 then .no else .conflict

def clauseWord : Clause → UInt64
  | .f396 => 0 | .g396 => 1 | .h396 => 2 | .i396 => 3 | .j396 => 4 | .k396 => 5 | .l396 => 6
  | .m396 => 7 | .s397 => 8 | .s398 => 9 | .s399 => 10

def clauseOf (w : UInt64) : Clause :=
  if w = 0 then .f396 else if w = 1 then .g396 else if w = 2 then .h396 else if w = 3 then .i396
  else if w = 4 then .j396 else if w = 5 then .k396 else if w = 6 then .l396
  else if w = 7 then .m396 else if w = 8 then .s397 else if w = 9 then .s398 else .s399

def kindWord : Kind → UInt64
  | .holdForWake => 0 | .trafficAdvisory => 1 | .other => 2

def kindOf (w : UInt64) : Kind :=
  if w = 0 then .holdForWake else if w = 1 then .trafficAdvisory else .other

def distanceWord : Distance → UInt64
  | .meets => 0 | .short => 1 | .straddle => 2 | .missing => 3 | .inconsistent => 4 | .none => 5

def applicabilityWord : Applicability → UInt64
  | .applies => 0 | .notApplicable => 1 | .notAtThreshold => 2 | .unknown => 3 | .inconsistent => 4

def gradeWord : Grade → UInt64
  | .met => 0 | .failed => 1 | .pending => 2 | .unknown => 3 | .inconsistent => 4
  | .outOfScope => 5

def geometryWord : Geometry → UInt64
  | .single => 0 | .procedure => 1 | .wide => 2

def bit (b : Bool) : UInt64 := if b then 1 else 0

/-! ## Checks -/

def tableOk (w : UInt64) : Bool := tableWord (tableOf w) == w

def categoryOk (w : UInt64) : Bool := categoryWord (categoryOf w) == w

def factOk (w : UInt64) : Bool := factWord (factOf w) == w

def clauseOk (w : UInt64) : Bool := clauseWord (clauseOf w) == w

def kindOk (w : UInt64) : Bool := kindWord (kindOf w) == w

def flagOk (w : UInt64) : Bool := w == 0 || w == 1

/-- The words of the findings of a substitution, in the order of `Findings`. -/
structure FindingsWords where
  overall : UInt64
  clause : UInt64
  cell : UInt64
  method : UInt64
  authorization : UInt64
  timing : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeFindings (x : Findings) : FindingsWords :=
  ⟨gradeWord x.overall, gradeWord x.clause, gradeWord x.cell, gradeWord x.method,
    gradeWord x.authorization, gradeWord x.timing⟩

/-- The findings words of malformed input: every grade word 3. -/
def unknownFindings : FindingsWords := ⟨3, 3, 3, 3, 3, 3⟩

def FindingsWords.list (x : FindingsWords) : List UInt64 :=
  [x.overall, x.clause, x.cell, x.method, x.authorization, x.timing]

/-! ## The calls -/

/-- The cell of a table.  Inputs: the table word, the leader's category word, the follower's
category word.  Outputs: the presence bit, the minimum in milli-NM (0 for an empty cell), and the
code. -/
def cell (table leader follower : UInt64) : UInt64 × UInt64 × UInt64 :=
  if tableOk table then
    if categoryOk leader && categoryOk follower then
      let m := tableCell (tableOf table) (categoryOf leader) (categoryOf follower)
      (if m == 0 then 0 else 1, m, 0)
    else (0, 0, 2)
  else (0, 0, 1)

/-- The distance test against a cell.  Inputs: the table word, the leader's and the follower's
category words, the fact word of the distance's currency at the check, and the lower and upper
bounds of the distance in milli-NM.  Outputs: the distance word, the cell's minimum in milli-NM,
and the code. -/
def distance (table leader follower current lo hi : UInt64) : UInt64 × UInt64 × UInt64 :=
  if tableOk table then
    if categoryOk leader && categoryOk follower then
      if factOk current then
        (distanceWord (assessDistance (tableOf table) (categoryOf leader) (categoryOf follower)
            (factOf current) lo hi),
          tableCell (tableOf table) (categoryOf leader) (categoryOf follower), 0)
      else (3, 0, 3)
    else (3, 0, 2)
  else (3, 0, 1)

/-- The NOWGT test for one ordered pair.  Inputs: the fact words of the NOWGT indication on the
leader and on the follower, the fact word of the distance's currency, and the lower and upper
bounds.  Outputs: the distance word against 10 NM and the code. -/
def nowgt (leader follower current lo hi : UInt64) : UInt64 × UInt64 :=
  if factOk leader && factOk follower && factOk current then
    (distanceWord (assessNowgt (factOf leader) (factOf follower) (factOf current) lo hi), 0)
  else (3, 3)

/-- The on-approach test.  Inputs: the fact words that the follower is an arrival approaching
behind the leader, that both approach the same runway, and that they approach parallel runways,
the centerline gap of the parallels in whole feet rounded down, and the fact word that the leader
is over its landing threshold at the check.  Outputs: the applicability word of Table 5-5-2 and
the code. -/
def approach (behind same parallel gap over : UInt64) : UInt64 × UInt64 :=
  if factOk behind && factOk same && factOk parallel && factOk over then
    (applicabilityWord
      (assessApproach (factOf behind) (factOf same) (factOf parallel) gap (factOf over)), 0)
  else (3, 3)

/-- The radar substitution.  Inputs: the clause word, the leader's and the follower's category
words, and the fact words that the radar method applies, that it is authorized for the
operation, that the separation was established no later than the follower became airborne, and
that the follower has become airborne.  Outputs: the six grade words of `Findings` and the
code. -/
def substitute (clause leader follower method authorized established airborne : UInt64) :
    FindingsWords × UInt64 :=
  if clauseOk clause then
    if categoryOk leader && categoryOk follower then
      if factOk method && factOk authorized && factOk established && factOk airborne then
        (encodeFindings (assessSubstitution (clauseOf clause) (categoryOf leader)
          (categoryOf follower) (factOf method) (factOf authorized) (factOf established)
          (factOf airborne)), 0)
      else (unknownFindings, 3)
    else (unknownFindings, 2)
  else (unknownFindings, 4)

/-- The parallel procedure for I following E.  Inputs: the leader's and the follower's category
words, the fact word of parallel departures, the centerline gap in whole feet rounded down, and
the fact words that the caution was issued, that the instructions for lateral separation were
issued, and that an instruction let the follower pass behind.  Outputs: the grade word, the
geometry word of the gap, and the code. -/
def parallelIE (leader follower parallel gap caution lateral passBehind : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let g := geometryWord (geometryOf gap)
  if categoryOk leader && categoryOk follower then
    if factOk parallel && factOk caution && factOk lateral && factOk passBehind then
      (gradeWord (assessParallel (categoryOf leader) (categoryOf follower) (factOf parallel) gap
        (factOf caution) (factOf lateral) (factOf passBehind)), g, 0)
    else (3, g, 3)
  else (3, g, 2)

/-- One observed communication against the affected aircraft and visit.  Inputs: the affected
aircraft, its visit, and the observation's kind word, aircraft, and visit.  Outputs: 1 for a
specific hold-for-wake notification to the affected aircraft on that visit, 0 otherwise, and the
code. -/
def matchNotice (aircraft visit kind noteAircraft noteVisit : UInt64) : UInt64 × UInt64 :=
  if kindOk kind then (bit (isSpecific aircraft visit ⟨kindOf kind, noteAircraft, noteVisit⟩), 0)
  else (0, 5)

/-- The notification finding.  Inputs: the fact word that the hold is necessary, the flag of a
specific notification among the observations at the check, and the fact words that the
opportunity to communicate is still open and that the record is complete.  Outputs: the grade
word and the code. -/
def notice (need notified opened complete : UInt64) : UInt64 × UInt64 :=
  if factOk need then
    if flagOk notified then
      if factOk opened && factOk complete then
        (gradeWord (assessNotice (factOf need) (notified == 1) (factOf opened) (factOf complete)),
          0)
      else (3, 3)
    else (3, 6)
  else (3, 3)

/-! ## Decoding encoded words -/

theorem tableOf_word (x : Table) : tableOf (tableWord x) = x := by cases x <;> rfl
theorem categoryOf_word (x : WakeClass) : categoryOf (categoryWord x) = x := by cases x <;> rfl
theorem factOf_word (x : Fact) : factOf (factWord x) = x := by cases x <;> rfl
theorem clauseOf_word (x : Clause) : clauseOf (clauseWord x) = x := by cases x <;> rfl
theorem kindOf_word (x : Kind) : kindOf (kindWord x) = x := by cases x <;> rfl

theorem tableOk_iff {w : UInt64} : tableOk w = true ↔ ∃ x, tableWord x = w := by
  unfold tableOk; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, tableOf_word]⟩

theorem categoryOk_iff {w : UInt64} : categoryOk w = true ↔ ∃ x, categoryWord x = w := by
  unfold categoryOk; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, categoryOf_word]⟩

theorem factOk_iff {w : UInt64} : factOk w = true ↔ ∃ x, factWord x = w := by
  unfold factOk; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, factOf_word]⟩

theorem clauseOk_iff {w : UInt64} : clauseOk w = true ↔ ∃ x, clauseWord x = w := by
  unfold clauseOk; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, clauseOf_word]⟩

theorem kindOk_iff {w : UInt64} : kindOk w = true ↔ ∃ x, kindWord x = w := by
  unfold kindOk; rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, kindOf_word]⟩

theorem flagOk_iff {w : UInt64} : flagOk w = true ↔ ∃ b, bit b = w := by
  unfold flagOk bit
  constructor
  · intro h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩; cases b <;> decide

theorem tableOk_word (x : Table) : tableOk (tableWord x) = true := tableOk_iff.mpr ⟨x, rfl⟩
theorem categoryOk_word (x : WakeClass) : categoryOk (categoryWord x) = true :=
  categoryOk_iff.mpr ⟨x, rfl⟩
theorem factOk_word (x : Fact) : factOk (factWord x) = true := factOk_iff.mpr ⟨x, rfl⟩
theorem clauseOk_word (x : Clause) : clauseOk (clauseWord x) = true := clauseOk_iff.mpr ⟨x, rfl⟩
theorem kindOk_word (x : Kind) : kindOk (kindWord x) = true := kindOk_iff.mpr ⟨x, rfl⟩
theorem flagOk_bit (b : Bool) : flagOk (bit b) = true := flagOk_iff.mpr ⟨b, rfl⟩

theorem bit_one (b : Bool) : (bit b == 1) = b := by cases b <;> rfl

/-! ## The calls on the words of values -/

theorem cell_values (t : Table) (l f : WakeClass) :
    cell (tableWord t) (categoryWord l) (categoryWord f) =
      (if tableCell t l f == 0 then 0 else 1, tableCell t l f, 0) := by
  simp only [cell, tableOk_word, categoryOk_word, Bool.and_self, ite_true, tableOf_word,
    categoryOf_word]

theorem distance_values (t : Table) (l f : WakeClass) (c : Fact) (lo hi : UInt64) :
    distance (tableWord t) (categoryWord l) (categoryWord f) (factWord c) lo hi =
      (distanceWord (assessDistance t l f c lo hi), tableCell t l f, 0) := by
  simp only [distance, tableOk_word, categoryOk_word, factOk_word, Bool.and_self, ite_true,
    tableOf_word, categoryOf_word, factOf_word]

theorem nowgt_values (leader follower c : Fact) (lo hi : UInt64) :
    nowgt (factWord leader) (factWord follower) (factWord c) lo hi =
      (distanceWord (assessNowgt leader follower c lo hi), 0) := by
  simp only [nowgt, factOk_word, Bool.and_self, ite_true, factOf_word]

theorem approach_values (behind same parallel : Fact) (gap : UInt64) (over : Fact) :
    approach (factWord behind) (factWord same) (factWord parallel) gap (factWord over) =
      (applicabilityWord (assessApproach behind same parallel gap over), 0) := by
  simp only [approach, factOk_word, Bool.and_self, ite_true, factOf_word]

theorem substitute_values (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    substitute (clauseWord c) (categoryWord l) (categoryWord f) (factWord m) (factWord a)
        (factWord e) (factWord b) =
      (encodeFindings (assessSubstitution c l f m a e b), 0) := by
  simp only [substitute, clauseOk_word, categoryOk_word, factOk_word, Bool.and_self, ite_true,
    clauseOf_word, categoryOf_word, factOf_word]

theorem parallel_values (l f : WakeClass) (p : Fact) (gap : UInt64) (c i b : Fact) :
    parallelIE (categoryWord l) (categoryWord f) (factWord p) gap (factWord c) (factWord i)
        (factWord b) =
      (gradeWord (assessParallel l f p gap c i b), geometryWord (geometryOf gap), 0) := by
  simp only [parallelIE, categoryOk_word, factOk_word, Bool.and_self, ite_true, categoryOf_word,
    factOf_word]

theorem match_values (a v : UInt64) (n : Note) :
    matchNotice a v (kindWord n.kind) n.aircraft n.visit = (bit (isSpecific a v n), 0) := by
  simp only [matchNotice, kindOk_word, ite_true, kindOf_word]

theorem notice_values (need : Fact) (n : Bool) (o c : Fact) :
    notice (factWord need) (bit n) (factWord o) (factWord c) =
      (gradeWord (assessNotice need n o c), 0) := by
  simp only [notice, factOk_word, flagOk_bit, Bool.and_self, ite_true, factOf_word, bit_one]

/-! ## The words against the statements -/

/-- On valid words, `cell` reports presence 1 with the minimum exactly when the table lists the
minimum for the pair, and presence 0 exactly for an empty cell. -/
theorem cell_words (t : Table) (l f : WakeClass) (m : Nat) :
    ((cell (tableWord t) (categoryWord l) (categoryWord f)).1 = 1 ∧
        (cell (tableWord t) (categoryWord l) (categoryWord f)).2.1.toNat = m) ↔
      Minimum t l f m := by
  rw [cell_values, ← cell_minimum]
  by_cases z : tableCell t l f = 0
  · simp [z]; omega
  · simp only [z, beq_iff_eq, ite_false, true_and]
    constructor
    · rintro rfl
      exact ⟨rfl, fun e => z (UInt64.toNat_inj.mp (by simpa using e))⟩
    · exact fun h => h.1

theorem cell_words_blank (t : Table) (l f : WakeClass) :
    (cell (tableWord t) (categoryWord l) (categoryWord f)).1 = 0 ↔ Blank t l f := by
  rw [cell_values, ← cell_blank]
  by_cases z : tableCell t l f = 0 <;> simp [z]

/-- The observations at the check, as the host folds the `matchNotice` replies with `||`: 1
exactly when one is a specific hold-for-wake notification to the aircraft on the visit. -/
def foldNotes (a v : UInt64) (obs : List Note) : UInt64 :=
  bit (obs.any fun n => (matchNotice a v (kindWord n.kind) n.aircraft n.visit).1 == 1)

theorem foldNotes_spec (a v : UInt64) (obs : List Note) :
    foldNotes a v obs = bit (decide (Notified a v obs)) := by
  unfold foldNotes
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← notified_iff]
  simp only [match_values, bit_one]

end Demos.ATC.RadarWake
