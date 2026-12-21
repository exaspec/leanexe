module

public import Demos.ATC.DepartProof

@[expose] public section

/-! The departure monitor on 64-bit words.  One call takes the key of the addressed visit, that
visit's state word, the key of the record, and three words that describe the record: the mode, the
act, and a mask of judgments.  It returns the next state word, a reply code, and one grade for each
test.

The state word holds the seven flags in bits 0 to 6: clearance, instructed, position, occupied,
started, spent, and conflict.  The well-formed state words are exactly the words of the flags that
some history produces.  The judgment mask holds `separated`, `assured`, `reason`, `need`, and
`safety` in bits 0 to 4.  Acts 0 to 6 are line up and wait, takeoff clearance, cancellation,
entry, roll, rejected takeoff, and exit.  Mode 0 is a proposal and mode 1 an observation.

| Code | Meaning |
|---:|---|
| 0 | Malformed input.  The state word returns as received and nothing is recorded. |
| 1 | Proposal: every test of the act is met. |
| 2 | Proposal: some test of the act failed. |
| 3 | Observation recorded: every test of the act was met. |
| 4 | Observation recorded although some test of the act failed. |
| 5 | Record with another operation key.  The state word returns as received. |
| 6 | Record with this visit's operation key and another airport, strip, or aircraft.  The state
word returns as received. |

Each grade is 0 when the test does not concern the act, 1 when it is met, and 2 when it fails.
Codes 0, 5, and 6 come with nine zero grades.  Code 6 treats operation keys as unique across
airports, and only a host that passes a record to the words of other keys can receive it.  A
roll's `authority` grade is current takeoff authority, which includes the absence of a conflict,
and its `conflict` grade names that cause separately.  The theorems below state every result
for every word, and a series of calls from the state word 0 against the independent
specification. -/

namespace Demos.ATC.Depart

/-- The words of a visit: airport, physical strip, aircraft, and operation. -/
structure Key where
  airport : UInt64
  strip : UInt64
  aircraft : UInt64
  operation : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The visit that a key names. -/
def Key.visit (k : Key) : Visit :=
  ⟨⟨⟨k.airport.toNat⟩, ⟨k.strip.toNat⟩⟩, ⟨k.aircraft.toNat⟩, ⟨k.operation.toNat⟩⟩

def Key.same (a b : Key) : Bool :=
  a.airport == b.airport && a.strip == b.strip && a.aircraft == b.aircraft &&
    a.operation == b.operation

/-- The flags in bits 0 to 6. -/
def pack (s : Flags) : UInt64 :=
  (if s.clearance then 1 else 0) + (if s.instructed then 2 else 0) +
    (if s.position then 4 else 0) + (if s.occupied then 8 else 0) +
    (if s.started then 16 else 0) + (if s.spent then 32 else 0) + (if s.conflict then 64 else 0)

def unpack (x : UInt64) : Flags :=
  ⟨x &&& 1 != 0, x &&& 2 != 0, x &&& 4 != 0, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0,
    x &&& 64 != 0⟩

/-- A state word that holds only the seven flags, in a combination that some history produces. -/
def stateOk (x : UInt64) : Bool := x < 128 && (unpack x).reachable

def Act.code : Act → UInt64
  | .lineUp => 0
  | .clear => 1
  | .cancel => 2
  | .enter => 3
  | .roll => 4
  | .reject => 5
  | .exit => 6

def actOf (w : UInt64) : Act :=
  if w = 0 then .lineUp else if w = 1 then .clear else if w = 2 then .cancel
  else if w = 3 then .enter else if w = 4 then .roll else if w = 5 then .reject else .exit

def Judgment.mask (j : Judgment) : UInt64 :=
  (if j.separated then 1 else 0) + (if j.assured then 2 else 0) + (if j.reason then 4 else 0) +
    (if j.need then 8 else 0) + (if j.safety then 16 else 0)

def judgmentOf (m : UInt64) : Judgment :=
  ⟨m &&& 1 != 0, m &&& 2 != 0, m &&& 4 != 0, m &&& 8 != 0, m &&& 16 != 0⟩

/-- One word for each test, in the order of `Test`: 0 when the test does not concern the act, 1
when it is met, and 2 when it fails. -/
structure Grades where
  fresh : UInt64
  separation : UInt64
  outstanding : UInt64
  reason : UInt64
  need : UInt64
  safety : UInt64
  entry : UInt64
  authority : UInt64
  conflict : UInt64
  deriving DecidableEq, Repr, Inhabited

def Grades.none : Grades := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Grades.get (g : Grades) : Test → UInt64
  | .fresh => g.fresh
  | .separation => g.separation
  | .outstanding => g.outstanding
  | .reason => g.reason
  | .need => g.need
  | .safety => g.safety
  | .entry => g.entry
  | .authority => g.authority
  | .conflict => g.conflict

def mark (b : Bool) : UInt64 := if b then 1 else 2

/-- The grades of the tests that concern the act. -/
def grades (a : Act) (f : Findings) : Grades :=
  match a with
  | .lineUp => ⟨mark f.fresh, 0, 0, 0, 0, 0, 0, 0, mark f.conflict⟩
  | .clear => ⟨mark f.fresh, mark f.separation, 0, 0, 0, 0, 0, 0, mark f.conflict⟩
  | .cancel => ⟨0, 0, mark f.outstanding, mark f.reason, mark f.need, mark f.safety, 0, 0, 0⟩
  | .enter => ⟨0, 0, 0, 0, 0, 0, mark f.entry, 0, 0⟩
  | .roll => ⟨0, mark f.separation, 0, 0, 0, 0, 0, mark f.authority, mark f.conflict⟩
  | .reject => Grades.none
  | .exit => Grades.none

/-- One call.  See the module documentation for the words. -/
def depart (visit : Key) (state : UInt64) (record : Key) (mode act mask : UInt64) :
    UInt64 × UInt64 × Grades :=
  if stateOk state && mode ≤ 1 && act ≤ 6 && mask ≤ 31 then
    if Key.same record visit then
      let s := unpack state
      let a := actOf act
      let f := assess s a (judgmentOf mask)
      if mode = 1 then (pack (next s a), if f.ok then 3 else 4, grades a f)
      else (state, if f.ok then 1 else 2, grades a f)
    else (state, if record.operation = visit.operation then 6 else 5, Grades.none)
  else (state, 0, Grades.none)

/-! Words of flags, acts, and judgments. -/

theorem pack_spec (s : Flags) : unpack (pack s) = s ∧ pack s < 128 := by
  have all : ∀ c i p o st sp k : Bool,
      let t : Flags := ⟨c, i, p, o, st, sp, k⟩
      unpack (pack t) = t ∧ pack t < 128 := by decide +kernel
  exact all _ _ _ _ _ _ _

theorem pack_unpack {x : UInt64} (small : x < 128) : pack (unpack x) = x := by
  have all : ∀ n < 128, pack (unpack (UInt64.ofNat n)) = UInt64.ofNat n := by decide +kernel
  have eq := all x.toNat (by simpa [UInt64.lt_iff_toNat_lt] using small)
  rwa [UInt64.ofNat_toNat] at eq

/-- The well-formed state words are the words of reachable flags. -/
theorem stateOk_iff (x : UInt64) :
    stateOk x = true ↔ ∃ s : Flags, s.reachable = true ∧ pack s = x := by
  constructor
  · intro ok
    simp only [stateOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨unpack x, ok.2, pack_unpack ok.1⟩
  · rintro ⟨s, r, rfl⟩
    simp [stateOk, (pack_spec s).1, (pack_spec s).2, r]

/-- For any visit, a state word is well-formed exactly when it is the word of the flags after
some history of that visit. -/
theorem stateOk_history (v : Visit) (x : UInt64) :
    stateOk x = true ↔ ∃ h, pack (run v h) = x := by
  rw [stateOk_iff]
  constructor
  · rintro ⟨s, r, rfl⟩
    obtain ⟨h, eq⟩ := (reachable_iff v s).mp r
    exact ⟨h, by rw [eq]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨run v h, run_reachable v h, rfl⟩

theorem actOf_code (a : Act) : actOf a.code = a := by
  cases a <;> rfl

theorem code_actOf {w : UInt64} (small : w ≤ 6) : (actOf w).code = w := by
  have all : ∀ n < 7, (actOf (UInt64.ofNat n)).code = UInt64.ofNat n := by decide +kernel
  have eq := all w.toNat (by rw [UInt64.le_iff_toNat_le] at small; simp at small; omega)
  rwa [UInt64.ofNat_toNat] at eq

theorem code_le (a : Act) : a.code ≤ 6 := by
  cases a <;> decide

theorem judgmentOf_mask (j : Judgment) : judgmentOf j.mask = j ∧ j.mask ≤ 31 := by
  have all : ∀ a b c d e : Bool,
      let t : Judgment := ⟨a, b, c, d, e⟩
      judgmentOf t.mask = t ∧ t.mask ≤ 31 := by decide +kernel
  exact all _ _ _ _ _

theorem mask_judgmentOf {m : UInt64} (small : m ≤ 31) : (judgmentOf m).mask = m := by
  have all : ∀ n < 32, (judgmentOf (UInt64.ofNat n)).mask = UInt64.ofNat n := by decide +kernel
  have eq := all m.toNat (by rw [UInt64.le_iff_toNat_le] at small; simp at small; omega)
  rwa [UInt64.ofNat_toNat] at eq

theorem Key.same_iff (a b : Key) : Key.same a b = true ↔ a = b := by
  obtain ⟨w, x, y, z⟩ := a
  obtain ⟨w', x', y', z'⟩ := b
  simp [Key.same, and_assoc]

theorem Key.visit_inj {a b : Key} : a.visit = b.visit ↔ a = b := by
  obtain ⟨w, x, y, z⟩ := a
  obtain ⟨w', x', y', z'⟩ := b
  simp [Key.visit, UInt64.toNat_inj, and_assoc]

/-! Every result for every word. -/

/-- The words that the call accepts: a well-formed state word, a mode of 0 or 1, an act of 0 to
6, and a mask of at most 31. -/
def WellFormed (state mode act mask : UInt64) : Prop :=
  stateOk state = true ∧ mode ≤ 1 ∧ act ≤ 6 ∧ mask ≤ 31

theorem depart_malformed (visit record : Key) {state mode act mask : UInt64}
    (bad : ¬ WellFormed state mode act mask) :
    depart visit state record mode act mask = (state, 0, Grades.none) := by
  unfold WellFormed at bad
  have : (stateOk state && decide (mode ≤ 1) && decide (act ≤ 6) && decide (mask ≤ 31)) =
      false := by
    simpa [and_assoc] using bad
  simp [depart, this]

theorem depart_other (visit record : Key) {state mode act mask : UInt64}
    (ok : WellFormed state mode act mask) (other : record ≠ visit) :
    depart visit state record mode act mask =
      (state, if record.operation = visit.operation then 6 else 5, Grades.none) := by
  obtain ⟨s, m, a, k⟩ := ok
  have diff : Key.same record visit = false := by
    cases h : Key.same record visit
    · rfl
    · exact absurd ((Key.same_iff _ _).mp h) other
  simp [depart, s, m, a, k, diff]

theorem depart_addressed (visit : Key) {state mode act mask : UInt64}
    (ok : WellFormed state mode act mask) :
    depart visit state visit mode act mask =
      let s := unpack state
      let a := actOf act
      let f := assess s a (judgmentOf mask)
      if mode = 1 then (pack (next s a), if f.ok then 3 else 4, grades a f)
      else (state, if f.ok then 1 else 2, grades a f) := by
  obtain ⟨s, m, a, k⟩ := ok
  have same : Key.same visit visit = true := (Key.same_iff _ _).mpr rfl
  simp only [depart, s, m, a, k, same, decide_true, Bool.and_self, ite_true]

theorem mark_ne_zero (b : Bool) : mark b ≠ 0 := by
  cases b <;> decide

theorem mark_eq_one (b : Bool) : mark b = 1 ↔ b = true := by
  cases b <;> decide

theorem mark_eq_two (b : Bool) : mark b = 2 ↔ b = false := by
  cases b <;> decide

/-- What an observed act does to the flags of a well-formed state word, whatever its findings.
An unauthorized roll is recorded as an authorized one is. -/
theorem observed_effect (visit : Key) {state act mask : UInt64}
    (ok : WellFormed state 1 act mask) :
    unpack (depart visit state visit 1 act mask).1 = next (unpack state) (actOf act) := by
  rw [depart_addressed visit ok]
  simp [(pack_spec _).1]

/-- The effects of a roll, a cancellation, a rejected takeoff, and an exit on the flags.  A
cancellation during the roll keeps occupancy, the started roll, and the spent visit.  A rejected
takeoff records occupancy, and an exit ends it. -/
theorem effects (s : Flags) :
    next s .roll =
        { s with position := false, occupied := true, started := true, spent := true } ∧
      next s .cancel = { s with clearance := false, instructed := false, conflict := false } ∧
      next s .reject =
        { s with clearance := false, position := false, occupied := true, started := true,
                 spent := true, conflict := false } ∧
      next s .exit =
        { s with clearance := false, position := false, occupied := false, spent := true,
                 conflict := false } :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem grades_get (a : Act) (f : Findings) (t : Test) :
    ((grades a f).get t = 0 ↔ ¬ Applies a t) ∧
      ((grades a f).get t = 1 ↔ Applies a t ∧ f.get t = true) ∧
      ((grades a f).get t = 2 ↔ Applies a t ∧ f.get t = false) := by
  cases a <;> cases t <;>
    simp [grades, Grades.get, Grades.none, Applies, Findings.get, mark_ne_zero, mark_eq_one,
      mark_eq_two]

theorem assess_inapplicable (s : Flags) (j : Judgment) {a : Act} {t : Test}
    (no : ¬ Applies a t) : (assess s a j).get t = true := by
  cases a <;> cases t <;> simp_all [Applies, assess, Findings.get, met]

theorem ok_applies (s : Flags) (a : Act) (j : Judgment) :
    (assess s a j).ok = true ↔ ∀ t, Applies a t → (assess s a j).get t = true := by
  rw [Findings.ok_iff]
  constructor
  · exact fun all t _ => all t
  · intro all t
    by_cases app : Applies a t
    · exact all t app
    · exact assess_inapplicable s j app

theorem mark_le (b : Bool) : mark b ≤ 2 := by
  cases b <;> decide

theorem grades_le (a : Act) (f : Findings) (t : Test) : (grades a f).get t ≤ 2 := by
  cases a <;> cases t <;> simp [grades, Grades.get, Grades.none, mark_le]

/-- On every word tuple the code is at most 6, every grade is at most 2, and the code is 0
exactly for malformed words. -/
theorem depart_bounds (visit : Key) (state : UInt64) (record : Key) (mode act mask : UInt64) :
    let out := depart visit state record mode act mask
    out.2.1 ≤ 6 ∧ (∀ t, out.2.2.get t ≤ 2) ∧ (out.2.1 = 0 ↔ ¬ WellFormed state mode act mask) := by
  intro out
  by_cases ok : WellFormed state mode act mask
  · by_cases same : record = visit
    · subst same
      have eq := depart_addressed record ok
      simp only [out, eq]
      by_cases m1 : mode = 1
      · subst m1
        simp only [ite_true]
        refine ⟨?_, grades_le _ _, ?_⟩ <;>
          cases (assess (unpack state) (actOf act) (judgmentOf mask)).ok <;> simp [ok]
      · simp only [m1, ite_false]
        refine ⟨?_, grades_le _ _, ?_⟩ <;>
          cases (assess (unpack state) (actOf act) (judgmentOf mask)).ok <;> simp [ok]
    · simp only [out, depart_other visit record ok same]
      refine ⟨?_, fun t => by cases t <;> simp [Grades.get, Grades.none], ?_⟩ <;>
        split <;> simp [ok]
  · simp only [out, depart_malformed visit record ok]
    exact ⟨by decide, fun t => by cases t <;> simp [Grades.get, Grades.none], by simp [ok]⟩

/-! A series of calls for one addressed visit. -/

/-- The words of one call after the addressed visit's key and state: the record's key, mode,
act, and judgment mask. -/
structure Call where
  key : Key
  mode : UInt64
  act : UInt64
  mask : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The record that a call's words describe, when the mode, act, and mask are valid. -/
def Call.record? (c : Call) : Option Record :=
  if c.mode ≤ 1 ∧ c.act ≤ 6 ∧ c.mask ≤ 31 then
    some ⟨c.key.visit, if c.mode = 1 then .observe else .propose, actOf c.act, judgmentOf c.mask⟩
  else none

/-- The records of the calls with valid words, in order. -/
def history (cs : List Call) : List Record := cs.filterMap Call.record?

def answer (k : Key) (state : UInt64) (c : Call) : UInt64 × UInt64 × Grades :=
  depart k state c.key c.mode c.act c.mask

/-- The state word after the calls, from the state word 0. -/
def final (k : Key) (cs : List Call) : UInt64 := cs.foldl (fun s c => (answer k s c).1) 0

def outputsFrom (k : Key) : UInt64 → List Call → List (UInt64 × UInt64 × Grades)
  | _, [] => []
  | s, c :: cs => answer k s c :: outputsFrom k (answer k s c).1 cs

/-- The results of each call, from the state word 0. -/
def outputs (k : Key) (cs : List Call) : List (UInt64 × UInt64 × Grades) := outputsFrom k 0 cs

/-- What the reply of one call means after the history `h` of the earlier calls' records, in the
terms of the specification. -/
def Meaning (k : Key) (h : List Record) (c : Call) (out : UInt64 × UInt64 × Grades) : Prop :=
  match c.record? with
  | none => out.2.1 = 0 ∧ out.2.2 = Grades.none
  | some r =>
    if r.visit = k.visit then
      (out.2.1 = 1 ∨ out.2.1 = 2 ∨ out.2.1 = 3 ∨ out.2.1 = 4) ∧
        (out.2.1 = 3 ∨ out.2.1 = 4 ↔ r.mode = .observe) ∧
        (out.2.1 = 1 ∨ out.2.1 = 3 ↔ Permitted h k.visit r.act r.judgment) ∧
        ∀ t, (out.2.2.get t = 0 ↔ ¬ Applies r.act t) ∧
          (out.2.2.get t = 1 ↔ Applies r.act t ∧ Meets h k.visit r.judgment r.act t) ∧
          (out.2.2.get t = 2 ↔ Applies r.act t ∧ ¬ Meets h k.visit r.judgment r.act t)
    else
      out.2.1 = (if c.key.operation = k.operation then 6 else 5) ∧ out.2.2 = Grades.none

/-- The code of a well-formed record of the addressed visit: 1 or 2 for a proposal, 3 or 4 for
an observation, odd when every test is met. -/
theorem code_of_meaning {k : Key} {h : List Record} {c : Call} {out : UInt64 × UInt64 × Grades}
    {r : Record} (m : Meaning k h c out) (rec : c.record? = some r) (vis : r.visit = k.visit) :
    out.2.1 =
      if r.mode = .observe then (if Permitted h k.visit r.act r.judgment then 3 else 4)
      else (if Permitted h k.visit r.act r.judgment then 1 else 2) := by
  simp only [Meaning, rec, vis, ite_true] at m
  obtain ⟨range, obsIff, permIff, _⟩ := m
  by_cases o : r.mode = .observe <;> by_cases p : Permitted h k.visit r.act r.judgment <;>
    simp only [o, p, ite_true, ite_false] <;>
    rcases range with e | e | e | e <;> simp_all

/-- The four codes of a well-formed record of the addressed visit. -/
theorem code_cases {k : Key} {h : List Record} {c : Call} {out : UInt64 × UInt64 × Grades}
    {r : Record} (m : Meaning k h c out) (rec : c.record? = some r) (vis : r.visit = k.visit) :
    (r.mode = .propose → Permitted h k.visit r.act r.judgment → out.2.1 = 1) ∧
      (r.mode = .propose → ¬ Permitted h k.visit r.act r.judgment → out.2.1 = 2) ∧
      (r.mode = .observe → Permitted h k.visit r.act r.judgment → out.2.1 = 3) ∧
      (r.mode = .observe → ¬ Permitted h k.visit r.act r.judgment → out.2.1 = 4) := by
  rw [code_of_meaning m rec vis]
  refine ⟨fun o p => ?_, fun o p => ?_, fun o p => ?_, fun o p => ?_⟩ <;> simp [o, p]

theorem history_concat (cs : List Call) (c : Call) :
    history (cs ++ [c]) = history cs ++ c.record?.toList := by
  simp only [history, List.filterMap_append]
  cases h : c.record? <;> simp [h]

theorem final_concat (k : Key) (cs : List Call) (c : Call) :
    final k (cs ++ [c]) = (answer k (final k cs) c).1 := by
  simp [final, List.foldl_append]

theorem record_some {c : Call} {r : Record} :
    c.record? = some r ↔ (c.mode ≤ 1 ∧ c.act ≤ 6 ∧ c.mask ≤ 31) ∧
      r = ⟨c.key.visit, if c.mode = 1 then .observe else .propose, actOf c.act,
        judgmentOf c.mask⟩ := by
  unfold Call.record?
  by_cases ok : c.mode ≤ 1 ∧ c.act ≤ 6 ∧ c.mask ≤ 31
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

theorem record_none {c : Call} : c.record? = none ↔ ¬ (c.mode ≤ 1 ∧ c.act ≤ 6 ∧ c.mask ≤ 31) := by
  unfold Call.record?
  split <;> simp_all

/-- One call on the state word of a history: the next state word is the word of the history with
the call's record, and the reply has its `Meaning`. -/
theorem answer_step (k : Key) (h : List Record) (c : Call) :
    (answer k (pack (run k.visit h)) c).1 = pack (run k.visit (h ++ c.record?.toList)) ∧
      Meaning k h c (answer k (pack (run k.visit h)) c) := by
  have ok : stateOk (pack (run k.visit h)) = true :=
    (stateOk_iff _).mpr ⟨_, run_reachable k.visit h, rfl⟩
  cases hr : c.record? with
  | none =>
    have bad : ¬ WellFormed (pack (run k.visit h)) c.mode c.act c.mask :=
      fun ⟨_, rest⟩ => record_none.mp hr rest
    rw [answer, depart_malformed k c.key bad]
    simp [Meaning, hr, Grades.none]
  | some r =>
    obtain ⟨⟨m, a, j⟩, rfl⟩ := record_some.mp hr
    have wf : WellFormed (pack (run k.visit h)) c.mode c.act c.mask := ⟨ok, m, a, j⟩
    by_cases same : c.key = k
    · have hk : c.key.visit = k.visit := by rw [same]
      have hrun := run_concat k.visit h
        ⟨c.key.visit, if c.mode = 1 then .observe else .propose, actOf c.act, judgmentOf c.mask⟩
      simp only [hk, ite_true] at hrun
      rw [answer, same, depart_addressed k wf]
      simp only [(pack_spec _).1, Option.toList_some, hrun]
      have perm := permitted_iff k.visit h (actOf c.act) (judgmentOf c.mask)
      have tests := assess_iff k.visit h (actOf c.act) (judgmentOf c.mask)
      by_cases mode1 : c.mode = 1
      · simp only [mode1, ite_true, step]
        refine ⟨by trivial, ?_⟩
        simp only [Meaning, hr, hk, ite_true, mode1]
        refine ⟨?_, ?_, ?_, ?_⟩
        · cases (assess (run k.visit h) (actOf c.act) (judgmentOf c.mask)).ok <;> simp
        · cases (assess (run k.visit h) (actOf c.act) (judgmentOf c.mask)).ok <;> simp
        · rw [← perm]
          cases (assess (run k.visit h) (actOf c.act) (judgmentOf c.mask)).ok <;> simp
        · intro t
          have g := grades_get (actOf c.act) (assess (run k.visit h) (actOf c.act)
            (judgmentOf c.mask)) t
          rw [← tests t]
          simpa using g
      · simp only [mode1, ite_false, step]
        refine ⟨by trivial, ?_⟩
        simp only [Meaning, hr, hk, ite_true, mode1, ite_false]
        refine ⟨?_, ?_, ?_, ?_⟩
        · cases (assess (run k.visit h) (actOf c.act) (judgmentOf c.mask)).ok <;> simp
        · cases (assess (run k.visit h) (actOf c.act) (judgmentOf c.mask)).ok <;> simp
        · rw [← perm]
          cases (assess (run k.visit h) (actOf c.act) (judgmentOf c.mask)).ok <;> simp
        · intro t
          have g := grades_get (actOf c.act) (assess (run k.visit h) (actOf c.act)
            (judgmentOf c.mask)) t
          rw [← tests t]
          simpa using g
    · have hk : c.key.visit ≠ k.visit := fun eq => same (Key.visit_inj.mp eq)
      rw [answer, depart_other k c.key wf same]
      refine ⟨?_, ?_⟩
      · simp [run_concat, hk]
      · simp [Meaning, hr, hk]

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

theorem outputsFrom_append (k : Key) (s : UInt64) (cs ds : List Call) :
    outputsFrom k s (cs ++ ds) =
      outputsFrom k s cs ++ outputsFrom k (cs.foldl (fun s c => (answer k s c).1) s) ds := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [outputsFrom, ih]

theorem outputs_concat (k : Key) (cs : List Call) (c : Call) :
    outputs k (cs ++ [c]) = outputs k cs ++ [answer k (final k cs) c] := by
  simp [outputs, outputsFrom_append, outputsFrom, final]

theorem outputs_length (k : Key) (cs : List Call) : (outputs k cs).length = cs.length := by
  induction cs using Issued.concat_induction with
  | nil => rfl
  | concat cs c ih => simp [outputs_concat, ih]

theorem outputsFrom_length (k : Key) (s : UInt64) (cs : List Call) :
    (outputsFrom k s cs).length = cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [outputsFrom, ih]

theorem outputsFrom_get (k : Key) (s : UInt64) (cs : List Call) (n : Nat) (lt : n < cs.length) :
    (outputsFrom k s cs)[n]'(by rw [outputsFrom_length]; exact lt) =
      answer k ((cs.take n).foldl (fun s c => (answer k s c).1) s) cs[n] := by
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

/-- At every prefix of every series: the state word after call `n` holds the flags of the
history through call `n`, with each bit's meaning, and the reply to call `n` has its `Meaning`
on the history before it. -/
theorem series (k : Key) (cs : List Call) (n : Nat) (lt : n < cs.length) :
    let out := (outputs k cs)[n]'(by rw [outputs_length]; exact lt)
    stateOk out.1 = true ∧ Represents k.visit (history (cs.take (n + 1))) (unpack out.1) ∧
      Meaning k (history (cs.take n)) cs[n] out := by
  intro out
  have get : out = answer k (final k (cs.take n)) cs[n] := outputs_get k cs n lt
  have next : out.1 = final k (cs.take (n + 1)) := by
    rw [get, List.take_add_one, List.getElem?_eq_getElem lt, Option.toList_some, final_concat]
  refine ⟨?_, ?_, get ▸ answer_meaning k _ _⟩
  · rw [next, final_eq, stateOk_iff]
    exact ⟨_, run_reachable _ _, rfl⟩
  · rw [next, final_eq, (pack_spec _).1]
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

end Demos.ATC.Depart
