module

public import Demos.ATC.ArrivalCheck
public import Demos.ATC.ArrivalSpec

@[expose] public section

/-! The checker against the specification.  `Holds fs s` gives each flag its meaning over the
facts `fs` of one key.  The initial flags hold for the empty record, and one call of `advance`
keeps the relation for the record with one more fact.  `assess_trace` follows: after any sequence
of calls with well-formed tags from the initial state, `assess` returns the assessment that
`Reported` determines for the facts of the key, which every prefix of the sequence satisfies in
turn.  `observe_trace` gives the reply of each call.

`valid_iff` states that the valid state words are exactly the states that some sequence of
observations reaches, and `observe_invalid` and `assess_invalid` give the answers to other
words.  `interleaved`, `trace_others`, and `completion_own` concern several keys.  `frozen`,
`decided_stable`, and `met_requires_entry` state the freeze at the marking crossing, the
persistence of met and failed results, and the trigger. -/

namespace Demos.ATC.Arrival

open Demos.ATC.Findings (Outcome)

/-! ## Words and flags -/

theorem pack_spec (s : Flags) : unpack (pack s) = s ∧ pack s < 2048 := by
  have all : ∀ a b c d e f g h i j l : Bool,
      let t : Flags := ⟨a, b, c, d, e, f, g, h, i, j, l⟩
      unpack (pack t) = t ∧ pack t < 2048 := by decide +kernel
  exact all _ _ _ _ _ _ _ _ _ _ _

theorem pack_unpack {x : UInt64} (h : x < 2048) : pack (unpack x) = x := by
  have all : ∀ n : Fin 2048, pack (unpack (UInt64.ofNat n)) = UInt64.ofNat n := by
    decide +kernel
  have small : x.toNat < 2048 := by
    rw [UInt64.lt_iff_toNat_lt] at h
    exact h
  simpa using all ⟨x.toNat, small⟩

theorem valid_pack {s : Flags} (hs : s.consistent = true) : valid (pack s) = true := by
  simp [valid, (pack_spec s).1, (pack_spec s).2, hs]

theorem valid_iff_pack {x : UInt64} : valid x = true ↔ ∃ s, s.consistent = true ∧ pack s = x := by
  constructor
  · intro h
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨unpack x, h.2, pack_unpack h.1⟩
  · rintro ⟨s, hs, rfl⟩
    exact valid_pack hs

/-! ## The meaning of the flags -/

/-- `x` occurs before any marking crossing. -/
def Early (x : Fact) (fs : List Fact) : Prop := Occurs x (.marking ∉ ·) fs

/-- The arrival acknowledged an instruction to exit or hold short, or was observed exiting,
before any marking crossing. -/
def Assured (fs : List Fact) : Prop := Early .exitAck fs ∨ Early .holdAck fs ∨ Early .exitSeen fs

theorem early_snoc {x y : Fact} {fs : List Fact} :
    Early x (fs ++ [y]) ↔ Early x fs ∨ (y = x ∧ .marking ∉ fs) :=
  occurs_snoc

theorem assured_snoc {y : Fact} {fs : List Fact} :
    Assured (fs ++ [y]) ↔
      Assured fs ∨ ((y = .exitAck ∨ y = .holdAck ∨ y = .exitSeen) ∧ .marking ∉ fs) := by
  simp only [Assured, early_snoc]
  grind

/-- Each flag of a well-formed record states one property of its facts. -/
def Meaning (fs : List Fact) (s : Flags) : Prop :=
  s.rejected = false ∧
  (s.marked = true ↔ .marking ∈ fs) ∧
  (s.completed = true ↔ .completion ∈ fs) ∧
  (s.threshold = true ↔ .threshold ∈ fs) ∧
  (s.ahead = true ↔ Occurs .completion (.threshold ∉ ·) fs) ∧
  (s.passed = true ↔ Early .passed fs) ∧
  (s.rolled = true ↔ Early .rollout fs) ∧
  (s.assured = true ↔ Assured fs) ∧
  (s.lahso = true ↔ Early .lahsoAck fs) ∧
  (s.beyond = true ↔ Early .beyond fs) ∧
  (s.informed = true ↔ Early .informed fs)

def Holds (fs : List Fact) (s : Flags) : Prop :=
  (Malformed fs → s = .reject) ∧ (¬Malformed fs → Meaning fs s)

theorem holds_nil : Holds [] .initial := by
  refine ⟨fun h => absurd h not_malformed_nil, fun _ => ?_⟩
  simp [Meaning, Flags.initial, Early, Assured, not_occurs_nil]

theorem advance_reject (t : UInt64) : advance .reject t = .reject := by
  simp [advance, Flags.reject]

theorem consistent_of_holds {fs : List Fact} {s : Flags} (h : Holds fs s) :
    s.consistent = true := by
  by_cases bad : Malformed fs
  · rw [h.1 bad]
    decide
  obtain ⟨r, hm, hc, ht, ha, -⟩ := h.2 bad
  have ac : s.ahead = true → s.completed = true := fun x => hc.mpr (occurs_mem (ha.mp x))
  have cm : s.completed = true → s.marked = true := fun x =>
    hm.mpr (marking_of_completion bad (hc.mp x))
  have cat : s.completed = true → s.ahead = true ∨ s.threshold = true := fun x =>
    (occurs_first (by decide) (.inl (hc.mp x))).imp ha.mpr (fun o => ht.mpr (occurs_mem o))
  obtain ⟨m, c, th, a, p, ro, as, la, be, inf, rj⟩ := s
  simp only at r ac cm cat
  subst r
  revert ac cm cat
  cases m <;> cases c <;> cases th <;> cases a <;> simp [Flags.consistent]

theorem holds_advance {fs : List Fact} {s : Flags} (h : Holds fs s) (f : Fact) :
    Holds (fs ++ [f]) (advance s (tag f)) := by
  by_cases bad : Malformed fs
  · rw [h.1 bad, advance_reject]
    exact ⟨fun _ => rfl, fun nb => absurd (malformed_append bad [f]) nb⟩
  have cons := consistent_of_holds h
  obtain ⟨r, hm, hc, ht, ha, hp, hr, hs, hl, hb, hi⟩ := h.2 bad
  obtain ⟨m, c, th, a, p, ro, as, la, be, inf, rj⟩ := s
  simp only at r hm hc ht ha hp hr hs hl hb hi
  subst r
  simp only [Holds, Meaning, malformed_snoc, List.mem_append, List.mem_singleton, occurs_snoc,
    early_snoc, assured_snoc, bad, false_or, ← hm, ← hc, ← ht, ← ha, ← hp, ← hr, ← hs, ← hl,
    ← hb, ← hi]
  cases f <;> cases m <;> cases c <;> cases th <;> cases a <;>
    simp [advance, tag, Flags.reject, Flags.consistent] at cons ⊢

def flagsOf (fs : List Fact) : Flags := fs.foldl (fun s f => advance s (tag f)) .initial

theorem flagsOf_snoc (fs : List Fact) (f : Fact) :
    flagsOf (fs ++ [f]) = advance (flagsOf fs) (tag f) :=
  List.foldl_append

theorem holds_flagsOf (fs : List Fact) : Holds fs (flagsOf fs) := by
  induction fs using snoc_induction with
  | nil => exact holds_nil
  | snoc fs f ih => rw [flagsOf_snoc]; exact holds_advance ih f

theorem consistent_flagsOf (fs : List Fact) : (flagsOf fs).consistent = true :=
  consistent_of_holds (holds_flagsOf fs)

theorem rejected_iff {fs : List Fact} {s : Flags} (h : Holds fs s) :
    s.rejected = true ↔ Malformed fs := by
  by_cases bad : Malformed fs
  · simp [h.1 bad, bad, Flags.reject]
  · simp [(h.2 bad).1, bad]

/-! ## Every consistent flag vector -/

/-- Facts that reach the consistent flag vector `s`. -/
def witness (s : Flags) : List Fact :=
  if s.rejected then [.marking, .marking] else
  (if s.passed then [.passed] else []) ++ (if s.rolled then [.rollout] else []) ++
  (if s.assured then [.holdAck] else []) ++ (if s.lahso then [.lahsoAck] else []) ++
  (if s.beyond then [.beyond] else []) ++ (if s.informed then [.informed] else []) ++
  (if s.marked then
    (if s.completed then
      (if s.ahead then [.marking, .completion] ++ (if s.threshold then [.threshold] else [])
       else [.threshold, .marking, .completion])
     else [.marking] ++ (if s.threshold then [.threshold] else []))
   else (if s.threshold then [.threshold] else []))

theorem flagsOf_witness (s : Flags) (hs : s.consistent = true) : flagsOf (witness s) = s := by
  have all : ∀ a b c d e f g h i j l : Bool,
      let t : Flags := ⟨a, b, c, d, e, f, g, h, i, j, l⟩
      t.consistent = true → flagsOf (witness t) = t := by decide +kernel
  exact all _ _ _ _ _ _ _ _ _ _ _ hs

theorem consistent_advance {s : Flags} (hs : s.consistent = true) (f : Fact) :
    (advance s (tag f)).consistent = true := by
  rw [← flagsOf_witness s hs, ← flagsOf_snoc]
  exact consistent_flagsOf _

/-! ## Tags -/

def decode (w : UInt64) : Option Fact :=
  if w = 1 then some .marking else if w = 2 then some .completion
  else if w = 3 then some .threshold else if w = 4 then some .passed
  else if w = 5 then some .rollout else if w = 6 then some .exitAck
  else if w = 7 then some .holdAck else if w = 8 then some .exitSeen
  else if w = 9 then some .lahsoAck else if w = 10 then some .beyond
  else if w = 11 then some .informed else if w = 12 then some .clearance
  else if w = 13 then some .readback else if w = 14 then some .motion
  else if w = 15 then some .touchdown else if w = 16 then some .stop
  else if w = 17 then some .instructed else none

theorem decode_tag (f : Fact) : decode (tag f) = some f := by cases f <;> rfl

theorem tag_pos (f : Fact) : tag f ≠ 0 := by cases f <;> decide

theorem tag_le (f : Fact) : tag f ≤ 17 := by cases f <;> decide

theorem tag_of_range {w : UInt64} (lo : w ≠ 0) (hi : w ≤ 17) : ∃ f, tag f = w := by
  have all : ∀ n : Fin 18, n.val ≠ 0 → ∃ f ∈ (decode (UInt64.ofNat n)).toList,
      tag f = UInt64.ofNat n := by decide +kernel
  have small : w.toNat < 18 := by
    rw [UInt64.le_iff_toNat_le] at hi
    exact Nat.lt_succ_of_le hi
  have ne : w.toNat ≠ 0 := fun h => lo (UInt64.toNat_inj.mp (by simpa using h))
  obtain ⟨f, _, eq⟩ := all ⟨w.toNat, small⟩ ne
  exact ⟨f, by simpa using eq⟩

/-- A sequence of calls whose tags lie in 1 to 17 is the sequence of some observations. -/
theorem words_of_tags (ws : List (UInt64 × UInt64)) (range : ∀ w ∈ ws, w.2 ≠ 0 ∧ w.2 ≤ 17) :
    ∃ h : List Observation, ws = h.map Observation.words := by
  induction ws with
  | nil => exact ⟨[], rfl⟩
  | cons w ws ih =>
    obtain ⟨h, eq⟩ := ih fun v mem => range v (List.mem_cons_of_mem _ mem)
    obtain ⟨f, hf⟩ := tag_of_range (range w (by simp)).1 (range w (by simp)).2
    exact ⟨⟨w.1, f⟩ :: h, by simp [eq, Observation.words, hf]⟩

theorem antecedent_iff (f : Fact) : (4 ≤ tag f ∧ tag f ≤ 11) ↔ Antecedent f := by
  cases f <;> decide

/-! ## One call -/

theorem observe_pack {s : Flags} (hs : s.consistent = true) (k j : UInt64) (f : Fact) :
    observe k (pack s) j (tag f) =
      if j = k then
        (pack (advance s (tag f)),
          if (advance s (tag f)).rejected then 3
          else if s.marked && decide (4 ≤ tag f) && decide (tag f ≤ 11) then 4 else 1)
      else (pack s, 2) := by
  have hi : ¬17 < tag f := UInt64.not_lt.mpr (tag_le f)
  by_cases eq : j = k
  · simp [observe, valid_pack hs, tag_pos, hi, eq, (pack_spec s).1]
  · simp [observe, valid_pack hs, tag_pos, hi, eq]

theorem observe_invalid (key state subject fact : UInt64)
    (bad : valid state = false ∨ fact = 0 ∨ 17 < fact) :
    observe key state subject fact = (state, 0) := by
  unfold observe
  rcases bad with h | h | h <;> simp [h]

theorem observe_other {key state subject fact : UInt64} (hv : valid state = true)
    (lo : fact ≠ 0) (hi : fact ≤ 17) (ne : subject ≠ key) :
    observe key state subject fact = (state, 2) := by
  have : ¬17 < fact := UInt64.not_lt.mpr hi
  simp [observe, hv, lo, this, ne]

theorem valid_observe {state : UInt64} (hv : valid state = true) (key subject fact : UInt64) :
    valid (observe key state subject fact).1 = true := by
  by_cases range : fact = 0 ∨ 17 < fact
  · rw [observe_invalid _ _ _ _ (.inr range)]
    exact hv
  obtain ⟨f, rfl⟩ := tag_of_range (fun h => range (.inl h))
    (UInt64.not_lt.mp fun h => range (.inr h))
  obtain ⟨s, hs, rfl⟩ := valid_iff_pack.mp hv
  rw [observe_pack hs]
  split
  · exact valid_pack (consistent_advance hs f)
  · exact valid_pack hs

theorem assess_invalid {state : UInt64} (bad : valid state = false) :
    assess state = (0, 0, 0, 0, 0, 0) := by
  simp [assess, bad]

theorem valid_trace (key : UInt64) (ws : List (UInt64 × UInt64)) : valid (trace key ws) = true := by
  unfold trace
  suffices ∀ x, valid x = true →
      valid (ws.foldl (fun state w => (observe key state w.1 w.2).1) x) = true from
    this 0 (by decide)
  induction ws with
  | nil => exact fun _ h => h
  | cons w ws ih => exact fun x h => ih _ (valid_observe h key w.1 w.2)

theorem trace_snoc (key : UInt64) (ws : List (UInt64 × UInt64)) (w : UInt64 × UInt64) :
    trace key (ws ++ [w]) = (observe key (trace key ws) w.1 w.2).1 :=
  List.foldl_append

theorem facts_snoc (k : UInt64) (h : List Observation) (o : Observation) :
    facts k (h ++ [o]) = if o.key = k then facts k h ++ [o.fact] else facts k h := by
  unfold facts
  by_cases eq : o.key = k <;> simp [eq]

theorem trace_eq (k : UInt64) (h : List Observation) :
    trace k (h.map Observation.words) = pack (flagsOf (facts k h)) := by
  induction h using snoc_induction with
  | nil => rfl
  | snoc h o ih =>
    rw [List.map_append, List.map_singleton, trace_snoc, ih, facts_snoc]
    simp only [Observation.words]
    rw [observe_pack (consistent_flagsOf _)]
    by_cases eq : o.key = k
    · simp [eq, flagsOf_snoc]
    · simp [eq]

/-- The valid state words are exactly the states that some sequence of observations reaches. -/
theorem valid_iff (k x : UInt64) :
    valid x = true ↔ ∃ h : List Observation, trace k (h.map Observation.words) = x := by
  constructor
  · intro hv
    obtain ⟨s, hs, rfl⟩ := valid_iff_pack.mp hv
    refine ⟨(witness s).map fun f => ⟨k, f⟩, ?_⟩
    rw [trace_eq]
    have : facts k ((witness s).map fun f => ⟨k, f⟩) = witness s := by
      simp [facts, List.filterMap_map, Function.comp_def]
    rw [this, flagsOf_witness s hs]
  · rintro ⟨h, rfl⟩
    exact valid_trace k _

/-! ## The assessment -/

def Flags.first (s : Flags) : Outcome :=
  if s.ahead then .met else if s.threshold then .failed else .pending

def Flags.stage (s : Flags) : Stage :=
  if s.completed then .completed else if s.marked then .entered else .awaiting

def gradeOutcome (entered ok : Bool) : Outcome :=
  if !entered then .pending else if ok then .met else .failed

def either (a b c g : Outcome) : Outcome :=
  if a = .met ∨ b = .met ∨ c = .met ∨ g = .met then .met
  else if a = .failed ∧ b = .failed ∧ c = .failed ∧ g = .failed then .failed
  else .pending

theorem grade_code (entered ok : Bool) :
    grade entered ok = Findings.code (gradeOutcome entered ok) := by
  cases entered <;> cases ok <;> rfl

theorem first_code (s : Flags) :
    (if s.ahead then 1 else if s.threshold then 2 else 3 : UInt64) = Findings.code s.first := by
  unfold Flags.first
  cases s.ahead <;> cases s.threshold <;> rfl

theorem either_code (a b c g : Outcome) :
    (if Findings.code a == 1 || Findings.code b == 1 || Findings.code c == 1 ||
        Findings.code g == 1 then 1
      else if Findings.code a == 2 && Findings.code b == 2 && Findings.code c == 2 &&
        Findings.code g == 2 then 2 else 3 : UInt64) = Findings.code (either a b c g) := by
  cases a <;> cases b <;> cases c <;> cases g <;> rfl

theorem stage_code (s : Flags) :
    (if s.completed then 3 else if s.marked then 2 else 1 : UInt64) = s.stage.code := by
  unfold Flags.stage
  cases s.completed <;> cases s.marked <;> rfl

theorem assess_pack {s : Flags} (hs : s.consistent = true) (r : s.rejected = false) :
    assess (pack s) = (s.stage.code, Findings.code s.first,
      Findings.code (gradeOutcome s.marked s.passed),
      Findings.code (gradeOutcome s.marked (s.rolled && s.assured)),
      Findings.code (gradeOutcome s.marked (s.lahso && s.beyond && s.informed)),
      Findings.code (either s.first (gradeOutcome s.marked s.passed)
        (gradeOutcome s.marked (s.rolled && s.assured))
        (gradeOutcome s.marked (s.lahso && s.beyond && s.informed)))) := by
  simp only [assess, (pack_spec s).1, valid_pack hs, r, Bool.not_true, Bool.false_eq_true,
    ite_false, grade_code, first_code, either_code, stage_code]

theorem atEntry_grade {P : List Fact → Prop} {fs : List Fact} {entered ok : Bool}
    (he : entered = true ↔ .marking ∈ fs) (hok : ok = true ↔ P (beforeEntry fs)) :
    AtEntry P fs (gradeOutcome entered ok) := by
  cases entered <;> cases ok
  · show AtEntry P fs .pending
    exact fun m => absurd (he.mpr m) (by decide)
  · show AtEntry P fs .pending
    exact fun m => absurd (he.mpr m) (by decide)
  · show AtEntry P fs .failed
    exact atEntry_failed_iff.mpr ⟨he.mp rfl, fun p => absurd (hok.mpr p) (by decide)⟩
  · show AtEntry P fs .met
    exact atEntry_met_iff.mpr ⟨he.mp rfl, hok.mp rfl⟩

theorem combined_either {fs : List Fact} {a b c g : Outcome}
    (ha : Judged fs .completedFirst a) (hb : Judged fs .arrivalPassed b)
    (hc : Judged fs .holdingShort c) (hg : Judged fs .landAndHoldShort g) :
    Combined fs (either a b c g) := by
  obtain ⟨o, ho⟩ := combined_exists fs
  suffices either a b c g = o by rw [this]; exact ho
  cases o
  · obtain ⟨x, hx⟩ := ho
    cases x
    · rw [← judged_unique hx ha]; simp [either]
    · rw [← judged_unique hx hb]; simp [either]
    · rw [← judged_unique hx hc]; simp [either]
    · rw [← judged_unique hx hg]; simp [either]
  · rw [← judged_unique (ho _) ha, ← judged_unique (ho _) hb, ← judged_unique (ho _) hc,
      ← judged_unique (ho _) hg]
    rfl
  · obtain ⟨none, x, hx⟩ := ho
    have na : a ≠ .met := fun e => none _ (e ▸ ha)
    have nb : b ≠ .met := fun e => none _ (e ▸ hb)
    have nc : c ≠ .met := fun e => none _ (e ▸ hc)
    have ng : g ≠ .met := fun e => none _ (e ▸ hg)
    have p : a = .pending ∨ b = .pending ∨ c = .pending ∨ g = .pending := by
      cases x
      · exact .inl (judged_unique ha hx)
      · exact .inr (.inl (judged_unique hb hx))
      · exact .inr (.inr (.inl (judged_unique hc hx)))
      · exact .inr (.inr (.inr (judged_unique hg hx)))
    rcases p with p | p | p | p <;> simp [either, na, nb, nc, ng, p]

theorem judged_first {fs : List Fact} {s : Flags}
    (ht : s.threshold = true ↔ .threshold ∈ fs)
    (ha : s.ahead = true ↔ Occurs .completion (.threshold ∉ ·) fs) :
    Judged fs .completedFirst s.first := by
  have ne : Fact.completion ≠ .threshold := by decide
  unfold Flags.first
  by_cases a : s.ahead = true
  · simpa [a, Judged] using ha.mp a
  by_cases t : s.threshold = true
  · simp only [a, t, Bool.false_eq_true, ite_false, ite_true, Judged]
    exact (occurs_before_iff ne).mpr ⟨ht.mp t, fun h => a (ha.mpr h)⟩
  simp only [a, t, Bool.false_eq_true, ite_false, Judged]
  refine ⟨fun mem => ?_, fun mem => t (ht.mpr mem)⟩
  rcases occurs_first ne (.inl mem) with h | h
  · exact a (ha.mpr h)
  · exact t (ht.mpr (occurs_mem h))

theorem reported_of_holds {fs : List Fact} {s : Flags} (h : Holds fs s) :
    Reported fs (assess (pack s)) := by
  have hs := consistent_of_holds h
  by_cases bad : Malformed fs
  · rw [h.1 bad]
    exact .inl ⟨bad, by decide⟩
  obtain ⟨r, hm, hc, ht, ha, hp, hr, has, hl, hb, hi⟩ := h.2 bad
  have mem := fun (x : Fact) (ne : x ≠ .marking) => mem_beforeEntry (fs := fs) ne
  have jb : Judged fs .arrivalPassed (gradeOutcome s.marked s.passed) :=
    atEntry_grade hm (by rw [hp, Passed, mem _ (by decide)]; rfl)
  have jc : Judged fs .holdingShort (gradeOutcome s.marked (s.rolled && s.assured)) :=
    atEntry_grade hm (by
      rw [Bool.and_eq_true, hr, has, HoldingShort, Assured, mem _ (by decide), mem _ (by decide),
        mem _ (by decide), mem _ (by decide)]
      rfl)
  have jg : Judged fs .landAndHoldShort
      (gradeOutcome s.marked (s.lahso && s.beyond && s.informed)) :=
    atEntry_grade hm (by
      rw [Bool.and_eq_true, Bool.and_eq_true, hl, hb, hi, LandAndHoldShort, mem _ (by decide),
        mem _ (by decide), mem _ (by decide), and_assoc]
      rfl)
  have ja := judged_first ht ha
  rw [assess_pack hs r]
  refine .inr ⟨bad, s.stage, _, _, _, _, _, ?_, ja, jb, jc, jg, combined_either ja jb jc jg, rfl⟩
  unfold Flags.stage
  by_cases c : s.completed = true
  · have cm := hc.mp c
    simp only [c, ite_true, Staged]
    exact ⟨marking_of_completion bad cm, cm⟩
  by_cases m : s.marked = true
  · simp only [c, m, Bool.false_eq_true, ite_false, ite_true, Staged]
    exact ⟨hm.mp m, fun x => c (hc.mpr x)⟩
  · simp only [c, m, Bool.false_eq_true, ite_false, Staged]
    exact fun x => m (hm.mpr x)

/-! ## Principal results -/

/-- After the calls for the observations `h` from the initial state, `assess` returns the
assessment that the specification determines for the facts of key `k`.  Each prefix of a
stream is itself a stream, so this holds after every call. -/
theorem assess_trace (k : UInt64) (h : List Observation) :
    Reported (facts k h) (assess (trace k (h.map Observation.words))) := by
  rw [trace_eq]
  exact reported_of_holds (holds_flagsOf _)

theorem assess_trace_eq (k : UInt64) (h : List Observation) :
    assess (trace k (h.map Observation.words)) = reference (facts k h) :=
  reported_iff.mp (assess_trace k h)

theorem every_prefix (k : UInt64) (h : List Observation) (n : Nat) :
    Reported (facts k (h.take n)) (assess (trace k ((h.take n).map Observation.words))) :=
  assess_trace k (h.take n)

/-- Each call returns the next state and the reply that `reply` specifies. -/
theorem observe_trace (k : UInt64) (h : List Observation) (o : Observation) :
    observe k (trace k (h.map Observation.words)) o.key (tag o.fact) =
      (trace k ((h ++ [o]).map Observation.words), reply k (facts k h) o) := by
  have next : trace k ((h ++ [o]).map Observation.words) =
      (observe k (trace k (h.map Observation.words)) o.key (tag o.fact)).1 := by
    rw [List.map_append, List.map_singleton, trace_snoc]
    rfl
  rw [next]
  refine Prod.ext rfl ?_
  rw [trace_eq, observe_pack (consistent_flagsOf _)]
  unfold reply
  by_cases eq : o.key = k
  · have rej := rejected_iff (holds_flagsOf (facts k h ++ [o.fact]))
    rw [flagsOf_snoc] at rej
    simp only [eq, ite_true, ne_eq, not_true_eq_false, ite_false]
    by_cases bad : Malformed (facts k h ++ [o.fact])
    · simp [rej.mpr bad, bad]
    · have good : ¬Malformed (facts k h) := fun b => bad (malformed_append b _)
      have marked := ((holds_flagsOf (facts k h)).2 good).2.1
      have nr : (advance (flagsOf (facts k h)) (tag o.fact)).rejected = false :=
        Bool.eq_false_iff.mpr fun x => bad (rej.mp x)
      simp only [nr, bad, Bool.false_eq_true, ite_false, ← antecedent_iff,
        Bool.and_eq_true, decide_eq_true_eq, marked, and_assoc]
  · simp [eq]

/-! ## Keys -/

theorem facts_filter (k : UInt64) (h : List Observation) :
    facts k (h.filter fun o => o.key = k) = facts k h := by
  unfold facts
  rw [List.filterMap_filter]
  congr 1
  funext o
  by_cases eq : o.key = k <;> simp [eq]

theorem facts_append (k : UInt64) (h t : List Observation) :
    facts k (h ++ t) = facts k h ++ facts k t := by
  simp [facts, List.filterMap_append]

/-- The state of a key depends only on the observations of that key, so observations of other
keys may be interleaved in any way. -/
theorem trace_congr {k : UInt64} {h h' : List Observation} (eq : facts k h = facts k h') :
    trace k (h.map Observation.words) = trace k (h'.map Observation.words) := by
  rw [trace_eq, trace_eq, eq]

theorem interleaved (k : UInt64) (h : List Observation) :
    trace k (h.map Observation.words) =
      trace k ((h.filter fun o => o.key = k).map Observation.words) :=
  trace_congr (facts_filter k h).symm

/-- Observations of other keys, a completion by another member of a convoy among them, leave the
state of `k` unchanged. -/
theorem trace_others (k : UInt64) (h t : List Observation) (others : ∀ o ∈ t, o.key ≠ k) :
    trace k ((h ++ t).map Observation.words) = trace k (h.map Observation.words) := by
  apply trace_congr
  have none : facts k t = [] := by
    simp only [facts, List.filterMap_eq_nil_iff]
    intro o mem
    simp [others o mem]
  rw [facts_append, none, List.append_nil]

/-- A completion of the crossing of `k`, which the stage 3 or a met (a) reports, is an
observation of `k` itself. -/
theorem completion_own (k : UInt64) (h : List Observation)
    (done : (assess (trace k (h.map Observation.words))).1 = 3 ∨
      (assess (trace k (h.map Observation.words))).2.1 = 1) :
    ⟨k, .completion⟩ ∈ h := by
  have mem : Fact.completion ∈ facts k h := by
    rcases assess_trace k h with ⟨_, eq⟩ | ⟨_, p, a, b, c, g, e, hp, ha, _, _, _, _, eq⟩
    · rw [eq] at done
      simp at done
    · rw [eq] at done
      rcases done with d | d
      · cases p <;> simp_all [Stage.code, Staged]
      · have : a = .met := code_inj (by simpa [Findings.code] using d)
        subst this
        exact occurs_mem ha
  simp only [facts, List.mem_filterMap] at mem
  obtain ⟨o, mem, eq⟩ := mem
  by_cases ok : o.key = k
  · simp only [ok, ite_true, Option.some.injEq] at eq
    rw [← ok, ← eq]
    exact mem
  · simp [ok] at eq

/-! ## The freeze and the trigger -/

theorem outcome_frozen {fs : List Fact} {a : Alternative} (ha : a ≠ .completedFirst)
    (h : .marking ∈ fs) (t : List Fact) : outcome (fs ++ t) a = outcome fs a := by
  simp only [outcome, judged_frozen ha h t]

/-- After the marking crossing of `k`, later observations change none of the results of (b),
(c), and (g)(3) while the record stays well formed. -/
theorem frozen (k : UInt64) (h t : List Observation) (entered : Fact.marking ∈ facts k h)
    (good : ¬Malformed (facts k (h ++ t))) :
    let r := assess (trace k (h.map Observation.words))
    let r' := assess (trace k ((h ++ t).map Observation.words))
    r'.2.2.1 = r.2.2.1 ∧ r'.2.2.2.1 = r.2.2.2.1 ∧ r'.2.2.2.2.1 = r.2.2.2.2.1 := by
  rw [facts_append] at good
  have good' : ¬Malformed (facts k h) := fun b => good (malformed_append b _)
  simp only [assess_trace_eq, reference, facts_append, good, good', ite_false]
  rw [outcome_frozen (a := .arrivalPassed) (by decide) entered,
    outcome_frozen (a := .holdingShort) (by decide) entered,
    outcome_frozen (a := .landAndHoldShort) (by decide) entered]
  exact ⟨rfl, rfl, rfl⟩

theorem outcome_stable {fs : List Fact} {a : Alternative} (decided : outcome fs a ≠ .pending)
    (t : List Fact) : outcome (fs ++ t) a = outcome fs a :=
  judged_unique (judged_outcome _ a) (judged_stable decided (judged_outcome fs a) t)

theorem combined_stable' {fs : List Fact} (decided : combined fs ≠ .pending) (t : List Fact) :
    combined (fs ++ t) = combined fs :=
  combined_unique (combined_combined _) (combined_stable decided (combined_combined fs) t)

theorem code_ne_pending {o : Outcome} (h : Findings.code o ≠ 3) : o ≠ .pending := by
  rintro rfl
  exact h rfl

/-- A met or failed result, 1 or 2, of any alternative or of the disjunction stays the same
after later calls while the record stays well formed. -/
theorem decided_stable (k : UInt64) (h t : List Observation)
    (good : ¬Malformed (facts k (h ++ t))) :
    let r := assess (trace k (h.map Observation.words))
    let r' := assess (trace k ((h ++ t).map Observation.words))
    (r.2.1 ≠ 3 → r'.2.1 = r.2.1) ∧ (r.2.2.1 ≠ 3 → r'.2.2.1 = r.2.2.1) ∧
      (r.2.2.2.1 ≠ 3 → r'.2.2.2.1 = r.2.2.2.1) ∧
      (r.2.2.2.2.1 ≠ 3 → r'.2.2.2.2.1 = r.2.2.2.2.1) ∧
      (r.2.2.2.2.2 ≠ 3 → r'.2.2.2.2.2 = r.2.2.2.2.2) := by
  rw [facts_append] at good
  have good' : ¬Malformed (facts k h) := fun b => good (malformed_append b _)
  simp only [assess_trace_eq, reference, facts_append, good, good', ite_false]
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩
  all_goals first
    | rw [outcome_stable (code_ne_pending d)]
    | rw [combined_stable' (code_ne_pending d)]

/-- The disjunction is met only after the marking crossing of a well-formed record. -/
theorem met_requires_entry (k : UInt64) (h : List Observation)
    (met : (assess (trace k (h.map Observation.words))).2.2.2.2.2 = 1) :
    ¬Malformed (facts k h) ∧ Fact.marking ∈ facts k h := by
  rcases assess_trace k h with ⟨_, eq⟩ | ⟨good, p, a, b, c, g, e, _, _, _, _, _, he, eq⟩
  · rw [eq] at met
    simp at met
  · rw [eq] at met
    have : e = .met := code_inj (by simpa [Findings.code] using met)
    subst this
    exact ⟨good, Classical.byContradiction fun no => not_met_before_entry good no he⟩

end Demos.ATC.Arrival
