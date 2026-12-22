module

public import Demos.ATC.Relief

@[expose] public section

/-! The checker's records equal the records that the history defines (`run_eq`,
`Question.run_eq`), and the answers have exact conditions over the history. -/

namespace Demos.ATC.Relief

open Classical

/-! ## Occurrences -/

theorem occurs_nil (R : List Act → Act → Prop) : ¬ Occurs R [] := by
  rintro ⟨n, a, o, e, _⟩
  cases n <;> cases e

theorem occurs_cons (R : List Act → Act → Prop) (a : Act) (h : List Act) :
    Occurs R (a :: h) ↔ R h a ∨ Occurs R h := by
  constructor
  · rintro ⟨n, b, o, e, r⟩
    cases n with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact .inl r
    | cons c n =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact .inr ⟨n, b, o, rfl, r⟩
  · rintro (r | ⟨n, b, o, rfl, r⟩)
    · exact ⟨[], a, h, rfl, r⟩
    · exact ⟨a :: n, b, o, rfl, r⟩

theorem occurs_append (R : List Act → Act → Prop) (newer h : List Act) (o : Occurs R h) :
    Occurs R (newer ++ h) := by
  obtain ⟨n, b, older, rfl, r⟩ := o
  exact ⟨newer ++ n, b, older, by simp, r⟩

theorem step_iff (s : Setup) (t : Tag) (a : Act) : step s t a = true ↔ Step s t a := by
  simp [step, Step]

/-! ## Judgments -/

theorem Value.of_note (x y : Prop) (b : Bool) :
    Value.of (b = true ∨ x) (b = false ∨ y) = (Value.of x y).note b := by
  by_cases hx : x <;> by_cases hy : y <;> cases b <;> simp [Value.of, Value.note, hx, hy]

theorem judgment_cons (s : Setup) (p : Point) (a : Act) (h : List Act) :
    judgment s p (a :: h) = noteAt a p (!(p.pre && decide (Attempted s h))) (judgment s p h) := by
  unfold judgment Judged
  rw [occurs_cons, occurs_cons]
  by_cases c : a.tag = .judge ∧ a.point = p ∧ (p.pre = true → ¬ Attempted s h)
  · obtain ⟨t, q, w⟩ := c
    have o : (!(p.pre && decide (Attempted s h))) = true := by
      cases e : p.pre <;> simp_all
    simp only [noteAt, t, q, o, beq_self_eq_true, Bool.and_self, ite_true]
    rw [← Value.of_note]
    have w' : (p.pre = true → ¬ Attempted s h) = True := propext (iff_true_intro w)
    congr 1 <;> simp only [w', and_true, true_and]
  · have n :
        ¬ (a.tag == .judge && a.point == p && !(p.pre && decide (Attempted s h))) = true := by
      intro k
      apply c
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at k
      obtain ⟨⟨t, q⟩, r⟩ := k
      refine ⟨t, q, fun e => ?_⟩
      rcases r with r | r
      · simp [e] at r
      · exact r
    simp only [noteAt, n]
    congr 1 <;> apply propext <;> refine ⟨fun k => ?_, Or.inr⟩ <;>
      rcases k with ⟨t, q, _, w⟩ | j
    · exact absurd ⟨t, q, w⟩ c
    · exact j
    · exact absurd ⟨t, q, w⟩ c
    · exact j

theorem occurs_cons' (R : List Act → Act → Prop) (a : Act) (h : List Act) :
    Occurs R (a :: h) ↔ Occurs R h ∨ R h a := by
  rw [occurs_cons, or_comm]

theorem decide_step (s : Setup) (t : Tag) (a : Act) : decide (Step s t a) = step s t a := by
  by_cases e : Step s t a
  · rw [decide_eq_true e, (step_iff s t a).mpr e]
  · rw [decide_eq_false e]
    cases k : step s t a
    · rfl
    · exact absurd ((step_iff s t a).mp k) e

theorem decide_topic (x y : Topic) : decide (x = y) = (x == y) := by
  by_cases e : x = y <;> simp [e]

theorem decide_time (x y : UInt64) : decide (x = y) = (x == y) := by
  by_cases e : x = y <;> simp [e]

/-! ## The release and its time -/

theorem released_of_notedAt {s : Setup} {t : UInt64} {h : List Act} (n : NotedAt s t h) :
    Released s h := by
  obtain ⟨newer, a, older, rfl, st, _, _, att, _⟩ := n
  exact ⟨newer, a, older, rfl, st, att⟩

theorem notedAt_cons (s : Setup) (t : UInt64) (a : Act) (h : List Act) :
    NotedAt s t (a :: h) ↔ (Step s .release a ∧ a.value = true ∧ a.time = t ∧ Attempted s h ∧
      ¬ Released s h) ∨ NotedAt s t h :=
  occurs_cons _ a h

theorem notedAt_unique {s : Setup} {t u : UInt64} :
    ∀ {h : List Act}, NotedAt s t h → NotedAt s u h → t = u
  | [], n, _ => absurd n (occurs_nil _)
  | a :: h, n, m => by
    rcases (notedAt_cons s t a h).mp n with ⟨_, _, et, _, nr⟩ | n'
    · rcases (notedAt_cons s u a h).mp m with ⟨_, _, eu, _, _⟩ | m'
      · rw [← et, ← eu]
      · exact absurd (released_of_notedAt m') nr
    · rcases (notedAt_cons s u a h).mp m with ⟨_, _, _, _, nr⟩ | m'
      · exact absurd (released_of_notedAt n') nr
      · exact notedAt_unique n' m'

theorem releaseTime_of {s : Setup} {t : UInt64} {h : List Act} (n : NotedAt s t h) :
    releaseTime s h = t := by
  have p : ∃ t, NotedAt s t h := ⟨t, n⟩
  unfold releaseTime
  rw [dite_eq_left p]
  exact notedAt_unique (Classical.choose_spec p) n

theorem releaseTime_none {s : Setup} {h : List Act} (n : ¬ Noted s h) : releaseTime s h = 0 := by
  unfold releaseTime
  rw [dite_eq_right (show ¬ ∃ t, NotedAt s t h from n)]

theorem notedAt_iff (s : Setup) (t : UInt64) (h : List Act) :
    NotedAt s t h ↔ Noted s h ∧ releaseTime s h = t :=
  ⟨fun n => ⟨⟨t, n⟩, releaseTime_of n⟩, fun ⟨⟨u, n⟩, e⟩ => by rw [← e, releaseTime_of n]; exact n⟩

theorem noted_cons (s : Setup) (a : Act) (h : List Act) :
    Noted s (a :: h) ↔ Noted s h ∨ (Step s .release a ∧ Attempted s h ∧ ¬ Released s h ∧
      a.value = true) := by
  constructor
  · rintro ⟨t, n⟩
    rcases (notedAt_cons s t a h).mp n with ⟨st, v, _, att, nr⟩ | n'
    · exact .inr ⟨st, att, nr, v⟩
    · exact .inl ⟨t, n'⟩
  · rintro (⟨t, n⟩ | ⟨st, att, nr, v⟩)
    · exact ⟨t, (notedAt_cons s t a h).mpr (.inr n)⟩
    · exact ⟨a.time, (notedAt_cons s _ a h).mpr (.inl ⟨st, v, rfl, att, nr⟩)⟩

theorem releaseTime_cons (s : Setup) (a : Act) (h : List Act) :
    releaseTime s (a :: h) =
      if step s .release a && decide (Attempted s h) && !decide (Released s h) && a.value then
        a.time
      else releaseTime s h := by
  by_cases c : Step s .release a ∧ Attempted s h ∧ ¬ Released s h ∧ a.value = true
  · obtain ⟨st, att, nr, v⟩ := c
    have k : (step s .release a && decide (Attempted s h) && !decide (Released s h) &&
        a.value) = true := by
      simp [(step_iff s _ a).mpr st, att, nr, v]
    rw [ite_eq_left k]
    exact releaseTime_of ((notedAt_cons s _ a h).mpr (.inl ⟨st, v, rfl, att, nr⟩))
  · have k : ¬ (step s .release a && decide (Attempted s h) && !decide (Released s h) &&
        a.value) = true := by
      intro k
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at k
      obtain ⟨⟨⟨st, att⟩, nr⟩, v⟩ := k
      exact c ⟨(step_iff s _ a).mp st, att, nr, v⟩
    rw [ite_eq_right k]
    have same : ∀ t, NotedAt s t (a :: h) ↔ NotedAt s t h := fun t => by
      rw [notedAt_cons]
      exact ⟨fun | .inl ⟨st, v, _, att, nr⟩ => absurd ⟨st, att, nr, v⟩ c | .inr n => n, .inr⟩
    by_cases n : Noted s h
    · obtain ⟨t, n⟩ := n
      rw [releaseTime_of n, releaseTime_of ((same t).mpr n)]
    · rw [releaseTime_none n, releaseTime_none fun ⟨t, m⟩ => n ⟨t, (same t).mp m⟩]

/-! ## The record equation -/

theorem judgments_cons (s : Setup) (a : Act) (h : List Act) :
    advanceJudgments (Episode.of s h).judgments a (Episode.of s h).after.attempted =
      (Episode.of s (a :: h)).judgments := by
  simp only [Episode.of, advanceJudgments, judgment_cons, Point.pre, Bool.true_and,
    Bool.false_and, Bool.not_false]

theorem currentAssessment_nil (s : Setup) (t : Tag) : ¬ CurrentAssessment s t [] := by
  rintro ⟨n, a, o, e, _⟩
  cases n <;> cases e

theorem currentAssessment_cons (s : Setup) (t : Tag) (a : Act) (h : List Act) :
    CurrentAssessment s t (a :: h) ↔
    ((Step s t a ∧ Briefing s h) ∧ a.value = true) ∨
    (¬ (Step s t a ∧ Briefing s h) ∧ CurrentAssessment s t h) := by
  constructor
  · rintro ⟨n, b, o, e, byRole, phase, yes, latest⟩
    cases n with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact .inl ⟨⟨byRole, phase⟩, yes⟩
    | cons c n =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact .inr ⟨latest [] a n rfl, n, b, o, rfl, byRole, phase, yes,
        fun p x q eq => latest (a :: p) x q (congrArg (List.cons a) eq)⟩
  · rintro (⟨⟨byRole, phase⟩, yes⟩ | ⟨skip, n, b, o, rfl, byRole, phase, yes, latest⟩)
    · refine ⟨[], a, h, rfl, byRole, phase, yes, ?_⟩
      intro p x q eq
      cases p <;> cases eq
    · refine ⟨a :: n, b, o, rfl, byRole, phase, yes, ?_⟩
      intro p x q eq
      cases p with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        exact skip
      | cons c p => exact latest p x q (List.cons.inj eq).2

section Cons

variable (s : Setup) (a : Act) (h : List Act)

theorem attempted_cons : Attempted s (a :: h) ↔ Attempted s h ∨ Step s .assume a :=
  occurs_cons' _ a h
theorem readied_cons : Readied s (a :: h) ↔ Readied s h ∨ (Step s .ready a ∧ ¬ Attempted s h) :=
  occurs_cons' _ a h
theorem released_cons : Released s (a :: h) ↔ Released s h ∨ (Step s .release a ∧ Attempted s h) :=
  occurs_cons' _ a h
theorem reviewed_cons : Reviewed s (a :: h) ↔ Reviewed s h ∨
    ((Step s .review a ∨ (Step s .prebrief a ∧ a.value = true)) ∧ Previewing s h) :=
  occurs_cons' _ a h
theorem observed_cons : Observed s (a :: h) ↔ Observed s h ∨
    (Step s .observe a ∧ Reviewed s h ∧ Previewing s h) :=
  occurs_cons' _ a h
theorem listened_cons : Listened s (a :: h) ↔ Listened s h ∨
    (Step s .listen a ∧ Reviewed s h ∧ Previewing s h) :=
  occurs_cons' _ a h
theorem correlated_cons : Correlated s (a :: h) ↔ Correlated s h ∨
    (Step s .correlate a ∧ a.value = true ∧ Reviewed s h ∧ Previewing s h) :=
  occurs_cons' _ a h
theorem covered_cons (t : Topic) : Covered s t (a :: h) ↔ Covered s t h ∨
    (Step s .brief a ∧ a.topic = t ∧ a.value = true ∧ Briefing s h) :=
  occurs_cons' _ a h
theorem conveyed_cons : Conveyed s (a :: h) ↔ Conveyed s h ∨
    (Step s .convey a ∧ a.value = true ∧ Briefing s h) :=
  occurs_cons' _ a h
theorem displayed_cons : Displayed s (a :: h) ↔ Displayed s h ∨
    (Step s .display a ∧ a.value = true ∧ ¬ Attempted s h) :=
  occurs_cons' _ a h
theorem relayed_cons : Relayed s (a :: h) ↔ Relayed s h ∨
    (Step s .relay a ∧ a.value = true ∧ ¬ Attempted s h) :=
  occurs_cons' _ a h
theorem asdeBriefed_cons : AsdeBriefed s (a :: h) ↔ AsdeBriefed s h ∨
    (Step s .asde a ∧ Briefing s h) :=
  occurs_cons' _ a h
theorem asdeAfter_cons : AsdeAfter s (a :: h) ↔ AsdeAfter s h ∨
    (Step s .asde a ∧ Attempted s h) :=
  occurs_cons' _ a h
theorem asdeTimely_cons : AsdeTimely s (a :: h) ↔ AsdeTimely s h ∨
    (Step s .asde a ∧ a.value = true ∧ Attempted s h ∧ ¬ AsdeAfter s h) :=
  occurs_cons' _ a h
theorem asdeLate_cons : AsdeLate s (a :: h) ↔ AsdeLate s h ∨
    (Step s .asde a ∧ a.value = false ∧ Attempted s h ∧ ¬ AsdeAfter s h) :=
  occurs_cons' _ a h
theorem signedOn_cons : SignedOn s (a :: h) ↔ SignedOn s h ∨ (Step s .signOn a ∧ Released s h) :=
  occurs_cons' _ a h
theorem signedAtRelease_cons : SignedAtRelease s (a :: h) ↔ SignedAtRelease s h ∨
    (Step s .signOn a ∧ Released s h ∧ ¬ SignedOn s h ∧ NotedAt s a.time h) :=
  occurs_cons' _ a h
theorem ended_cons : Ended s (a :: h) ↔ Ended s h ∨
    ((Step s .signOff a ∨ Step s .complete a) ∧ SignedOn s h) :=
  occurs_cons' _ a h
theorem done_cons (t : Tag) : Done s t (a :: h) ↔ Done s t h ∨
    (Step s t a ∧ a.value = true ∧ Reviewing s h ∧ Prerequisite s t h) :=
  occurs_cons' _ a h
theorem checked_cons : Checked s (a :: h) ↔ Checked s h ∨
    (Step s .check a ∧ Reviewing s h ∧ ReviewAct s .advise h) :=
  occurs_cons' _ a h
theorem early_cons : Early s (a :: h) ↔ Early s h ∨ (Irregular s h a ∧ ¬ Attempted s h) :=
  occurs_cons' _ a h
theorem late_cons : Late s (a :: h) ↔ Late s h ∨ (Irregular s h a ∧ Attempted s h) :=
  occurs_cons' _ a h

end Cons

/-- A determination after the attempt is the first one, judged timely or late. -/
theorem asdeAfter_iff (s : Setup) : ∀ h : List Act,
    AsdeAfter s h ↔ AsdeTimely s h ∨ AsdeLate s h
  | [] => by simp [AsdeAfter, AsdeTimely, AsdeLate, occurs_nil]
  | a :: h => by
    rw [asdeAfter_cons, asdeTimely_cons, asdeLate_cons, asdeAfter_iff s h]
    cases v : a.value <;> by_cases k : AsdeTimely s h ∨ AsdeLate s h <;> simp_all <;> grind

theorem done_verify (s : Setup) (h : List Act) : Done s .verify h ↔ ReviewAct s .verify h := by
  simp [Done, Prerequisite, ReviewAct]

theorem done_advise (s : Setup) (h : List Act) : Done s .advise h ↔ ReviewAct s .advise h := by
  simp [Done, Prerequisite, ReviewAct]

theorem update_true (test v m : Bool) :
    (if test then v else m) = true ↔ (test = true ∧ v = true) ∨ (¬ test = true ∧ m = true) := by
  cases test <;> simp

/-- The simp set that turns a field equation into a statement about the history. -/
macro "field_tac" : tactic =>
  `(tactic| (rw [Bool.eq_iff_iff]
             simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', update_true,
               decide_eq_true_eq, decide_eq_false_iff_not, step_iff, beq_iff_eq, Previewing,
               Briefing, attempted_cons, readied_cons, released_cons, reviewed_cons,
               observed_cons, listened_cons, correlated_cons, covered_cons, conveyed_cons,
               displayed_cons, relayed_cons, AssessedIncoming, AssessedOutgoing, currentAssessment_cons,
               asdeBriefed_cons, asdeTimely_cons, asdeLate_cons, asdeAfter_iff, signedOn_cons,
               signedAtRelease_cons, ended_cons, done_cons, checked_cons, early_cons, late_cons,
               Reviewing, Prerequisite, done_verify, done_advise,
               noted_cons, notedAt_iff, Bool.not_eq_false]
             try grind))

theorem marks_cons (s : Setup) (a : Act) (h : List Act) :
    advanceMarks s (Episode.of s h).marks a (Episode.of s h).after.attempted =
      (Episode.of s (a :: h)).marks := by
  simp only [Episode.of, advanceMarks, briefs, Marks.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_tac

theorem after_cons (s : Setup) (a : Act) (h : List Act) :
    advanceAfter s (Episode.of s h).after a = (Episode.of s (a :: h)).after := by
  simp only [Episode.of, advanceAfter, After.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [releaseTime_cons]; simp only [Bool.and_assoc])
    | field_tac

theorem irregular_cons (s : Setup) (a : Act) (h : List Act) :
    decide (Irregular s h a) = irregularAct s (Episode.of s h) a := by
  simp only [irregularAct, Episode.of]
  rw [Bool.eq_iff_iff]
  simp only [Irregular, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    step_iff, Bool.eq_false_iff]
  try grind

theorem advance_of (s : Setup) (h : List Act) (a : Act) :
    advance s (Episode.of s h) a = Episode.of s (a :: h) := by
  have j := judgments_cons s a h
  have m := marks_cons s a h
  have f := after_cons s a h
  have i := irregular_cons s a h
  simp only [advance, j, m, f, ← i]
  simp only [Episode.of, Episode.mk.injEq, true_and]
  constructor <;> field_tac

theorem run_eq (s : Setup) : ∀ h : List Act, run s h = Episode.of s h
  | [] => by
    simp only [run, Episode.blank, Episode.of, blankJudgments, blankMarks, blankAfter, judgment,
      Judged, Reviewed, Observed, Listened, Correlated, Readied, Covered, Conveyed, Displayed,
      Relayed, AssessedIncoming, AssessedOutgoing, AsdeBriefed, Attempted, Released, Noted,
      NotedAt, SignedOn, SignedAtRelease, Ended, Done, Checked, AsdeTimely, AsdeLate, Early, Late,
      occurs_nil, currentAssessment_nil, decide_false, exists_false, releaseTime, dite_false, Value.of, and_self,
      ite_false]
  | a :: h => by rw [run, run_eq s h, advance_of]

/-! ## Questions -/

section Questions

variable {s : Setup} {q : UInt64}

theorem asks_tag {a : Act} (k : Asks s q a) : a.tag = .ask := k.1.1

theorem qAsked_cons (a : Act) (h : List Act) :
    QAsked s q (a :: h) ↔ QAsked s q h ∨ Asks s q a :=
  occurs_cons' _ a h

theorem qAsked_append {newer h : List Act} (k : QAsked s q h) : QAsked s q (newer ++ h) :=
  occurs_append _ newer h k

theorem qAnswered_asked {h : List Act} (k : QAnswered s q h) : QAsked s q h := by
  obtain ⟨newer, b, older, rfl, _, qa, _⟩ := k
  exact qAsked_append (qAsked_cons b older |>.mpr (.inl qa))

theorem qResolved_asked {h : List Act} (k : QResolved s q h) : QAsked s q h := by
  obtain ⟨newer, b, older, rfl, _, qa, _⟩ := k
  exact qAsked_append (qAsked_cons b older |>.mpr (.inl (qAnswered_asked qa)))

theorem qAnswered_ask {a : Act} {h : List Act} (k : Asks s q a) : ¬ QAnswered s q (a :: h) := by
  rintro ⟨newer, b, older, e, c, _, no⟩
  cases newer with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact absurd (asks_tag k) (by rw [c.1.1]; decide)
  | cons x n =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact no _ (.head _) k

theorem qResolved_ask {a : Act} {h : List Act} (k : Asks s q a) : ¬ QResolved s q (a :: h) := by
  rintro ⟨newer, b, older, e, c, _, no⟩
  cases newer with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact absurd (asks_tag k) (by rw [c.1.1]; decide)
  | cons x n =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact no _ (.head _) k

theorem qAnswered_cons {a : Act} (h : List Act) (k : ¬ Asks s q a) :
    QAnswered s q (a :: h) ↔ QAnswered s q h ∨ (Completes s q a ∧ QAsked s q h) := by
  constructor
  · rintro ⟨newer, b, older, e, c, qa, no⟩
    cases newer with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact .inr ⟨c, qa⟩
    | cons x n =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact .inl ⟨n, b, older, rfl, c, qa, fun y m => no y (.tail _ m)⟩
  · rintro (⟨n, b, older, rfl, c, qa, no⟩ | ⟨c, qa⟩)
    · refine ⟨a :: n, b, older, rfl, c, qa, fun y m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact k
      · exact no y m
    · exact ⟨[], a, h, rfl, c, qa, by simp⟩

theorem qResolved_cons {a : Act} (h : List Act) (k : ¬ Asks s q a) :
    QResolved s q (a :: h) ↔ QResolved s q h ∨ (Resolves s q a ∧ QAnswered s q h) := by
  constructor
  · rintro ⟨newer, b, older, e, c, qa, no⟩
    cases newer with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact .inr ⟨c, qa⟩
    | cons x n =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact .inl ⟨n, b, older, rfl, c, qa, fun y m => no y (.tail _ m)⟩
  · rintro (⟨n, b, older, rfl, c, qa, no⟩ | ⟨c, qa⟩)
    · refine ⟨a :: n, b, older, rfl, c, qa, fun y m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact k
      · exact no y m
    · exact ⟨[], a, h, rfl, c, qa, by simp⟩

/-- The stage after one more act: an ask opens a new attempt, a complete answer answers an open
ask, a resolution resolves an answered ask, and every other act leaves the stage. -/
theorem stageOf_cons (a : Act) (h : List Act) :
    stageOf s q (a :: h) =
      if Asks s q a then .asked
      else if Completes s q a ∧ stageOf s q h = .asked then .answered
      else if Resolves s q a ∧ stageOf s q h = .answered then .resolved
      else stageOf s q h := by
  by_cases k : Asks s q a
  · rw [ite_eq_left k]
    unfold stageOf
    rw [ite_eq_right (by simp [qAsked_cons, k]), ite_eq_right (qResolved_ask k),
      ite_eq_right (qAnswered_ask k)]
  · rw [ite_eq_right k]
    have tags : ∀ {t u : Tag}, a.tag = t → a.tag = u → t ≠ u → False := fun e f n => n (e ▸ f)
    unfold stageOf
    simp only [qAsked_cons, k, or_false, qAnswered_cons h k, qResolved_cons h k]
    by_cases ka : QAsked s q h
    · by_cases kr : QResolved s q h
      · simp [ka, kr]
      · by_cases kn : QAnswered s q h
        · by_cases c : Resolves s q a
          · have nc : ¬ Completes s q a := fun d => tags c.1.1 d.1.1 (by decide)
            simp [ka, kr, kn, c, nc]
          · simp [ka, kr, kn, c]
        · by_cases c : Completes s q a
          · have nr : ¬ Resolves s q a := fun d => tags c.1.1 d.1.1 (by decide)
            simp [ka, kr, kn, c, nr]
          · simp [ka, kr, kn, c]
    · have kn : ¬ QAnswered s q h := fun x => ka (qAnswered_asked x)
      have kr : ¬ QResolved s q h := fun x => ka (qResolved_asked x)
      simp [ka]

theorem qIrregular_cons (a : Act) (h : List Act) :
    QIrregular s q (a :: h) ↔ QIrregular s q h ∨ (About q a ∧
      (s.attributed a = false ∨
        (a.tag = .answer ∧ stageOf s q h ≠ .asked) ∨
        (a.tag = .resolve ∧ stageOf s q h ≠ .answered))) :=
  occurs_cons' _ a h

theorem any_attempt (s : Setup) (h : List Act) : h.any (isAttempt s) = true ↔ Attempted s h := by
  induction h with
  | nil => simp [occurs_nil, Attempted]
  | cons a h ih =>
    rw [List.any_cons, Bool.or_eq_true, ih, attempted_cons, or_comm, isAttempt, step_iff]

theorem before_cons (s : Setup) (a : Act) (h : List Act) :
    before s (a :: h) =
      if Attempted s h then before s h else if Step s .assume a then h else a :: h := by
  by_cases e : Attempted s h
  · simp [before, (any_attempt s h).mpr e, e]
  · have e' : h.any (isAttempt s) = false := by
      cases k : h.any (isAttempt s)
      · rfl
      · exact absurd ((any_attempt s h).mp k) e
    by_cases f : Step s .assume a
    · have f' : isAttempt s a = true := (step_iff s _ a).mpr f
      simp [before, e', f', e, f]
    · have f' : isAttempt s a = false := by
        cases k : isAttempt s a
        · rfl
        · exact absurd ((step_iff s _ a).mp k) f
      simp [before, e', f', e, f]

end Questions

theorem advanceQuestion_of (s : Setup) (q : UInt64) (h : List Act) (a : Act) :
    advanceQuestion s (Question.of s q h) a = Question.of s q (a :: h) := by
  have stage : (if (aboutQuestion (Question.of s q h) a && s.attributed a) && a.tag == .ask then
      Stage.asked
    else if (aboutQuestion (Question.of s q h) a && s.attributed a) && a.tag == .answer &&
        (Question.of s q h).stage == .asked && a.value then Stage.answered
    else if (aboutQuestion (Question.of s q h) a && s.attributed a) && a.tag == .resolve &&
        (Question.of s q h).stage == .answered then Stage.resolved
    else (Question.of s q h).stage) = stageOf s q (a :: h) := by
    rw [stageOf_cons]
    simp only [Question.of, aboutQuestion, Asks, Completes, Resolves, Step]
    by_cases t1 : a.tag = .ask <;> by_cases t2 : a.tag = .answer <;>
      by_cases t3 : a.tag = .resolve <;> simp_all [and_comm, and_left_comm, and_assoc]
  unfold advanceQuestion
  simp only [stage]
  simp only [Question.of, Question.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]
    simp only [aboutQuestion, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true', qIrregular_cons, About, bne_iff_ne, ne_eq]
    grind
  · rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, attempted_cons, isAttempt, step_iff]
  · rw [before_cons]
    by_cases e : Attempted s h
    · have e' : Attempted s (a :: h) := (attempted_cons s a h).mpr (.inl e)
      simp [e, e']
    · by_cases f : Step s .assume a
      · have e' : Attempted s (a :: h) := (attempted_cons s a h).mpr (.inr f)
        simp [e, e', f, show isAttempt s a = true from (step_iff s _ a).mpr f]
      · have e' : ¬ Attempted s (a :: h) := by simp [attempted_cons, e, f]
        have f' : step s .assume a = false := by
          cases k : step s .assume a
          · rfl
          · exact absurd ((step_iff s _ a).mp k) f
        simp [e, e', show isAttempt s a = false from f']
  · rw [before_cons]
    by_cases e : Attempted s h
    · have e' : Attempted s (a :: h) := (attempted_cons s a h).mpr (.inl e)
      simp [e, e']
    · by_cases f : Step s .assume a
      · have e' : Attempted s (a :: h) := (attempted_cons s a h).mpr (.inr f)
        simp [e, e', f, show isAttempt s a = true from (step_iff s _ a).mpr f]
      · have e' : ¬ Attempted s (a :: h) := by simp [attempted_cons, e, f]
        have f' : step s .assume a = false := by
          cases k : step s .assume a
          · rfl
          · exact absurd ((step_iff s _ a).mp k) f
        simp [e, e', f, show isAttempt s a = false from f']

theorem Question.run_eq (s : Setup) (q : UInt64) :
    ∀ h : List Act, Question.run s q h = Question.of s q h
  | [] => by
    simp only [Question.run, Question.blank, Question.of, stageOf, QAsked, QIrregular,
      Attempted, occurs_nil, not_false_eq_true, decide_false, false_and, ↓reduceIte]
  | a :: h => by rw [Question.run, Question.run_eq s q h, advanceQuestion_of]

/-! ## Grades -/

theorem Grade.worse_met (g k : Grade) : g.worse k = .met ↔ g = .met ∧ k = .met := by
  cases g <;> cases k <;> decide

theorem window_met (d c : Bool) : window d c = .met ↔ d = true := by
  cases d <;> cases c <;> decide

theorem applied_met (v : Value) (d c : Bool) :
    applied v d c = .met ↔ v ≠ .conflict ∧ (v = .no ∨ d = true) := by
  cases v <;> cases d <;> cases c <;> decide

theorem Value.toGrade_met (v : Value) : v.toGrade = .met ↔ v = .yes := by
  cases v <;> decide

theorem either_yes (x y : Value) :
    x.either y = .yes ↔ (x = .yes ∨ y = .yes) ∧ x ≠ .conflict ∧ y ≠ .conflict := by
  cases x <;> cases y <;> decide

theorem stageGrade_met (st : Stage) (i c : Bool) :
    stageGrade st i c = .met ↔ i = false ∧ st = .resolved := by
  cases st <;> cases i <;> cases c <;> decide

theorem asdeGrade_met (e : Episode) :
    asdeGrade e = .met ↔ e.judgments.asde ≠ .conflict ∧
      (e.judgments.asde = .no ∨ e.marks.asdeBriefed = true ∨ e.after.asdeTimely = true) := by
  unfold asdeGrade
  cases e.judgments.asde <;> cases e.marks.asdeBriefed <;> cases e.after.asdeTimely <;>
    cases e.after.asdeLate <;> decide

theorem topicGrade_met (e : Episode) (t : Topic) :
    topicGrade e t = .met ↔ e.judgments.applies t ≠ .conflict ∧
      (e.judgments.applies t = .no ∨ e.marks.covered t = true) :=
  applied_met _ _ _

theorem before_of_not {s : Setup} : ∀ {h : List Act}, ¬ Attempted s h → before s h = h
  | [], _ => rfl
  | a :: h, n => by
    have n' : ¬ Attempted s h := fun k => n ((attempted_cons s a h).mpr (.inl k))
    have f : ¬ Step s .assume a := fun k => n ((attempted_cons s a h).mpr (.inr k))
    rw [before_cons, ite_eq_right n', ite_eq_right f]

theorem Question.standing_of (s : Setup) (q : UInt64) (h : List Act) :
    (Question.of s q h).standing = .met ↔
      stageOf s q (before s h) = .resolved ∧ ¬ QIrregular s q (before s h) := by
  unfold Question.standing Question.of
  by_cases e : Attempted s h
  · simp only [e, decide_true, ↓reduceIte, true_and, stageGrade_met, decide_eq_false_iff_not]
    exact and_comm
  · simp only [e, decide_false, ↓reduceIte, Bool.false_eq_true, stageGrade_met,
      decide_eq_false_iff_not, before_of_not e]
    exact and_comm

theorem questionsGrade_met (s : Setup) (roster : List UInt64) (h : List Act) :
    questionsGrade s roster h = .met ↔ ∀ q ∈ roster,
      stageOf s q (before s h) = .resolved ∧ ¬ QIrregular s q (before s h) := by
  unfold questionsGrade
  induction roster with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldr_cons, Grade.worse_met, ih, Question.run_eq, Question.standing_of]
    simp

theorem questionsGrade_eq (s : Setup) (roster : List UInt64) (h : List Act) :
    questionsGrade s roster h = rosterGrade s roster h := by
  unfold questionsGrade rosterGrade
  simp only [Question.run_eq]

theorem judgment_ne_conflict_of_yes {v : Value} (e : v = .yes) : v ≠ .conflict := by
  rw [e]; decide

/-! ## Exact answers -/

theorem Topic.point_applies (j : Judgments) (t : Topic) : j.applies t =
    match t.point with
    | .abnormal => j.abnormal | .special => j.special | .weather => j.weather
    | .aircraft => j.aircraft | .vehicles => j.vehicles | .communications => j.communications
    | _ => .unknown := by
  cases t <;> rfl

/-- The answer for assumption is met exactly when the conditions of an endorsed assumption hold. -/
theorem assumption_met (s : Setup) (roster : List UInt64) (h : List Act) :
    assumption s roster h = .met ↔ Endorsable s roster h := by
  have topic : ∀ t : Topic, (judgment s t.point h ≠ .conflict ∧
      (judgment s t.point h = .no ∨ Covered s t h)) ↔
      topicGrade (Episode.of s h) t = .met := by
    intro t
    rw [topicGrade_met]
    cases t <;> simp [Episode.of, Judgments.applies, Marks.covered, Topic.point]
  unfold assumption
  rw [run_eq]
  simp only [assumptionGrade, Grade.worse_met, grade, briefingGrade, questionsGrade_met,
    ← topic, Value.toGrade_met, either_yes, window_met, previewDone, Bool.and_eq_true,
    Bool.or_eq_true]
  simp only [Episode.of, decide_eq_true_eq]
  constructor
  · rintro ⟨loc, chk, ⟨⟨⟨⟨rv, ob⟩, li⟩, co⟩, rd⟩, ⟨ta, tb, tc, td, te, tf⟩, ⟨cv, dr⟩, ⟨ai, ao⟩,
      qs, reg⟩
    refine ⟨loc, chk, rv, ob, li, co, rd, fun t => ?_, ⟨cv, dr⟩, ⟨ai, ao⟩, qs, ?_⟩
    · cases t
      · exact ta
      · exact tb
      · exact tc
      · exact td
      · exact te
      · exact tf
    · revert reg
      cases decide (Early s h) <;> simp
  · intro e
    refine ⟨e.location, e.checklist, ⟨⟨⟨⟨e.reviewed, e.observed⟩, e.listened⟩, e.correlated⟩,
      e.readied⟩, ⟨e.topics .abnormal, e.topics .special, e.topics .weather, e.topics .aircraft,
      e.topics .vehicles, e.topics .communications⟩, e.status, e.assessed, e.questions, ?_⟩
    simp [e.regular]

theorem nested_met (r n : Bool) :
    (if r = true then (if n = true then Grade.met else .failed) else .pending) = .met ↔
      r = true ∧ n = true := by
  cases r <;> cases n <;> decide

theorem signing_met (o m d : Bool) :
    (if o = true then (if m = true then window d false else .failed) else .pending) = .met ↔
      o = true ∧ m = true ∧ d = true := by
  cases o <;> cases m <;> cases d <;> decide

theorem flag_met (b : Bool) : (if b = true then Grade.inconsistent else .met) = .met ↔ b = false :=
  by cases b <;> decide

theorem signedAtRelease_signedOn {s : Setup} {h : List Act} (k : SignedAtRelease s h) :
    SignedOn s h := by
  obtain ⟨n, a, o, rfl, st, rel, _, _⟩ := k
  exact ⟨n, a, o, rfl, st, rel⟩

theorem noted_released {s : Setup} {h : List Act} (k : Noted s h) : Released s h :=
  let ⟨_, n⟩ := k
  released_of_notedAt n

/-- The answer for the completed relief is met exactly when the conditions of a completed relief
hold. -/
theorem relief_met (s : Setup) (roster : List UInt64) (h : List Act) :
    relief s roster h = .met ↔ Completed s roster h := by
  have a := assumption_met s roster h
  unfold relief
  unfold assumption at a
  rw [run_eq] at a ⊢
  simp only [reliefGrade, Grade.worse_met, a, grade, window_met, applied_met, asdeGrade_met,
    Value.toGrade_met, nested_met, signing_met, flag_met]
  simp only [Episode.of, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨en, ⟨_, no⟩, ve, eq, ad, ⟨ch, asg⟩, co, ⟨_, sg, ed⟩, as, rc, lt⟩
    exact ⟨en, no, ve, eq, ad, ch, asg, co, sg, ed, as, rc, lt⟩
  · intro c
    exact ⟨c.endorsed, ⟨noted_released c.noted, c.noted⟩, c.verified, c.equipment, c.advised,
      ⟨c.checked, c.assistance⟩, c.corrections, ⟨signedAtRelease_signedOn c.signed, c.signed,
      c.ended⟩, c.asde, c.recorded, c.regular⟩

/-! ## The history before the attempt -/

theorem before_split (s : Setup) :
    ∀ {h : List Act}, Attempted s h →
      ∃ newer a, h = newer ++ a :: before s h ∧ Step s .assume a ∧ ¬ Attempted s (before s h)
  | [], k => absurd k (occurs_nil _)
  | a :: h, k => by
    rw [before_cons]
    by_cases e : Attempted s h
    · rw [ite_eq_left e]
      obtain ⟨newer, b, eq, st, n⟩ := before_split s e
      exact ⟨a :: newer, b, by rw [List.cons_append, ← eq], st, n⟩
    · rw [ite_eq_right e]
      have f : Step s .assume a := by
        rcases (attempted_cons s a h).mp k with k | k
        · exact absurd k e
        · exact k
      rw [ite_eq_left f]
      exact ⟨[], a, rfl, f, e⟩

theorem before_append (s : Setup) {o : List Act} (k : Attempted s o) :
    ∀ newer : List Act, before s (newer ++ o) = before s o
  | [] => rfl
  | a :: n => by
    rw [List.cons_append, before_cons,
      ite_eq_left (show Attempted s (n ++ o) from occurs_append _ n o k), before_append s k n]

theorem before_before (s : Setup) (h : List Act) : before s (before s h) = before s h := by
  by_cases k : Attempted s h
  · obtain ⟨_, _, _, _, n⟩ := before_split s k
    exact before_of_not n
  · rw [before_of_not k, before_of_not k]

/-- The pre-assumption judgments of a record. -/
def Judgments.pre (j : Judgments) : Judgments :=
  ⟨j.atPosition, j.authorized, j.checklist, j.abnormal, j.special, j.weather, j.aircraft,
    j.vehicles, j.communications, .unknown, .unknown, .unknown, .unknown⟩

theorem advance_closed (s : Setup) (e : Episode) (a : Act) (k : e.after.attempted = true) :
    (advance s e a).marks = e.marks ∧ (advance s e a).judgments.pre = e.judgments.pre ∧
      (advance s e a).early = e.early ∧ (advance s e a).after.attempted = true := by
  obtain ⟨j, m, f, early, late⟩ := e
  obtain ⟨att, rel, nt, rt, so, sm, en, ve, eq, ad, ch, as, no, ti, la⟩ := f
  simp only at k
  subst k
  cases j
  cases m
  simp [advance, advanceMarks, advanceJudgments, advanceAfter, noteAt, Judgments.pre]

theorem advance_attempt (s : Setup) (e : Episode) (a : Act) (k : e.after.attempted = false)
    (st : Step s .assume a) :
    (advance s e a).marks = e.marks ∧ (advance s e a).judgments.pre = e.judgments.pre ∧
      (advance s e a).early = e.early ∧ (advance s e a).after.attempted = true := by
  obtain ⟨t, ac⟩ := st
  obtain ⟨j, m, f, early, late⟩ := e
  obtain ⟨att, rel, nt, rt, so, sm, en, ve, eq, ad, ch, as, no, ti, la⟩ := f
  simp only at k
  subst k
  cases j
  cases m
  simp [advance, advanceMarks, advanceJudgments, advanceAfter, noteAt, Judgments.pre,
    irregularAct, step, t, ac, briefs, beq_iff_eq]

theorem run_append (s : Setup) (h : List Act) :
    ∀ newer : List Act, (run s h).after.attempted = true →
      (run s (newer ++ h)).marks = (run s h).marks ∧
        (run s (newer ++ h)).judgments.pre = (run s h).judgments.pre ∧
        (run s (newer ++ h)).early = (run s h).early ∧
        (run s (newer ++ h)).after.attempted = true
  | [], k => ⟨rfl, rfl, rfl, k⟩
  | a :: n, k => by
    obtain ⟨m, j, e, k'⟩ := run_append s h n k
    obtain ⟨m', j', e', k''⟩ := advance_closed s (run s (n ++ h)) a k'
    exact ⟨m'.trans m, j'.trans j, e'.trans e, k''⟩

/-- The marks, judgments of the preconditions, and early irregularity after a history are those
of the history before its attempt. -/
theorem run_before (s : Setup) (h : List Act) :
    (run s h).marks = (run s (before s h)).marks ∧
      (run s h).judgments.pre = (run s (before s h)).judgments.pre ∧
      (run s h).early = (run s (before s h)).early := by
  by_cases k : Attempted s h
  · obtain ⟨newer, a, eq, st, n⟩ := before_split s k
    have n' : (run s (before s h)).after.attempted = false := by
      rw [run_eq]; simp [Episode.of, n]
    obtain ⟨m, j, e, k'⟩ := advance_attempt s _ a n' st
    have := run_append s (a :: before s h) newer k'
    rw [eq]
    rw [before_append s ((attempted_cons s a _).mpr (.inr st)), before_cons, ite_eq_right n,
      ite_eq_left st]
    exact ⟨this.1.trans m, this.2.1.trans j, this.2.2.1.trans e⟩
  · rw [before_of_not k]
    exact ⟨rfl, rfl, rfl⟩

theorem assumptionGrade_met (e : Episode) (g : Grade) :
    assumptionGrade e g = .met ↔
      (e.judgments.pre.atPosition.either e.judgments.pre.authorized = .yes ∧
        e.judgments.pre.checklist = .yes ∧
        (e.marks.reviewed = true ∧ e.marks.observed = true ∧ e.marks.listened = true ∧
          e.marks.correlated = true ∧ e.marks.readied = true) ∧
        (∀ t, applied (e.judgments.pre.applies t) (e.marks.covered t) false = .met) ∧
        (e.marks.conveyed = true ∧ (e.marks.displayed = true ∨ e.marks.relayed = true)) ∧
        (e.marks.assessedIncoming = true ∧ e.marks.assessedOutgoing = true) ∧
        e.early = false) ∧ g = .met := by
  have topics : ∀ t, topicGrade e t = .met ↔
      applied (e.judgments.pre.applies t) (e.marks.covered t) false = .met := by
    intro t
    rw [topicGrade, applied_met, applied_met]
    cases t <;> rfl
  simp only [assumptionGrade, Grade.worse_met, grade, briefingGrade, topics, Value.toGrade_met,
    window_met, previewDone, Bool.and_eq_true, Bool.or_eq_true, flag_met]
  constructor
  · rintro ⟨l, c, ⟨⟨⟨⟨rv, ob⟩, li⟩, co⟩, rd⟩, ⟨ta, tb, tc, td, te, tf⟩, st, as, q, r⟩
    refine ⟨⟨l, c, ⟨rv, ob, li, co, rd⟩, fun t => ?_, st, as, r⟩, q⟩
    cases t
    · exact ta
    · exact tb
    · exact tc
    · exact td
    · exact te
    · exact tf
  · rintro ⟨⟨l, c, ⟨rv, ob, li, co, rd⟩, t, st, as, r⟩, q⟩
    exact ⟨l, c, ⟨⟨⟨⟨rv, ob⟩, li⟩, co⟩, rd⟩, ⟨t .abnormal, t .special, t .weather, t .aircraft,
      t .vehicles, t .communications⟩, st, as, q, r⟩

/-- The conditions of an endorsed assumption hold after a history exactly when they hold on the
history before its attempt. -/
theorem endorsable_before (s : Setup) (roster : List UInt64) (h : List Act) :
    Endorsable s roster h ↔ Endorsable s roster (before s h) := by
  rw [← assumption_met, ← assumption_met]
  unfold assumption
  rw [assumptionGrade_met, assumptionGrade_met, questionsGrade_met, questionsGrade_met,
    before_before]
  obtain ⟨m, j, e⟩ := run_before s h
  rw [m, j, e]

/-- Any endorsed assumption that was attempted has its conditions on the history before the
attempt: the ordered preview, the briefing, the assessments, every resolved question, and no
irregular act. -/
theorem endorsed_order (s : Setup) (roster : List UInt64) (h : List Act)
    (m : Endorsable s roster h) (k : Attempted s h) :
    ∃ newer a, h = newer ++ a :: before s h ∧ Step s .assume a ∧ ¬ Attempted s (before s h) ∧
      Endorsable s roster (before s h) := by
  obtain ⟨newer, a, eq, st, n⟩ := before_split s k
  exact ⟨newer, a, eq, st, n, (endorsable_before s roster h).mp m⟩

/-- Any completed relief has the attempt, the first release after it, which noted a time, and
the first sign-on after the release, at that time, with the conditions of assumption on the
history before the attempt and every condition of the completed relief, among them the review
steps between release and sign-on. -/
theorem completed_order (s : Setup) (roster : List UInt64) (h : List Act)
    (c : Completed s roster h) :
    ∃ n1 sign n2 rel n3 att, h = n1 ++ sign :: (n2 ++ rel :: (n3 ++ att :: before s h)) ∧
      Step s .assume att ∧ ¬ Attempted s (before s h) ∧ Step s .release rel ∧ rel.value = true ∧
      ¬ Released s (n3 ++ att :: before s h) ∧ Step s .signOn sign ∧ sign.time = rel.time ∧
      ¬ SignedOn s (n2 ++ rel :: (n3 ++ att :: before s h)) ∧
      Endorsable s roster (before s h) ∧ Completed s roster h := by
  obtain ⟨n1, sign, o1, rfl, ss, _, ns, noted⟩ := c.signed
  obtain ⟨n2, rel, o2, rfl, sr, rv, rt, att, nr⟩ := noted
  obtain ⟨n3, a, eq, sa, na⟩ := before_split s att
  have b : before s (n1 ++ sign :: (n2 ++ rel :: o2)) = before s o2 := by
    have := before_append s att (n1 ++ sign :: n2 ++ [rel])
    simpa [List.append_assoc] using this
  have e : o2 = n3 ++ a :: before s (n1 ++ sign :: (n2 ++ rel :: o2)) := by rw [b]; exact eq
  refine ⟨n1, sign, n2, rel, n3, a, ?_, sa, by rw [b]; exact na, sr, rv, ?_, ss, rt.symm, ?_, ?_,
    c⟩
  · rw [← e]
  · rw [← e]; exact nr
  · rw [← e]; exact ns
  · rw [← endorsable_before]
    exact c.endorsed

theorem Completed.outgoing_entry {s : Setup} {roster : List UInt64} {h : List Act}
    (c : Completed s roster h) :
    ∃ newer finish between sign older,
      h = newer ++ finish :: (between ++ sign :: older) ∧
      (finish.tag = .signOff ∨ finish.tag = .complete) ∧ finish.actor = s.outgoing ∧
      sign.tag = .signOn ∧ sign.actor = s.outgoing ∧ Released s older := by
  obtain ⟨n, f, o, rfl, done, b, a, t, rfl, ⟨tag, actor⟩, rel⟩ := c.ended
  have signer : a.actor = s.outgoing := by
    simpa [Setup.attributed, tag, Tag.role] using actor
  refine ⟨n, f, b, a, t, rfl, ?_, ?_, tag, signer, rel⟩
  · exact done.imp And.left And.left
  · rcases done with ⟨e, m⟩ | ⟨e, m⟩ <;> simpa [Setup.attributed, e, Tag.role] using m

/-- On the checker: after the attempt, no later act changes the answer for assumption. -/
theorem run_assumption_kept (s : Setup) (roster : List UInt64) (h : List Act)
    (k : Attempted s h) :
    ∀ newer : List Act, assumption s roster (newer ++ h) = assumption s roster h := by
  have att : (run s h).after.attempted = true := by rw [run_eq]; simp [Episode.of, k]
  have qatt : ∀ q, (Question.run s q h).attempted = true := fun q => by
    rw [Question.run_eq]; simp [Question.of, k]
  have qkept : ∀ q (n : List Act), (Question.run s q (n ++ h)).attempted = true ∧
      (Question.run s q (n ++ h)).frozen = (Question.run s q h).frozen ∧
      (Question.run s q (n ++ h)).frozenIrregular = (Question.run s q h).frozenIrregular := by
    intro q n
    induction n with
    | nil => exact ⟨qatt q, rfl, rfl⟩
    | cons a n ih =>
      obtain ⟨k1, k2, k3⟩ := ih
      simp only [List.cons_append, Question.run, advanceQuestion, k1, Bool.true_or,
        Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, k2, k3⟩
  intro newer
  unfold assumption
  have qs : questionsGrade s roster (newer ++ h) = questionsGrade s roster h := by
    unfold questionsGrade
    congr 1
    funext q g
    obtain ⟨k1, k2, k3⟩ := qkept q newer
    simp only [Question.standing, k1, k2, k3, qatt q, ↓reduceIte]
  rw [qs]
  obtain ⟨m, j, e, k'⟩ := run_append s h newer att
  have topics : ∀ (x y : Episode), x.marks = y.marks → x.judgments.pre = y.judgments.pre →
      x.after.attempted = y.after.attempted → x.early = y.early →
      assumptionGrade x (questionsGrade s roster h) = assumptionGrade y (questionsGrade s roster h)
      := by
    intro x y hm hj ha he
    have j1 := congrArg Judgments.atPosition hj
    have j2 := congrArg Judgments.authorized hj
    have j3 := congrArg Judgments.checklist hj
    have j4 := congrArg Judgments.abnormal hj
    have j5 := congrArg Judgments.special hj
    have j6 := congrArg Judgments.weather hj
    have j7 := congrArg Judgments.aircraft hj
    have j8 := congrArg Judgments.vehicles hj
    have j9 := congrArg Judgments.communications hj
    simp only [Judgments.pre] at j1 j2 j3 j4 j5 j6 j7 j8 j9
    simp only [assumptionGrade, grade, briefingGrade, topicGrade, Judgments.applies, previewDone,
      hm, ha, he, j1, j2, j3, j4, j5, j6, j7, j8, j9]
  exact topics _ _ m j (k'.trans att.symm) e

theorem assumption_eq (s : Setup) (roster : List UInt64) (h : List Act) :
    assumption s roster h = assumptionGrade (Episode.of s h) (rosterGrade s roster h) := by
  unfold assumption
  rw [run_eq, questionsGrade_eq]

theorem relief_eq (s : Setup) (roster : List UInt64) (h : List Act) :
    relief s roster h = reliefGrade (Episode.of s h) (rosterGrade s roster h) := by
  unfold relief
  rw [run_eq, questionsGrade_eq]

/-- After the attempt, no later act changes the answer for assumption of the specification: a
failure known at the attempt stays, whatever later steps complete. -/
theorem assumption_kept (s : Setup) (roster : List UInt64) (h : List Act) (k : Attempted s h)
    (newer : List Act) :
    assumptionGrade (Episode.of s (newer ++ h)) (rosterGrade s roster (newer ++ h)) =
      assumptionGrade (Episode.of s h) (rosterGrade s roster h) := by
  rw [← assumption_eq, ← assumption_eq]
  exact run_assumption_kept s roster h k newer

/-! ## Questions, irregular acts, and the attempt -/

/-- An act that is not about the question `q` leaves its stage and irregularity: an answer to
one question settles no other. -/
theorem stage_other {s : Setup} {q : UInt64} {a : Act} (h : List Act) (k : ¬ About q a) :
    stageOf s q (a :: h) = stageOf s q h ∧ (QIrregular s q (a :: h) ↔ QIrregular s q h) := by
  have ka : ¬ Asks s q a := fun x => k ⟨.inl x.1.1, x.2⟩
  have kc : ¬ Completes s q a := fun x => k ⟨.inr (.inl x.1.1), x.2.1⟩
  have kr : ¬ Resolves s q a := fun x => k ⟨.inr (.inr x.1.1), x.2⟩
  refine ⟨?_, ?_⟩
  · rw [stageOf_cons]
    simp [ka, kc, kr]
  · rw [qIrregular_cons]
    simp [k]

/-- A new ask opens a new attempt at the question: an earlier answer or resolution does not
settle it. -/
theorem stage_ask {s : Setup} {q : UInt64} {a : Act} (h : List Act) (k : Asks s q a) :
    stageOf s q (a :: h) = .asked := by
  rw [stageOf_cons, ite_eq_left k]

theorem second_attempt {s : Setup} {a : Act} {h : List Act} (k : Attempted s h)
    (st : Step s .assume a) : Late s (a :: h) :=
  (late_cons s a h).mpr (.inr ⟨.inr (.inr (.inl ⟨st, k⟩)), k⟩)

theorem release_first {s : Setup} {a : Act} {h : List Act} (k : ¬ Attempted s h)
    (st : Step s .release a) : Early s (a :: h) :=
  (early_cons s a h).mpr (.inr ⟨.inr (.inr (.inr (.inl ⟨st, .inl k⟩))), k⟩)

theorem misattributed {s : Setup} {a : Act} {h : List Act} (k : s.attributed a = false) :
    Early s (a :: h) ∨ Late s (a :: h) := by
  by_cases e : Attempted s h
  · exact .inr ((late_cons s a h).mpr (.inr ⟨.inl k, e⟩))
  · exact .inl ((early_cons s a h).mpr (.inr ⟨.inl k, e⟩))

/-- An irregular act changes no judgment, step, or transfer of the checker's record: only the
irregularity of its window. -/
theorem advance_irregular (s : Setup) (e : Episode) (a : Act) (k : irregularAct s e a = true) :
    (advance s e a).judgments = e.judgments ∧ (advance s e a).marks = e.marks ∧
      (advance s e a).after = e.after := by
  obtain ⟨j, m, f, early, late⟩ := e
  obtain ⟨t, actor, q, top, p, v, time⟩ := a
  cases j; cases m; cases f
  cases t <;> simp_all [irregularAct, advance, advanceJudgments, advanceMarks, advanceAfter, noteAt,
    step, briefs, Setup.attributed, Tag.role] <;> grind

/-- On the history: an irregular act leaves the judgments, the steps, and the transfer of the
record as they were. -/
theorem irregular_no_step {s : Setup} {a : Act} {h : List Act} (k : Irregular s h a) :
    (Episode.of s (a :: h)).judgments = (Episode.of s h).judgments ∧
      (Episode.of s (a :: h)).marks = (Episode.of s h).marks ∧
      (Episode.of s (a :: h)).after = (Episode.of s h).after := by
  rw [← advance_of]
  exact advance_irregular s _ a (by rw [← irregular_cons]; exact decide_eq_true k)

/-- The record's observation of the attempt is the indication of assumption by the incoming
specialist, whatever the findings. -/
theorem attempted_iff (s : Setup) (h : List Act) :
    (run s h).after.attempted = true ↔ Attempted s h := by
  rw [run_eq]
  simp [Episode.of]

end Demos.ATC.Relief
