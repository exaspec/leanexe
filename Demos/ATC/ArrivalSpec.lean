module

public import Demos.ATC.Arrival

@[expose] public section

/-! Properties of the arrival crossing specification alone.  Every record gives each alternative,
the disjunction, and the stage exactly one outcome, so `Reported` determines one assessment.
(b), (c), and (g)(3) read the facts before the first marking crossing, so facts appended after
it change none of them.  Facts appended to a malformed record leave it malformed. -/

namespace Demos.ATC.Arrival

open Demos.ATC.Findings (Outcome)

variable {x y : Fact} {P : List Fact → Prop} {fs : List Fact}

/-- Induction that appends one element at a time. -/
theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) (xs : List α) : motive xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons x ys ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-! ## Occurrences -/

theorem occurs_mem (h : Occurs x P fs) : x ∈ fs := by
  obtain ⟨u, w, rfl, _⟩ := h
  simp

theorem not_occurs_nil : ¬Occurs x P [] := fun h => by simpa using occurs_mem h

theorem occurs_snoc : Occurs x P (fs ++ [y]) ↔ Occurs x P fs ∨ (y = x ∧ P fs) := by
  constructor
  · rintro ⟨u, w, eq, p⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', z, rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr ⟨rfl, p⟩
    · have eq' : fs ++ [y] = (u ++ x :: w') ++ [z] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      exact .inl ⟨u, w', rfl, p⟩
  · rintro (⟨u, w, rfl, p⟩ | ⟨rfl, p⟩)
    · exact ⟨u, w ++ [y], by simp, p⟩
    · exact ⟨fs, [], rfl, p⟩

theorem occurs_cons_of {a : Fact} (ha : a ≠ y) (h : Occurs x (y ∉ ·) fs) :
    Occurs x (y ∉ ·) (a :: fs) := by
  obtain ⟨u, w, rfl, p⟩ := h
  exact ⟨a :: u, w, rfl, by simp [p, Ne.symm ha]⟩

/-- Of two distinct facts, at most one occurs before every occurrence of the other. -/
theorem occurs_exclusive (ne : x ≠ y) (hx : Occurs x (y ∉ ·) fs) (hy : Occurs y (x ∉ ·) fs) :
    False := by
  obtain ⟨u, w, rfl, pu⟩ := hx
  obtain ⟨u', w', eq, pu'⟩ := hy
  rcases List.append_eq_append_iff.mp eq with ⟨a', rfl, e⟩ | ⟨c', rfl, e⟩
  · cases a' with
    | nil => exact ne (List.cons.inj e).1
    | cons b a' =>
      obtain ⟨rfl, _⟩ := List.cons.inj e
      exact pu' (by simp)
  · cases c' with
    | nil => exact ne (List.cons.inj e).1.symm
    | cons b c' =>
      obtain ⟨rfl, _⟩ := List.cons.inj e
      exact pu (by simp)

/-- Of two distinct facts, if either occurs, one occurs first. -/
theorem occurs_first (ne : x ≠ y) (h : x ∈ fs ∨ y ∈ fs) :
    Occurs x (y ∉ ·) fs ∨ Occurs y (x ∉ ·) fs := by
  induction fs with
  | nil => simp at h
  | cons a fs ih =>
    by_cases ax : a = x
    · subst ax
      exact .inl ⟨[], fs, rfl, by simp⟩
    by_cases ay : a = y
    · subst ay
      exact .inr ⟨[], fs, rfl, by simp⟩
    have h' : x ∈ fs ∨ y ∈ fs := by
      simp only [List.mem_cons] at h
      rcases h with (h | h) | (h | h)
      · exact absurd h.symm ax
      · exact .inl h
      · exact absurd h.symm ay
      · exact .inr h
    rcases ih h' with h | h
    · exact .inl (occurs_cons_of ay h)
    · exact .inr (occurs_cons_of ax h)

theorem occurs_before_iff (ne : x ≠ y) :
    Occurs y (x ∉ ·) fs ↔ y ∈ fs ∧ ¬Occurs x (y ∉ ·) fs := by
  constructor
  · intro h
    exact ⟨occurs_mem h, fun g => occurs_exclusive ne g h⟩
  · rintro ⟨mem, no⟩
    exact (occurs_first ne (.inr mem)).resolve_left no

theorem repeated_snoc : Repeated x (fs ++ [y]) ↔ Repeated x fs ∨ (y = x ∧ x ∈ fs) := by
  rw [repeated_iff, repeated_iff, occurs_snoc]

theorem malformed_snoc : Malformed (fs ++ [y]) ↔ Malformed fs ∨
    (y = .marking ∧ .marking ∈ fs) ∨ (y = .threshold ∧ .threshold ∈ fs) ∨
    (y = .completion ∧ (.completion ∈ fs ∨ .marking ∉ fs)) := by
  simp only [Malformed, repeated_snoc, occurs_snoc]
  grind

theorem not_malformed_nil : ¬Malformed [] := by
  simp [Malformed, repeated_iff, not_occurs_nil]

theorem malformed_append (h : Malformed fs) (t : List Fact) : Malformed (fs ++ t) := by
  induction t using snoc_induction with
  | nil => simpa using h
  | snoc t f ih =>
    rw [← List.append_assoc, malformed_snoc]
    exact .inl ih

/-- In a well-formed record, a completion follows a marking crossing. -/
theorem marking_of_completion (good : ¬Malformed fs) (h : .completion ∈ fs) : .marking ∈ fs := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u, w, rfl⟩ := List.append_of_mem h
  exact good (.inr (.inr (.inr ⟨u, w, rfl, fun m => no (by simp [m])⟩)))

/-! ## The facts before the first marking crossing -/

/-- The facts before the first marking crossing, or all facts when there is none. -/
def beforeEntry : List Fact → List Fact
  | [] => []
  | f :: fs => if f = .marking then [] else f :: beforeEntry fs

theorem marking_not_mem_beforeEntry (fs : List Fact) : .marking ∉ beforeEntry fs := by
  induction fs with
  | nil => simp [beforeEntry]
  | cons f fs ih =>
    unfold beforeEntry
    split
    · simp
    · simp_all [eq_comm]

theorem beforeEntry_append {u : List Fact} (h : .marking ∉ u) (w : List Fact) :
    beforeEntry (u ++ w) = u ++ beforeEntry w := by
  induction u with
  | nil => rfl
  | cons f u ih =>
    simp only [List.mem_cons, not_or] at h
    simp [beforeEntry, Ne.symm h.1, ih h.2]

theorem beforeEntry_split {u : List Fact} (h : .marking ∉ u) (w : List Fact) :
    beforeEntry (u ++ .marking :: w) = u := by
  simp [beforeEntry_append h, beforeEntry]

theorem beforeEntry_of_not_mem (h : .marking ∉ fs) : beforeEntry fs = fs := by
  simpa [beforeEntry] using beforeEntry_append h []

theorem split_beforeEntry (h : .marking ∈ fs) : ∃ w, fs = beforeEntry fs ++ .marking :: w := by
  obtain ⟨u, w, rfl⟩ := List.append_of_mem h
  induction u with
  | nil => exact ⟨w, by simp [beforeEntry]⟩
  | cons f u ih =>
    by_cases hf : f = .marking
    · subst hf
      exact ⟨u ++ .marking :: w, by simp [beforeEntry]⟩
    · obtain ⟨w', eq⟩ := ih (by simp)
      refine ⟨w', ?_⟩
      simp only [List.cons_append, beforeEntry, hf, ite_false]
      exact congrArg (f :: ·) eq

theorem beforeEntry_frozen (h : .marking ∈ fs) (t : List Fact) :
    beforeEntry (fs ++ t) = beforeEntry fs := by
  obtain ⟨w, eq⟩ := split_beforeEntry h
  rw [eq, List.append_assoc, List.cons_append,
    beforeEntry_split (marking_not_mem_beforeEntry fs), beforeEntry_split
      (marking_not_mem_beforeEntry fs)]

/-- An antecedent is among the facts before the first marking crossing exactly when it occurs
with no marking crossing before it. -/
theorem mem_beforeEntry (ne : x ≠ .marking) :
    x ∈ beforeEntry fs ↔ Occurs x (.marking ∉ ·) fs := by
  constructor
  · intro mem
    obtain ⟨u, v, eq⟩ := List.append_of_mem mem
    have no : .marking ∉ u := fun m =>
      marking_not_mem_beforeEntry fs (eq ▸ List.mem_append_left _ m)
    by_cases hm : .marking ∈ fs
    · obtain ⟨w, split⟩ := split_beforeEntry hm
      exact ⟨u, v ++ .marking :: w, by rw [split, eq]; simp, no⟩
    · rw [beforeEntry_of_not_mem hm] at eq
      exact ⟨u, v, eq, no⟩
  · rintro ⟨u, w, rfl, no⟩
    rw [beforeEntry_append no]
    simp [beforeEntry, ne]

theorem atEntry_met_iff :
    AtEntry P fs .met ↔ .marking ∈ fs ∧ P (beforeEntry fs) := by
  constructor
  · rintro ⟨u, w, rfl, no, p⟩
    exact ⟨by simp, by rwa [beforeEntry_split no]⟩
  · rintro ⟨mem, p⟩
    obtain ⟨w, eq⟩ := split_beforeEntry mem
    exact ⟨_, w, eq, marking_not_mem_beforeEntry fs, p⟩

theorem atEntry_failed_iff :
    AtEntry P fs .failed ↔ .marking ∈ fs ∧ ¬P (beforeEntry fs) :=
  atEntry_met_iff (P := fun u => ¬P u)

theorem atEntry_unique {o o' : Outcome} (h : AtEntry P fs o) (h' : AtEntry P fs o') : o = o' := by
  have a := @atEntry_met_iff P fs
  have b := @atEntry_failed_iff P fs
  have c : AtEntry P fs .pending ↔ .marking ∉ fs := Iff.rfl
  cases o <;> cases o' <;> first | rfl | (exfalso; grind)

theorem atEntry_exists (P : List Fact → Prop) (fs : List Fact) : ∃ o, AtEntry P fs o := by
  by_cases hm : .marking ∈ fs
  · by_cases p : P (beforeEntry fs)
    · exact ⟨.met, atEntry_met_iff.mpr ⟨hm, p⟩⟩
    · exact ⟨.failed, atEntry_failed_iff.mpr ⟨hm, p⟩⟩
  · exact ⟨.pending, hm⟩

theorem atEntry_frozen (h : .marking ∈ fs) (t : List Fact) (o : Outcome) :
    AtEntry P (fs ++ t) o ↔ AtEntry P fs o := by
  cases o
  · simp only [atEntry_met_iff, beforeEntry_frozen h, List.mem_append, h, true_or]
  · simp only [atEntry_failed_iff, beforeEntry_frozen h, List.mem_append, h, true_or]
  · simp [AtEntry, h]

/-! ## One outcome for every record -/

theorem judged_unique {a : Alternative} {o o' : Outcome} (h : Judged fs a o)
    (h' : Judged fs a o') : o = o' := by
  cases a
  case completedFirst =>
    have ne : Fact.completion ≠ .threshold := by decide
    cases o <;> cases o' <;> simp only [Judged] at h h' <;> first
      | rfl
      | exact (occurs_exclusive ne h h').elim
      | exact (occurs_exclusive ne h' h).elim
      | exact absurd (occurs_mem h) h'.1
      | exact absurd (occurs_mem h') h.1
      | exact absurd (occurs_mem h) h'.2
      | exact absurd (occurs_mem h') h.2
  all_goals exact atEntry_unique h h'

theorem judged_exists (fs : List Fact) (a : Alternative) : ∃ o, Judged fs a o := by
  cases a
  case completedFirst =>
    by_cases h : .completion ∈ fs ∨ .threshold ∈ fs
    · rcases occurs_first (by decide) h with h | h
      · exact ⟨.met, h⟩
      · exact ⟨.failed, h⟩
    · exact ⟨.pending, by simpa [Judged, not_or] using h⟩
  all_goals exact atEntry_exists _ fs

theorem combined_unique {o o' : Outcome} (h : Combined fs o) (h' : Combined fs o') : o = o' := by
  cases o <;> cases o' <;> simp only [Combined] at h h' <;> first
    | rfl
    | (obtain ⟨a, ha⟩ := h; exact absurd (judged_unique ha (h' a)) (by decide))
    | (obtain ⟨a, ha⟩ := h'; exact absurd (judged_unique ha (h a)) (by decide))
    | (obtain ⟨a, ha⟩ := h; exact absurd ha (h'.1 a))
    | (obtain ⟨a, ha⟩ := h'; exact absurd ha (h.1 a))
    | (obtain ⟨a, ha⟩ := h'.2; exact absurd (judged_unique ha (h a)) (by decide))
    | (obtain ⟨a, ha⟩ := h.2; exact absurd (judged_unique ha (h' a)) (by decide))

theorem combined_exists (fs : List Fact) : ∃ o, Combined fs o := by
  by_cases met : ∃ a, Judged fs a .met
  · exact ⟨.met, met⟩
  by_cases failed : ∀ a, Judged fs a .failed
  · exact ⟨.failed, failed⟩
  refine ⟨.pending, fun a h => met ⟨a, h⟩, ?_⟩
  obtain ⟨a, no⟩ := Classical.not_forall.mp failed
  obtain ⟨o, ho⟩ := judged_exists fs a
  cases o
  · exact absurd ⟨a, ho⟩ met
  · exact absurd ho no
  · exact ⟨a, ho⟩

theorem staged_unique {p q : Stage} (h : Staged fs p) (h' : Staged fs q) : p = q := by
  cases p <;> cases q <;> simp_all [Staged]

theorem staged_exists (fs : List Fact) : ∃ p, Staged fs p := by
  by_cases hm : .marking ∈ fs
  · by_cases hc : .completion ∈ fs
    · exact ⟨.completed, hm, hc⟩
    · exact ⟨.entered, hm, hc⟩
  · exact ⟨.awaiting, hm⟩

theorem code_inj {o o' : Outcome} (h : Findings.code o = Findings.code o') : o = o' :=
  Findings.code_inj.mp h

theorem Stage.code_inj {p q : Stage} (h : p.code = q.code) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

/-- The specification determines at most one assessment of a record. -/
theorem reported_unique {r r' : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    (h : Reported fs r) (h' : Reported fs r') : r = r' := by
  rcases h with ⟨_, rfl⟩ | ⟨good, p, a, b, c, g, e, hp, ha, hb, hc, hg, he, rfl⟩
  · rcases h' with ⟨_, rfl⟩ | ⟨good, _⟩
    · rfl
    · contradiction
  · rcases h' with ⟨bad, _⟩ | ⟨_, p', a', b', c', g', e', hp', ha', hb', hc', hg', he', rfl⟩
    · contradiction
    · rw [staged_unique hp hp', judged_unique ha ha', judged_unique hb hb',
        judged_unique hc hc', judged_unique hg hg', combined_unique he he']

theorem judged_outcome (fs : List Fact) (a : Alternative) : Judged fs a (outcome fs a) := by
  obtain ⟨o, ho⟩ := judged_exists fs a
  unfold outcome
  split
  · assumption
  split
  · assumption
  cases o
  · contradiction
  · contradiction
  · exact ho

theorem combined_combined (fs : List Fact) : Combined fs (combined fs) := by
  obtain ⟨o, ho⟩ := combined_exists fs
  unfold combined
  split
  · assumption
  split
  · assumption
  cases o
  · contradiction
  · contradiction
  · exact ho

theorem staged_stage (fs : List Fact) : Staged fs (stage fs) := by
  unfold stage
  by_cases hm : .marking ∈ fs <;> by_cases hc : .completion ∈ fs <;> simp [hm, hc, Staged]

/-- The reference evaluator gives the assessment that the specification determines. -/
theorem reported_reference (fs : List Fact) : Reported fs (reference fs) := by
  unfold reference
  split
  · exact .inl ⟨‹_›, rfl⟩
  · exact .inr ⟨‹_›, _, _, _, _, _, _, staged_stage fs, judged_outcome fs _, judged_outcome fs _,
      judged_outcome fs _, judged_outcome fs _, combined_combined fs, rfl⟩

theorem reported_iff {r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64} :
    Reported fs r ↔ r = reference fs :=
  ⟨fun h => reported_unique h (reported_reference fs), fun h => h ▸ reported_reference fs⟩

/-! ## The freeze at the first marking crossing -/

/-- After the first marking crossing, appended facts change none of (b), (c), and (g)(3). -/
theorem judged_frozen {a : Alternative} (ha : a ≠ .completedFirst) (h : .marking ∈ fs)
    (t : List Fact) (o : Outcome) : Judged (fs ++ t) a o ↔ Judged fs a o := by
  cases a
  · contradiction
  all_goals exact atEntry_frozen h t o

theorem occurs_append (h : Occurs x P fs) (t : List Fact) : Occurs x P (fs ++ t) := by
  obtain ⟨u, w, rfl, p⟩ := h
  exact ⟨u, w ++ t, by simp, p⟩

/-- A met or failed alternative stays so when facts are appended: a later completion cannot
repair (a) after the threshold, and nothing changes (b), (c), or (g)(3) after the marking
crossing. -/
theorem judged_stable {a : Alternative} {o : Outcome} (decided : o ≠ .pending)
    (h : Judged fs a o) (t : List Fact) : Judged (fs ++ t) a o := by
  cases a <;> cases o <;> first | exact absurd rfl decided | exact occurs_append h t

theorem combined_stable {o : Outcome} (decided : o ≠ .pending) (h : Combined fs o)
    (t : List Fact) : Combined (fs ++ t) o := by
  cases o
  · obtain ⟨a, ha⟩ := h
    exact ⟨a, judged_stable (by decide) ha t⟩
  · exact fun a => judged_stable (by decide) (h a) t
  · exact absurd rfl decided

/-- Before any marking crossing, the disjunction is not met. -/
theorem not_met_before_entry (good : ¬Malformed fs) (h : .marking ∉ fs) : ¬Combined fs .met := by
  rintro ⟨a, ha⟩
  cases a
  case completedFirst => exact h (marking_of_completion good (occurs_mem ha))
  all_goals exact h (by obtain ⟨u, w, rfl, _⟩ := ha; simp)

end Demos.ATC.Arrival
