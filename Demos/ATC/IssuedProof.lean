module

public import Demos.ATC.Issued

@[expose] public section

/-! The flags of each visit agree with `Open` after every chronological history, and the
slot table answers the strip test of `Occupied`.  The result for one visit depends only
on that visit's events, so every interleaving with the same events per visit agrees. -/

namespace Demos.ATC.Issued

/-- Induction that appends one event at the end of a chronological history. -/
@[elab_as_elim]
theorem concat_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (concat : ∀ h e, motive h → motive (h ++ [e])) (h : List α) : motive h := by
  rw [← List.reverse_reverse h]
  induction h.reverse with
  | nil => exact nil
  | cons e t ih =>
    rw [List.reverse_cons]
    exact concat _ _ ih

theorem sublist_concat_iff {α : Type} {p l : List α} {a e : α} :
    List.Sublist (p ++ [a]) (l ++ [e]) ↔ List.Sublist (p ++ [a]) l ∨ (List.Sublist p l ∧ a = e) := by
  have flip (x y : List α) : List.Sublist x y ↔ List.Sublist x.reverse y.reverse :=
    List.reverse_sublist.symm
  rw [flip (p ++ [a]) (l ++ [e]), flip (p ++ [a]) l, flip p l]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  rw [List.sublist_cons_iff]
  constructor
  · rintro (s | ⟨r, eq, s⟩)
    · exact .inl s
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inr ⟨s, rfl⟩
  · rintro (s | ⟨s, rfl⟩)
    · exact .inl s
    · exact .inr ⟨p.reverse, rfl, s⟩

theorem sublist_two {α : Type} {a b e : α} {l : List α} :
    List.Sublist [a, b] (l ++ [e]) ↔ List.Sublist [a, b] l ∨ (a ∈ l ∧ b = e) := by
  simpa using sublist_concat_iff (p := [a]) (a := b) (l := l) (e := e)

theorem sublist_three {α : Type} {a b c e : α} {l : List α} :
    List.Sublist [a, b, c] (l ++ [e]) ↔
      List.Sublist [a, b, c] l ∨ (List.Sublist [a, b] l ∧ c = e) :=
  sublist_concat_iff (p := [a, b])

theorem sublist_four {α : Type} {a b c d e : α} {l : List α} :
    List.Sublist [a, b, c, d] (l ++ [e]) ↔
      List.Sublist [a, b, c, d] l ∨ (List.Sublist [a, b, c] l ∧ d = e) :=
  sublist_concat_iff (p := [a, b, c])

variable {κ : Type} [DecidableEq κ]

/-- The events after the latest issue or entry of `v`, or the whole history without one. -/
def since (v : Visit κ) (h : List (Event κ)) : List (Event κ) :=
  h.foldl (fun acc e => if Opening v e then [] else acc ++ [e]) []

theorem since_concat (v : Visit κ) (h : List (Event κ)) (e : Event κ) :
    since v (h ++ [e]) = if Opening v e then [] else since v h ++ [e] := by
  simp [since, List.foldl_append]

theorem latest_iff {v : Visit κ} {h rest : List (Event κ)} :
    (∃ before x, h = before ++ x :: rest ∧ Opening v x ∧ ∀ y ∈ rest, ¬ Opening v y) ↔
      (∃ x ∈ h, Opening v x) ∧ rest = since v h := by
  induction h using concat_induction generalizing rest with
  | nil => simp
  | concat h e ih =>
    rw [since_concat]
    have last {b r : List (Event κ)} {x y : Event κ} (eq : h ++ [e] = b ++ x :: (r ++ [y])) :
        h = b ++ x :: r ∧ e = y := by
      rw [← List.cons_append, ← List.append_assoc] at eq
      exact List.append_singleton_inj.mp eq
    by_cases oe : Opening v e
    · simp only [oe, ite_true]
      constructor
      · rintro ⟨b, x, eq, _, none⟩
        refine ⟨⟨e, by simp, oe⟩, ?_⟩
        obtain rfl | ⟨r, y, rfl⟩ : rest = [] ∨ ∃ r y, rest = r ++ [y] := by
          simpa [List.concat_eq_append] using List.eq_nil_or_concat rest
        · rfl
        · obtain ⟨_, rfl⟩ := last eq
          exact absurd oe (none e (by simp))
      · rintro ⟨_, rfl⟩
        exact ⟨h, e, rfl, oe, by simp⟩
    · simp only [oe, ite_false]
      have mem : (∃ x ∈ h ++ [e], Opening v x) ↔ ∃ x ∈ h, Opening v x := by
        constructor
        · rintro ⟨x, m, o⟩
          rcases List.mem_append.mp m with m | m
          · exact ⟨x, m, o⟩
          · rw [List.mem_singleton] at m
            subst m
            exact absurd o oe
        · rintro ⟨x, m, o⟩
          exact ⟨x, List.mem_append_left _ m, o⟩
      rw [mem]
      constructor
      · rintro ⟨b, x, eq, ox, none⟩
        obtain rfl | ⟨r, y, rfl⟩ : rest = [] ∨ ∃ r y, rest = r ++ [y] := by
          simpa [List.concat_eq_append] using List.eq_nil_or_concat rest
        · obtain ⟨_, rfl⟩ := List.append_singleton_inj.mp eq
          exact absurd ox oe
        · obtain ⟨hh, rfl⟩ := last eq
          obtain ⟨ex, rfl⟩ := (ih (rest := r)).mp
            ⟨b, x, hh, ox, fun z hz => none z (List.mem_append_left _ hz)⟩
          exact ⟨ex, rfl⟩
      · rintro ⟨ex, rfl⟩
        obtain ⟨b, x, eq, ox, none⟩ := (ih (rest := since v h)).mpr ⟨ex, rfl⟩
        refine ⟨b, x, (congrArg (· ++ [e]) eq).trans (by simp), ox, ?_⟩
        intro y hy
        rcases List.mem_append.mp hy with m | m
        · exact none y m
        · rw [List.mem_singleton] at m
          subst m
          exact oe

/-- `Open` with the events after the latest opening given by `since`. -/
theorem open_iff_since {h : List (Event κ)} {v : Visit κ} :
    Open h v ↔ (∃ x ∈ h, Opening v x) ∧ ¬ Cleared v (since v h) ∧
      ¬ (Event.mk v .entered ∉ h ∧ StoppedShort v (since v h)) := by
  constructor
  · rintro ⟨b, x, r, eq, ox, none, nc, nss⟩
    obtain ⟨ex, rfl⟩ := latest_iff.mp ⟨b, x, eq, ox, none⟩
    refine ⟨ex, nc, fun ⟨ne, ss⟩ => nss ⟨?_, ne, ss⟩⟩
    rcases ox with rfl | rfl
    · rfl
    · exact absurd (by rw [eq]; simp) ne
  · rintro ⟨ex, nc, nss⟩
    obtain ⟨b, x, eq, ox, none⟩ := latest_iff.mpr ⟨ex, rfl⟩
    exact ⟨b, x, since v h, eq, ox, none, nc, fun ⟨_, ne, ss⟩ => nss ⟨ne, ss⟩⟩

/-- Each flag has a meaning on the history. -/
structure Represents (v : Visit κ) (h : List (Event κ)) (s : Flags) : Prop where
  opened : s.opened = true ↔ ∃ x ∈ h, Opening v x
  entered : s.entered = true ↔ Event.mk v .entered ∈ h
  clear : s.clear = true ↔ Event.mk v .clear ∈ since v h
  completed : s.completed = true ↔ Cleared v (since v h)
  cancelled : s.cancelled = true ↔ Event.mk v .cancel ∈ since v h
  acknowledged : s.acknowledged = true ↔
    List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩] (since v h)
  stopped : s.stopped = true ↔
    List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩, ⟨v, .stopShort⟩] (since v h)
  reported : s.reported = true ↔ StoppedShort v (since v h)

/-- The flags of one visit after a history.  Events of other visits leave them alone. -/
def replay (v : Visit κ) (h : List (Event κ)) : Flags :=
  h.foldl (fun s e => if e.visit = v then next s e.fact else s) {}

theorem replay_concat (v : Visit κ) (h : List (Event κ)) (e : Event κ) :
    replay v (h ++ [e]) = if e.visit = v then next (replay v h) e.fact else replay v h := by
  simp [replay, List.foldl_append]

theorem replay_append (v : Visit κ) (h t : List (Event κ)) :
    replay v (h ++ t) =
      t.foldl (fun s e => if e.visit = v then next s e.fact else s) (replay v h) := by
  simp [replay, List.foldl_append]

theorem initial_represents (v : Visit κ) : Represents v [] {} := by
  constructor <;> simp [since, Cleared, StoppedShort]

theorem represents_concat {v : Visit κ} {h : List (Event κ)} {s : Flags}
    (rep : Represents v h s) (e : Event κ) :
    Represents v (h ++ [e]) (if e.visit = v then next s e.fact else s) := by
  obtain ⟨w, f⟩ := e
  rcases rep with ⟨op, en, cl, co, ca, ac, st, re⟩
  unfold Cleared at co
  unfold StoppedShort at re
  by_cases same : w = v
  · subst same
    cases f
    all_goals
      constructor <;>
        simp [next, since_concat, Opening, Cleared, StoppedShort, sublist_two, sublist_three,
          sublist_four, op, en, cl, co, ca, ac, st, re, or_and_right, exists_or]
  · constructor <;>
      simp [same, since_concat, Cleared, StoppedShort, sublist_two, sublist_three,
        sublist_four, op, en, cl, co, ca, ac, st, re, or_and_right, exists_or, Ne.symm same,
        Opening]

theorem replay_represents (v : Visit κ) (h : List (Event κ)) : Represents v h (replay v h) := by
  induction h using concat_induction with
  | nil => exact initial_represents v
  | concat h e ih =>
    rw [replay_concat]
    exact represents_concat ih e

/-- The unresolved flag of a visit is the specification's open duty. -/
theorem unresolved_iff {h : List (Event κ)} {v : Visit κ} :
    (replay v h).unresolved = true ↔ Open h v := by
  have rep := replay_represents v h
  rw [open_iff_since, ← rep.opened, ← rep.completed, ← rep.entered, ← rep.reported]
  generalize replay v h = s
  obtain ⟨o, en, _, co, _, _, _, re⟩ := s
  cases o <;> cases co <;> cases en <;> cases re <;> simp [Flags.unresolved]

theorem get_record (t : Table κ) (e : Event κ) (v : Visit κ) :
    (t.record e).get v = if e.visit = v then next (t.get v) e.fact else t.get v := by
  unfold Table.record
  split
  · next seen =>
    obtain ⟨q, qmem, qkey⟩ := List.any_eq_true.mp seen
    simp only [decide_eq_true_eq] at qkey
    have keep : ((fun p : Visit κ × Flags => decide (p.1 = v)) ∘
        fun p => if p.1 = e.visit then (p.1, next p.2 e.fact) else p) =
        fun p => decide (p.1 = v) := by
      funext p
      by_cases k : p.1 = e.visit <;> simp [k]
    unfold Table.get
    rw [List.find?_map, keep]
    cases found : t.find? (fun p => decide (p.1 = v)) with
    | none =>
      have absent := List.find?_eq_none.mp found
      have : e.visit ≠ v := fun eq => absent q qmem (by simp [qkey, eq])
      simp [this]
    | some p =>
      have key : p.1 = v := by simpa using List.find?_some found
      by_cases k : e.visit = v
      · simp [k, key]
      · simp [k, key, Ne.symm k]
  · next unseen =>
    have absent : ∀ p ∈ t, p.1 ≠ e.visit := by
      intro p mem eq
      exact unseen (List.any_eq_true.mpr ⟨p, mem, by simp [eq]⟩)
    by_cases k : e.visit = v
    · subst k
      have none : t.find? (fun p => decide (p.1 = e.visit)) = none :=
        List.find?_eq_none.mpr fun p mem => by simpa using absent p mem
      simp [Table.get, none]
    · simp [Table.get, k]

theorem run_get (h : List (Event κ)) (v : Visit κ) : (run h).get v = replay v h := by
  induction h using concat_induction with
  | nil => rfl
  | concat h e ih =>
    rw [run, List.foldl_append, List.foldl_cons, List.foldl_nil, ← run, get_record, ih,
      replay_concat]

/-- The program's answer for a visit, after any chronological history. -/
theorem agrees (h : List (Event κ)) (v : Visit κ) :
    ((run h).get v).unresolved = true ↔ Open h v := by
  rw [run_get]
  exact unresolved_iff

/-- The same agreement after every prefix of a stream. -/
theorem prefix_agrees (xs : List (Event κ)) (n : Nat) (v : Visit κ) :
    ((run (xs.take n)).get v).unresolved = true ↔ Open (xs.take n) v :=
  agrees _ v

/-- Each slot holds the flags of its visit. -/
def Consistent (t : Table κ) : Prop := ∀ p ∈ t, t.get p.1 = p.2

theorem record_consistent {t : Table κ} (c : Consistent t) (e : Event κ) :
    Consistent (t.record e) := by
  intro p mem
  rw [get_record]
  unfold Table.record at mem
  split at mem
  · next seen =>
    obtain ⟨q, qmem, rfl⟩ := List.mem_map.mp mem
    have := c q qmem
    by_cases k : q.1 = e.visit
    · rw [k] at this
      simp [k, this]
    · simp [k, Ne.symm k, this]
  · next unseen =>
    rcases List.mem_cons.mp mem with rfl | mem
    · have none : t.find? (fun p => decide (p.1 = e.visit)) = none :=
        List.find?_eq_none.mpr fun p m eq =>
          unseen (List.any_eq_true.mpr ⟨p, m, eq⟩)
      simp [Table.get, none]
    · have : e.visit ≠ p.1 := fun eq =>
        unseen (List.any_eq_true.mpr ⟨p, mem, by simp [eq]⟩)
      simp [this, c p mem]

theorem run_consistent (h : List (Event κ)) : Consistent (run h) := by
  induction h using concat_induction with
  | nil => intro p mem; cases mem
  | concat h e ih =>
    rw [run, List.foldl_append, List.foldl_cons, List.foldl_nil, ← run]
    exact record_consistent ih e

theorem free_iff {t : Table κ} (c : Consistent t) (r : Runway) :
    t.free r = true ↔ ∀ v : Visit κ, v.runway = r → (t.get v).unresolved = false := by
  constructor
  · intro all v strip
    cases found : t.find? (fun p => decide (p.1 = v)) with
    | none => simp [Table.get, found, Flags.unresolved]
    | some p =>
      have mem := List.mem_of_find?_eq_some found
      have key : p.1 = v := by simpa using List.find?_some found
      have := List.all_eq_true.mp all p mem
      simp only [Table.get, found]
      simpa [key, strip] using this
  · intro none
    apply List.all_eq_true.mpr
    intro p mem
    by_cases strip : p.1.runway = r
    · have := none p.1 strip
      rw [c p mem] at this
      simp [this]
    · simp [strip]

/-- The strip test of the table is the specification's strip test. -/
theorem free_run_iff (h : List (Event κ)) (r : Runway) :
    (run h).free r = true ↔ ¬ Occupied h r := by
  rw [free_iff (run_consistent h)]
  simp only [Occupied, not_exists, not_and]
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro _
  rw [← agrees h v]
  simp

theorem replay_filter (v : Visit κ) (h : List (Event κ)) :
    replay v (h.filter fun e => e.visit = v) = replay v h := by
  induction h using concat_induction with
  | nil => rfl
  | concat h e ih =>
    rw [List.filter_append, replay_concat]
    by_cases k : e.visit = v
    · simp [k, replay_concat, ih]
    · simp [k, ih]

/-- Only the visit's own events decide its duty. -/
theorem open_filter (h : List (Event κ)) (v : Visit κ) :
    Open h v ↔ Open (h.filter fun e => e.visit = v) v := by
  rw [← unresolved_iff, ← unresolved_iff, replay_filter]

/-- Two interleavings with the same events for `v` give `v` the same duty. -/
theorem interleaving {h₁ h₂ : List (Event κ)} (v : Visit κ)
    (same : (h₁.filter fun e => e.visit = v) = h₂.filter fun e => e.visit = v) :
    Open h₁ v ↔ Open h₂ v := by
  rw [open_filter h₁, open_filter h₂, same]

/-- Evidence about another visit leaves the duty of `v` unchanged. -/
theorem open_other (h : List (Event κ)) {e : Event κ} {v : Visit κ} (other : e.visit ≠ v) :
    Open (h ++ [e]) v ↔ Open h v := by
  rw [← unresolved_iff, ← unresolved_iff, replay_concat]
  simp [other]

/-- Evidence about a visit on another strip leaves the strip test unchanged. -/
theorem occupied_other (h : List (Event κ)) {e : Event κ} {r : Runway}
    (other : e.visit.runway ≠ r) : Occupied (h ++ [e]) r ↔ Occupied h r := by
  simp only [Occupied]
  apply exists_congr
  intro v
  apply and_congr_right
  intro strip
  exact open_other h fun eq => other (eq ▸ strip)

/-- Only the strip's own events decide the strip test. -/
theorem occupied_filter (h : List (Event κ)) (r : Runway) :
    Occupied h r ↔ Occupied (h.filter fun e => e.visit.runway = r) r := by
  simp only [Occupied]
  apply exists_congr
  intro v
  apply and_congr_right
  intro strip
  rw [open_filter h v, open_filter (h.filter fun e => e.visit.runway = r) v, List.filter_filter]
  apply iff_of_eq
  congr 2
  funext e
  by_cases k : e.visit = v
  · simp [k, strip]
  · simp [k]

omit [DecidableEq κ] in
/-- An issue or an entry opens the duty, whatever came before. -/
theorem opening_opens (h : List (Event κ)) {v : Visit κ} {e : Event κ} (o : Opening v e) :
    Open (h ++ [e]) v :=
  ⟨h, e, [], rfl, o, by simp, by simp [Cleared], by simp [StoppedShort]⟩

omit [DecidableEq κ] in
/-- A duty needs an issue or an entry. -/
theorem open_opening {h : List (Event κ)} {v : Visit κ} (o : Open h v) :
    ∃ x ∈ h, Opening v x := by
  obtain ⟨b, x, r, rfl, ox, _⟩ := o
  exact ⟨x, by simp, ox⟩

/-- A proposal, a withheld endorsement, or a withdrawal changes no duty. -/
theorem inert (h : List (Event κ)) (v : Visit κ) {e : Event κ}
    (f : e.fact = .proposed ∨ e.fact = .withheld ∨ e.fact = .withdrawn) :
    Open (h ++ [e]) v ↔ Open h v := by
  rw [← unresolved_iff, ← unresolved_iff, replay_concat]
  rcases f with f | f | f <;> simp [f, next]

/-- Before an issue or entry, only the observed entries of the visit affect its duty.
Resolution evidence before it counts for nothing. -/
theorem earlier_evidence (h t : List (Event κ)) {v : Visit κ} {x : Event κ} (o : Opening v x) :
    Open (h ++ x :: t) v ↔ Open ((h.filter fun e => e = ⟨v, .entered⟩) ++ x :: t) v := by
  have key : ∀ g : List (Event κ),
      replay v (g ++ x :: t) = t.foldl (fun s e => if e.visit = v then next s e.fact else s)
        (next (replay v g) x.fact) := by
    intro g
    have visit : x.visit = v := by rcases o with rfl | rfl <;> rfl
    rw [← List.singleton_append, ← List.append_assoc, replay_append, replay_concat,
      ite_eq_left visit]
  have entered : (replay v h).entered =
      (replay v (h.filter fun e => e = ⟨v, .entered⟩)).entered := by
    apply Bool.eq_iff_iff.mpr
    rw [(replay_represents v h).entered, (replay_represents v _).entered]
    simp
  have step : next (replay v h) x.fact =
      next (replay v (h.filter fun e => e = ⟨v, .entered⟩)) x.fact := by
    rcases o with rfl | rfl <;> simp [next, entered]
  rw [← unresolved_iff, ← unresolved_iff, key, key, step]

theorem next_release {s : Flags} {f : Fact} (u : s.unresolved = true)
    (r : (next s f).unresolved = false) : f = .completionReport ∨ f = .stopReport := by
  cases f <;> simp_all [next, Flags.unresolved]

theorem next_release_entered {s : Flags} {f : Fact} (en : s.entered = true)
    (u : s.unresolved = true) (r : (next s f).unresolved = false) : f = .completionReport := by
  cases f <;> simp_all [next, Flags.unresolved]

/-- Only a report of the visit ends an open duty. -/
theorem release_report {h : List (Event κ)} {v : Visit κ} {e : Event κ}
    (before : Open h v) (after : ¬ Open (h ++ [e]) v) :
    e = ⟨v, .completionReport⟩ ∨ e = ⟨v, .stopReport⟩ := by
  rw [← unresolved_iff, replay_concat] at after
  rw [← unresolved_iff] at before
  obtain ⟨w, f⟩ := e
  by_cases same : w = v
  · subst same
    simp only [ite_true, Bool.not_eq_true] at after
    rcases next_release before after with rfl | rfl <;> simp
  · simp [same, before] at after

/-- After an observed entry, only a completion report ends an open duty. -/
theorem release_entered {h : List (Event κ)} {v : Visit κ} {e : Event κ}
    (entry : Event.mk v .entered ∈ h) (before : Open h v) (after : ¬ Open (h ++ [e]) v) :
    e = ⟨v, .completionReport⟩ := by
  have en := (replay_represents v h).entered.mpr entry
  rw [← unresolved_iff, replay_concat] at after
  rw [← unresolved_iff] at before
  obtain ⟨w, f⟩ := e
  by_cases same : w = v
  · subst same
    simp only [ite_true, Bool.not_eq_true] at after
    rw [next_release_entered en before after]
  · simp [same, before] at after

/-- Without a report of the visit, an open duty stays open. -/
theorem open_without_report {h : List (Event κ)} {v : Visit κ} (o : Open h v)
    (t : List (Event κ))
    (none : Event.mk v .completionReport ∉ t ∧ Event.mk v .stopReport ∉ t) :
    Open (h ++ t) v := by
  induction t using concat_induction with
  | nil => simpa using o
  | concat t e ih =>
    have prior := ih ⟨fun m => none.1 (List.mem_append_left _ m),
      fun m => none.2 (List.mem_append_left _ m)⟩
    rw [← List.append_assoc]
    refine Decidable.byContradiction fun closed => ?_
    rcases release_report prior closed with rfl | rfl
    · exact none.1 (by simp)
    · exact none.2 (by simp)

/-- After an observed entry, the duty stays open until a completion report. -/
theorem open_without_completion {h : List (Event κ)} {v : Visit κ}
    (entry : Event.mk v .entered ∈ h) (o : Open h v) (t : List (Event κ))
    (none : Event.mk v .completionReport ∉ t) : Open (h ++ t) v := by
  induction t using concat_induction with
  | nil => simpa using o
  | concat t e ih =>
    have prior := ih fun m => none (List.mem_append_left _ m)
    rw [← List.append_assoc]
    refine Decidable.byContradiction fun closed => ?_
    have := release_entered (List.mem_append_left _ entry) prior closed
    exact none (by simp [this])

/-- Distinct visits, even on one strip, can hold open duties at the same time. -/
theorem both_open (h : List (Event κ)) {v w : Visit κ} (distinct : v ≠ w) :
    Open (h ++ [⟨v, .issued⟩, ⟨w, .issued⟩]) v ∧ Open (h ++ [⟨v, .issued⟩, ⟨w, .issued⟩]) w := by
  have split : h ++ [⟨v, .issued⟩, ⟨w, .issued⟩] = (h ++ [⟨v, .issued⟩]) ++ [⟨w, .issued⟩] := by
    simp
  rw [split]
  exact ⟨(open_other _ (Ne.symm distinct)).mpr (opening_opens h (.inl rfl)),
    opening_opens _ (.inl rfl)⟩

end Demos.ATC.Issued
