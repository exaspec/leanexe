module

public import Demos.ATC.Conditions

@[expose] public section

/-! The checker agrees with the specification after every history: each status of each row, each
decision of each authorization, each duty of each notice, each status of each advisory, and each
duty and permission of each pilot request, in both directions.  The answers of earlier queries
never change, events of one machine leave the others alone, only a report of a row decides it,
and a change of a request's dependency restarts its exchange whatever came before. -/

namespace Demos.ATC.Conditions

open Issued (concat_induction)

/-! Lists and words. -/

theorem split_concat {α : Type} {l : List α} {e x : α} {P : List α → List α → Prop} :
    (∃ b a, l ++ [e] = b ++ x :: a ∧ P b a) ↔
      (∃ b a, l = b ++ x :: a ∧ P b (a ++ [e])) ∨ (x = e ∧ P l []) := by
  constructor
  · rintro ⟨b, a, eq, p⟩
    obtain rfl | ⟨a', y, rfl⟩ : a = [] ∨ ∃ a' y, a = a' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat a
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr ⟨rfl, p⟩
    · rw [← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl ⟨b, a', rfl, p⟩
  · rintro (⟨b, a, rfl, p⟩ | ⟨rfl, p⟩)
    · exact ⟨b, a ++ [e], by simp, p⟩
    · exact ⟨l, [], rfl, p⟩

theorem greatest_concat (l : List UInt64) (v : UInt64) :
    greatest (l ++ [v]) = if greatest l < v then v else greatest l := by
  simp only [greatest, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem le_greatest {l : List UInt64} {v : UInt64} (mem : v ∈ l) : v ≤ greatest l := by
  induction l using concat_induction with
  | nil => cases mem
  | concat l w ih =>
    rw [greatest_concat]
    rcases List.mem_append.mp mem with m | m
    · have := ih m
      split
      · exact UInt64.le_of_lt (UInt64.lt_of_le_of_lt this ‹_›)
      · exact this
    · rw [List.mem_singleton] at m
      subst m
      split
      · exact UInt64.le_refl _
      · exact UInt64.not_lt.mp ‹_›

theorem greatest_mem {l : List UInt64} (nonzero : greatest l ≠ 0) : greatest l ∈ l := by
  induction l using concat_induction with
  | nil => exact absurd rfl nonzero
  | concat l w ih =>
    rw [greatest_concat] at nonzero ⊢
    split
    · simp
    · rw [ite_eq_right ‹_›] at nonzero
      exact List.mem_append_left _ (ih nonzero)

variable {κ : Type} [DecidableEq κ]

theorem mem_changesOf {c : κ} {h : List (Event κ)} {v : UInt64} :
    v ∈ changesOf c h ↔ Event.change c v ∈ h := by
  simp only [changesOf, List.mem_filterMap]
  constructor
  · rintro ⟨e, mem, eq⟩
    cases e with
    | change d w =>
      by_cases same : d = c
      · subst same
        simp only [↓reduceIte, Option.some.injEq] at eq
        subst eq
        exact mem
      · simp [same] at eq
    | _ => cases eq
  · intro mem
    exact ⟨_, mem, by simp⟩

theorem mem_reportsOf {ρ : Row κ} {h : List (Event κ)} {r : Report} :
    r ∈ reportsOf ρ h ↔ Event.report ρ r ∈ h := by
  simp only [reportsOf, List.mem_filterMap]
  constructor
  · rintro ⟨e, mem, eq⟩
    cases e with
    | report σ x =>
      by_cases same : σ = ρ
      · subst same
        simp only [↓reduceIte, Option.some.injEq] at eq
        subst eq
        exact mem
      · simp [same] at eq
    | _ => cases eq
  · intro mem
    exact ⟨_, mem, by simp⟩

theorem le_version {h : List (Event κ)} {c : κ} {v : UInt64} (mem : Event.change c v ∈ h) :
    v ≤ version h c :=
  le_greatest (mem_changesOf.mpr mem)

theorem version_mem {h : List (Event κ)} {c : κ} (nonzero : version h c ≠ 0) :
    Event.change c (version h c) ∈ h :=
  mem_changesOf.mp (greatest_mem nonzero)

theorem changesOf_concat (c : κ) (h : List (Event κ)) (e : Event κ) :
    changesOf c (h ++ [e]) = changesOf c h ++ match e with
      | .change d v => if d = c then [v] else []
      | _ => [] := by
  simp only [changesOf, List.filterMap_append]
  congr 1
  cases e with
  | change d v => by_cases same : d = c <;> simp [same]
  | _ => rfl

theorem reportsOf_concat (ρ : Row κ) (h : List (Event κ)) (e : Event κ) :
    reportsOf ρ (h ++ [e]) = reportsOf ρ h ++ match e with
      | .report σ r => if σ = ρ then [r] else []
      | _ => [] := by
  simp only [reportsOf, List.filterMap_append]
  congr 1
  cases e with
  | report σ r => by_cases same : σ = ρ <;> simp [same]
  | _ => rfl

theorem reportsOf_split (ρ : Row κ) (b a : List (Event κ)) (r : Report) :
    reportsOf ρ (b ++ .report ρ r :: a) = reportsOf ρ b ++ r :: reportsOf ρ a := by
  simp [reportsOf, List.filterMap_append]

theorem greatest_le_append (l m : List UInt64) : greatest l ≤ greatest (l ++ m) := by
  induction m using concat_induction with
  | nil => simp
  | concat m v ih =>
    rw [← List.append_assoc, greatest_concat]
    split
    · exact UInt64.le_of_lt (UInt64.lt_of_le_of_lt ih ‹_›)
    · exact ih

theorem version_append (b x : List (Event κ)) (c : κ) : version b c ≤ version (b ++ x) c := by
  unfold version changesOf
  rw [List.filterMap_append]
  exact greatest_le_append _ _

/-- The events before a report in a longer history are a prefix of the shorter one. -/
theorem before_le {h before after : List (Event κ)} {e : Event κ} {ρ : Row κ} {r : Report}
    (eq : h ++ [e] = before ++ .report ρ r :: after) (other : e ≠ .report ρ r) (c : κ) :
    version before c ≤ version h c := by
  rcases (split_concat (l := h) (e := e) (x := .report ρ r) (P := fun b _ => b = before)).mp
    ⟨before, after, eq, rfl⟩ with ⟨b, a, eq', rfl⟩ | ⟨eq', _⟩
  · rw [eq']
    exact version_append b _ c
  · exact absurd eq'.symm other

/-! Conditions. -/

structure CondRep (h : List (Event κ)) (c : κ) (s : CondState) : Prop where
  version : s.version = version h c
  recovered : s.recovered = true ↔ Recovered h c
  disordered : s.disordered = true ↔ Disordered h c

theorem condRep_nil (c : κ) : CondRep [] c {} :=
  ⟨rfl, by simp [Recovered, version, changesOf, greatest], by simp [Disordered]⟩

theorem version_change (h : List (Event κ)) (c : κ) (v : UInt64) :
    version (h ++ [.change c v]) c = if version h c < v then v else version h c := by
  unfold version
  rw [changesOf_concat]
  simp only [↓reduceIte]
  rw [greatest_concat]

theorem version_other (h : List (Event κ)) (c : κ) {e : Event κ}
    (other : ∀ v, e ≠ .change c v) : version (h ++ [e]) c = version h c := by
  unfold version
  rw [changesOf_concat]
  cases e with
  | change d v =>
    have : d ≠ c := fun eq => other v (by rw [eq])
    simp [this]
  | _ => simp

/-- The recoveries of the history with one more event, at the version after it. -/
theorem recovered_concat (h : List (Event κ)) (c : κ) (e : Event κ) :
    Recovered (h ++ [e]) c ↔ version (h ++ [e]) c = 0 ∨
      (∃ b a, h = b ++ .recover c (version (h ++ [e]) c) :: a ∧
        Event.change c (version (h ++ [e]) c) ∈ b) ∨
      (e = .recover c (version (h ++ [e]) c) ∧ Event.change c (version (h ++ [e]) c) ∈ h) := by
  unfold Recovered
  apply or_congr_right
  rw [split_concat (P := fun b _ => Event.change c (version (h ++ [e]) c) ∈ b)]
  apply or_congr_right
  constructor
  · rintro ⟨eq, mem⟩
    exact ⟨eq.symm, mem⟩
  · rintro ⟨eq, mem⟩
    exact ⟨eq.symm, mem⟩

/-- The disordered changes of the history with one more event. -/
theorem disordered_concat (h : List (Event κ)) (c : κ) (e : Event κ) :
    Disordered (h ++ [e]) c ↔
      (∃ b w a, h = b ++ .change c w :: a ∧ w ≤ version b c ∧
        version (h ++ [e]) c = version b c) ∨
      (∃ w, e = .change c w ∧ w ≤ version h c ∧ version (h ++ [e]) c = version h c) := by
  unfold Disordered
  constructor
  · rintro ⟨b, w, a, eq, p⟩
    rcases (split_concat (l := h) (e := e) (x := .change c w)
        (P := fun b _ => w ≤ version b c ∧ version (h ++ [e]) c = version b c)).mp
        ⟨b, a, eq, p⟩ with ⟨b', a', eq', p'⟩ | ⟨eq', p'⟩
    · exact .inl ⟨b', w, a', eq', p'⟩
    · exact .inr ⟨w, eq'.symm, p'⟩
  · rintro (⟨b, w, a, eq, p⟩ | ⟨w, eq, p⟩)
    · obtain ⟨b', a', eq', p'⟩ := (split_concat (l := h) (e := e) (x := .change c w)
        (P := fun b _ => w ≤ version b c ∧ version (h ++ [e]) c = version b c)).mpr
        (.inl ⟨b, a, eq, p⟩)
      exact ⟨b', w, a', eq', p'⟩
    · obtain ⟨b', a', eq', p'⟩ := (split_concat (l := h) (e := e) (x := .change c w)
        (P := fun b _ => w ≤ version b c ∧ version (h ++ [e]) c = version b c)).mpr
        (.inr ⟨eq.symm, p⟩)
      exact ⟨b', w, a', eq', p'⟩

theorem disordered_other (h : List (Event κ)) (c : κ) {e : Event κ}
    (other : ∀ v, e ≠ .change c v) : Disordered (h ++ [e]) c ↔ Disordered h c := by
  rw [disordered_concat, version_other h c other]
  constructor
  · rintro (found | ⟨w, eq, _⟩)
    · exact found
    · exact absurd eq (other w)
  · exact .inl

theorem condRep_change {h : List (Event κ)} {c : κ} {s : CondState} (rep : CondRep h c s)
    (v : UInt64) : CondRep (h ++ [.change c v]) c (s.change v) := by
  have ver := version_change h c v
  rw [← rep.version] at ver
  unfold CondState.change
  by_cases up : s.version < v
  · rw [ite_eq_left up] at ver ⊢
    refine ⟨ver.symm, ?_, ?_⟩
    · have nonzero : v ≠ 0 := by
        intro zero
        subst zero
        exact absurd up (by simp [UInt64.lt_iff_toNat_lt])
      simp only [Bool.false_eq_true, false_iff]
      rw [recovered_concat, ver]
      rintro (zero | ⟨b, a, eq, mem⟩ | ⟨eq, _⟩)
      · exact nonzero zero
      · have := le_version (h := h) (c := c) (v := v) (by rw [eq]; simp [mem])
        rw [← rep.version] at this
        exact absurd up (UInt64.not_lt.mpr this)
      · cases eq
    · simp only [Bool.false_eq_true, false_iff]
      rw [disordered_concat, ver]
      rintro (⟨b, w, a, eq, _, same⟩ | ⟨w, eq, le, _⟩)
      · have le := version_append b (.change c w :: a) c
        rw [← eq, ← rep.version, ← same] at le
        exact absurd up (UInt64.not_lt.mpr le)
      · cases eq
        rw [← rep.version] at le
        exact absurd up (UInt64.not_lt.mpr le)
  · rw [ite_eq_right up] at ver ⊢
    refine ⟨ver.symm, ?_, ?_⟩
    · show s.recovered = true ↔ _
      rw [rep.recovered, recovered_concat, ver]
      unfold Recovered
      rw [← rep.version]
      simp
    · simp only [true_iff]
      rw [disordered_concat, ver, ← rep.version]
      exact .inr ⟨v, rfl, UInt64.not_lt.mp up, rfl⟩

theorem condRep_recover {h : List (Event κ)} {c : κ} {s : CondState} (rep : CondRep h c s)
    (v : UInt64) : CondRep (h ++ [.recover c v]) c (s.recover v) := by
  have ver := version_other h c (e := .recover c v) (by simp)
  have dis := disordered_other h c (e := .recover c v) (by simp)
  unfold CondState.recover
  by_cases now : v = s.version
  · rw [ite_eq_left now]
    refine ⟨by rw [ver, ← rep.version], ?_, by rw [dis]; exact rep.disordered⟩
    simp only [true_iff]
    rw [recovered_concat, ver]
    by_cases zero : version h c = 0
    · exact .inl zero
    · exact .inr (.inr ⟨by rw [now, rep.version], version_mem zero⟩)
  · rw [ite_eq_right now]
    refine ⟨by rw [ver, rep.version], ?_, by rw [dis]; exact rep.disordered⟩
    rw [rep.recovered, recovered_concat, ver]
    unfold Recovered
    have : ¬ v = version h c := by rw [← rep.version]; exact now
    simp [this]

theorem condRep_other {h : List (Event κ)} {c : κ} {s : CondState} (rep : CondRep h c s)
    {e : Event κ} (other : ∀ v, e ≠ .change c v ∧ e ≠ .recover c v) :
    CondRep (h ++ [e]) c s := by
  have ver := version_other h c (e := e) fun v => (other v).1
  refine ⟨by rw [ver, rep.version], ?_, by
    rw [disordered_other h c fun v => (other v).1]
    exact rep.disordered⟩
  rw [rep.recovered, recovered_concat, ver]
  unfold Recovered
  have : ¬ e = .recover c (version h c) := (other _).2
  simp [this]

/-! Rows. -/

/-- The row's words describe its accepted report, if any. -/
structure RowRep (h : List (Event κ)) (ρ : Row κ) (s : RowState) : Prop where
  top : s.report.revision = greatest ((reportsOf ρ h).map (·.revision))
  accepted : s.report.revision ≠ 0 → ∃ before after, Accepted h ρ before s.report after ∧
    (s.conflict = true ↔ ∃ x ∈ reportsOf ρ after, x.revision = s.report.revision ∧
      x.content ≠ s.report.content) ∧
    (s.forward = true ↔ version before ρ.condition < s.report.version) ∧
    (s.current = true ↔ s.report.version = version before ρ.condition ∧
      Recovered before ρ.condition)
  unsettled : s.unsettled = true ↔ Unsettled h ρ

theorem rowRep_nil (ρ : Row κ) : RowRep [] ρ {} :=
  ⟨rfl, fun nonzero => absurd rfl nonzero, by simp [Unsettled]⟩

omit [DecidableEq κ] in
theorem exists_report_concat {ρ : Row κ} {a : List (Event κ)} {e : Event κ}
    {Q : List (Event κ) → Report → Prop} :
    (∃ b' r a', a ++ [e] = b' ++ .report ρ r :: a' ∧ Q b' r) ↔
      (∃ b' r a', a = b' ++ .report ρ r :: a' ∧ Q b' r) ∨ (∃ r, e = .report ρ r ∧ Q a r) := by
  constructor
  · rintro ⟨b', r, a', eq, q⟩
    rcases (split_concat (x := .report ρ r) (P := fun b _ => Q b r)).mp ⟨b', a', eq, q⟩ with
      ⟨b'', a'', eq', q'⟩ | ⟨eq', q'⟩
    · exact .inl ⟨b'', r, a'', eq', q'⟩
    · exact .inr ⟨r, eq'.symm, q'⟩
  · rintro (⟨b', r, a', eq, q⟩ | ⟨r, eq, q⟩)
    · obtain ⟨b'', a'', eq', q'⟩ := (split_concat (l := a) (e := e) (x := .report ρ r)
        (P := fun b _ => Q b r)).mpr (.inl ⟨b', a', eq, q⟩)
      exact ⟨b'', r, a'', eq', q'⟩
    · obtain ⟨b'', a'', eq', q'⟩ := (split_concat (l := a) (e := e) (x := .report ρ r)
        (P := fun b _ => Q b r)).mpr (.inr ⟨eq.symm, q⟩)
      exact ⟨b'', r, a'', eq', q'⟩

/-- The unsettled changes of the history with one more event. -/
theorem unsettled_concat (h : List (Event κ)) (ρ : Row κ) (e : Event κ) :
    Unsettled (h ++ [e]) ρ ↔ (Unsettled h ρ ∧ ¬ ∃ r, e = .report ρ r ∧ Settles h ρ r) ∨
      (∃ w, e = .change ρ.condition w ∧ w ≤ version h ρ.condition) := by
  unfold Unsettled
  constructor
  · rintro ⟨b, w, a, eq, le, none⟩
    rcases (split_concat (l := h) (e := e) (x := .change ρ.condition w)
        (P := fun b a => w ≤ version b ρ.condition ∧ ¬ ∃ b' r a', a = b' ++ .report ρ r :: a' ∧
          Settles (b ++ .change ρ.condition w :: b') ρ r)).mp ⟨b, a, eq, le, none⟩ with
      ⟨b', a', eq', le', none'⟩ | ⟨eq', le', -⟩
    · rw [exists_report_concat] at none'
      refine .inl ⟨⟨b', w, a', eq', le', fun x => none' (.inl x)⟩, ?_⟩
      rintro ⟨r, rfl, st⟩
      exact none' (.inr ⟨r, rfl, by rw [eq'] at st; exact st⟩)
    · exact .inr ⟨w, eq'.symm, le'⟩
  · rintro (⟨⟨b, w, a, eq, le, none⟩, nset⟩ | ⟨w, rfl, le⟩)
    · refine ⟨b, w, a ++ [e], by rw [eq]; simp, le, ?_⟩
      rw [exists_report_concat]
      rintro (x | ⟨r, rfl, st⟩)
      · exact none x
      · exact nset ⟨r, rfl, by rw [eq]; exact st⟩
    · exact ⟨h, w, [], rfl, le, by simp⟩

theorem fresh_iff {h : List (Event κ)} {ρ : Row κ} {s : RowState} (rep : RowRep h ρ s)
    (x : Report) :
    (0 < x.revision ∧ ∀ y ∈ reportsOf ρ h, y.revision < x.revision) ↔
      s.report.revision < x.revision := by
  constructor
  · rintro ⟨pos, below⟩
    rw [rep.top]
    by_cases zero : greatest ((reportsOf ρ h).map (·.revision)) = 0
    · rw [zero]
      exact pos
    · obtain ⟨y, mem, eq⟩ := List.mem_map.mp (greatest_mem zero)
      rw [← eq]
      exact below y mem
  · intro fresh
    refine ⟨?_, fun y mem => ?_⟩
    · simp only [UInt64.lt_iff_toNat_lt] at fresh ⊢
      simp only [UInt64.toNat_zero]
      omega
    · have := le_greatest (List.mem_map_of_mem (f := (·.revision)) mem)
      rw [← rep.top] at this
      exact UInt64.lt_of_le_of_lt this fresh

theorem settles_iff {h : List (Event κ)} {ρ : Row κ} {s : RowState} (rep : RowRep h ρ s)
    {cs : CondState} (crep : CondRep h ρ.condition cs) (x : Report) :
    Settles h ρ x ↔ s.report.revision < x.revision ∧
      (decide (x.version = cs.version) && cs.recovered && !cs.disordered) = true := by
  unfold Settles
  rw [← fresh_iff rep x, crep.version, ← crep.recovered, ← crep.disordered]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨pos, below, v, r, d⟩
    exact ⟨⟨pos, below⟩, ⟨v, r⟩, by simpa using d⟩
  · rintro ⟨⟨pos, below⟩, ⟨v, r⟩, d⟩
    exact ⟨pos, below, v, r, by simp [d]⟩

theorem none_accepted {h : List (Event κ)} {ρ : Row κ} {s : RowState} (rep : RowRep h ρ s)
    (zero : s.report.revision = 0) (before after : List (Event κ)) (r : Report) :
    ¬ Accepted h ρ before r after := by
  rintro ⟨rfl, pos, _⟩
  have := le_greatest (List.mem_map_of_mem (f := (·.revision))
    (mem_reportsOf.mpr (show Event.report ρ r ∈ before ++ .report ρ r :: after by simp)))
  rw [← rep.top, zero] at this
  exact absurd (UInt64.lt_of_lt_of_le pos this) (by simp)

theorem accepted_unique {h : List (Event κ)} {ρ : Row κ} {b b' a a' : List (Event κ)}
    {r r' : Report} (one : Accepted h ρ b r a) (two : Accepted h ρ b' r' a') :
    b = b' ∧ r = r' ∧ a = a' := by
  obtain ⟨eq, _, below, above⟩ := one
  obtain ⟨eq', _, below', above'⟩ := two
  rw [eq'] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨m, hb, rest⟩ | ⟨m, hb, rest⟩
  · cases m with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq, Event.report.injEq,
        true_and] at hb rest
      exact ⟨hb, rest.1.symm, rest.2.symm⟩
    | cons y m =>
      simp only [List.cons_append, List.cons.injEq] at rest
      obtain ⟨rfl, rfl⟩ := rest
      have later := above' r (mem_reportsOf.mpr (by simp))
      have earlier := below r' (mem_reportsOf.mpr (by rw [hb]; simp))
      exact absurd (UInt64.lt_of_lt_of_le earlier later) (UInt64.lt_irrefl _)
  · cases m with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq, Event.report.injEq,
        true_and] at hb rest
      exact ⟨hb.symm, rest.1, rest.2⟩
    | cons y m =>
      simp only [List.cons_append, List.cons.injEq] at rest
      obtain ⟨rfl, rfl⟩ := rest
      have later := above r' (mem_reportsOf.mpr (by simp))
      have earlier := below' r (mem_reportsOf.mpr (by rw [hb]; simp))
      exact absurd (UInt64.lt_of_lt_of_le earlier later) (UInt64.lt_irrefl _)

theorem exists_accepted {h : List (Event κ)} {ρ : Row κ} {b a : List (Event κ)} {r : Report}
    (acc : Accepted h ρ b r a) {P : List (Event κ) → Report → List (Event κ) → Prop} :
    (∃ b' r' a', Accepted h ρ b' r' a' ∧ P b' r' a') ↔ P b r a := by
  constructor
  · rintro ⟨b', r', a', acc', p⟩
    obtain ⟨rfl, rfl, rfl⟩ := accepted_unique acc acc'
    exact p
  · intro p
    exact ⟨b, r, a, acc, p⟩

theorem lt_zero_false (x : UInt64) : ¬ x < 0 := by
  simp [UInt64.lt_iff_toNat_lt]

theorem rowRep_report {h : List (Event κ)} {ρ : Row κ} {s : RowState} (rep : RowRep h ρ s)
    {cs : CondState} (crep : CondRep h ρ.condition cs) (x : Report) :
    RowRep (h ++ [.report ρ x]) ρ (s.step cs x) := by
  have reps : reportsOf ρ (h ++ [.report ρ x]) = reportsOf ρ h ++ [x] := by
    rw [reportsOf_concat]
    simp
  have top : greatest ((reportsOf ρ (h ++ [.report ρ x])).map (·.revision)) =
      if s.report.revision < x.revision then x.revision else s.report.revision := by
    rw [reps, List.map_append, List.map_singleton, greatest_concat, ← rep.top]
  have unset : Unsettled (h ++ [.report ρ x]) ρ ↔ Unsettled h ρ ∧ ¬ Settles h ρ x := by
    rw [unsettled_concat]
    simp
  unfold RowState.step
  by_cases fresh : s.report.revision < x.revision
  · rw [ite_eq_left fresh]
    refine ⟨by rw [top, ite_eq_left fresh], fun _ => ⟨h, [], ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · simp only [UInt64.lt_iff_toNat_lt] at fresh ⊢
      simp only [UInt64.toNat_zero]
      omega
    · intro y mem
      have := le_greatest (List.mem_map_of_mem (f := (·.revision)) mem)
      rw [← rep.top] at this
      exact UInt64.lt_of_le_of_lt this fresh
    · simp [reportsOf]
    · simp [reportsOf]
    · simp [crep.version]
    · simp [crep.version, crep.recovered]
    · rw [unset, settles_iff rep crep, ← rep.unsettled]
      cases s.unsettled <;> cases cs.recovered <;> cases cs.disordered <;>
        by_cases v : x.version = cs.version <;> simp [fresh, v]
  · rw [ite_eq_right fresh]
    have unset' : Unsettled (h ++ [.report ρ x]) ρ ↔ Unsettled h ρ := by
      rw [unset, settles_iff rep crep]
      simp [fresh]
    have below : x.revision ≤ s.report.revision := UInt64.not_lt.mp fresh
    have same_top : s.report.revision = greatest ((reportsOf ρ (h ++ [.report ρ x])).map
        (·.revision)) := by
      rw [top, ite_eq_right fresh]
    split
    · next clash =>
      obtain ⟨eq, nonzero, differ⟩ := clash
      refine ⟨same_top, fun _ => ?_, by rw [unset']; exact rep.unsettled⟩
      obtain ⟨b, a, ⟨eq', pos, lower, upper⟩, _, fwd, cur⟩ := rep.accepted nonzero
      refine ⟨b, a ++ [.report ρ x], ⟨by rw [eq']; simp, pos, lower, ?_⟩, ?_, fwd, cur⟩
      · intro y mem
        rw [reportsOf_concat] at mem
        simp only [↓reduceIte, List.mem_append, List.mem_singleton] at mem
        rcases mem with mem | rfl
        · exact upper y mem
        · exact below
      · simp only [true_iff]
        refine ⟨x, ?_, eq, differ⟩
        rw [reportsOf_concat]
        simp
    · next keep =>
      refine ⟨same_top, fun nonzero => ?_, by rw [unset']; exact rep.unsettled⟩
      obtain ⟨b, a, ⟨eq', pos, lower, upper⟩, conf, fwd, cur⟩ := rep.accepted nonzero
      refine ⟨b, a ++ [.report ρ x], ⟨by rw [eq']; simp, pos, lower, ?_⟩, ?_, fwd, cur⟩
      · intro y mem
        rw [reportsOf_concat] at mem
        simp only [↓reduceIte, List.mem_append, List.mem_singleton] at mem
        rcases mem with mem | rfl
        · exact upper y mem
        · exact below
      · rw [conf, reportsOf_concat]
        simp only [↓reduceIte, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨y, mem, eq, differ⟩
          exact ⟨y, .inl mem, eq, differ⟩
        · rintro ⟨y, mem | rfl, eq, differ⟩
          · exact ⟨y, mem, eq, differ⟩
          · exact absurd ⟨eq, nonzero, differ⟩ keep

theorem rowRep_frame {h : List (Event κ)} {ρ : Row κ} {s : RowState} (rep : RowRep h ρ s)
    {e : Event κ} (other : ∀ x, e ≠ .report ρ x) (t : RowState)
    (same : t.report = s.report ∧ t.conflict = s.conflict ∧ t.forward = s.forward ∧
      t.current = s.current)
    (unset : t.unsettled = true ↔ Unsettled (h ++ [e]) ρ) : RowRep (h ++ [e]) ρ t := by
  obtain ⟨r, c, f, cu⟩ := same
  have reps : reportsOf ρ (h ++ [e]) = reportsOf ρ h := by
    rw [reportsOf_concat]
    cases e with
    | report σ x =>
      have : σ ≠ ρ := fun eq => other x (by rw [eq])
      simp [this]
    | _ => simp
  refine ⟨by rw [reps, r, rep.top], fun nonzero => ?_, unset⟩
  rw [r] at nonzero ⊢
  obtain ⟨b, a, ⟨eq', pos, lower, upper⟩, conf, fwd, cur⟩ := rep.accepted nonzero
  have after : reportsOf ρ (a ++ [e]) = reportsOf ρ a := by
    rw [reportsOf_concat]
    cases e with
    | report σ x =>
      have : σ ≠ ρ := fun eq => other x (by rw [eq])
      simp [this]
    | _ => simp
  refine ⟨b, a ++ [e], ⟨by rw [eq']; simp, pos, lower, ?_⟩, ?_, by rw [f]; exact fwd,
    by rw [cu]; exact cur⟩
  · rw [after]
    exact upper
  · rw [after, c]
    exact conf

theorem rowRep_other {h : List (Event κ)} {ρ : Row κ} {s : RowState} (rep : RowRep h ρ s)
    {e : Event κ} (other : ∀ x, e ≠ .report ρ x)
    (calm : ∀ w, e = .change ρ.condition w → version h ρ.condition < w) :
    RowRep (h ++ [e]) ρ s := by
  refine rowRep_frame rep other s ⟨rfl, rfl, rfl, rfl⟩ ?_
  rw [unsettled_concat, rep.unsettled]
  constructor
  · exact fun x => .inl ⟨x, fun ⟨r, eq, _⟩ => other r eq⟩
  · rintro (⟨x, _⟩ | ⟨w, eq, le⟩)
    · exact x
    · exact absurd le (UInt64.not_le.mpr (calm w eq))

theorem rowRep_disturb {h : List (Event κ)} {ρ : Row κ} {s : RowState} (rep : RowRep h ρ s)
    {w : UInt64} (le : w ≤ version h ρ.condition) :
    RowRep (h ++ [.change ρ.condition w]) ρ s.disturb := by
  refine rowRep_frame rep (by simp) s.disturb ⟨rfl, rfl, rfl, rfl⟩ ?_
  rw [unsettled_concat]
  simp only [RowState.disturb, true_iff]
  exact .inr ⟨w, rfl, le⟩

/-- The decision of `RowState.status` on its atoms: conflict, receipt after the query, counting,
recovery, and the query time before or after the lifetime. -/
def classify (c q k r early late : Bool) (o : Outcome) : Status :=
  if c then .inconsistent
  else if q then .unknown
  else if !k then (if r then .pending else .unknown)
  else if early || late then .unknown
  else
    match o with
    | .positive => .met
    | .negative => .failed
    | .indeterminate => .unknown

/-- The statuses that `classify` gives, by its atoms. -/
def classifyHolds (st : Status) (c q k r early late : Bool) (o : Outcome) : Bool :=
  match st with
  | .inconsistent => c
  | .pending => !c && !q && !k && r
  | .unknown => !c && (q || (!k && !r) || (k && (early || late || o == .indeterminate)))
  | .met => !c && !q && k && !early && !late && o == .positive
  | .failed => !c && !q && k && !early && !late && o == .negative

theorem classify_iff : ∀ (c q k r early late : Bool) (o : Outcome) (st : Status),
    classify c q k r early late o = st ↔ classifyHolds st c q k r early late o = true := by
  intro c q k r early late o st
  cases o <;> cases st <;> revert c q k r early late <;> decide

/-- The checker's status of a row is the specification's, for every status: exact positive and
negative results. -/
theorem status_iff {h : List (Event κ)} {ρ : Row κ} {s : RowState} {cs : CondState}
    (rep : RowRep h ρ s) (crep : CondRep h ρ.condition cs) (t : UInt64) (st : Status) :
    s.status cs t = st ↔ Holds h ρ t st := by
  by_cases dis : (cs.disordered || s.unsettled) = true
  · have d : Disordered h ρ.condition ∨ Unsettled h ρ := by
      rcases Bool.or_eq_true _ _ |>.mp dis with x | x
      · exact .inl (crep.disordered.mp x)
      · exact .inr (rep.unsettled.mp x)
    have status : s.status cs t = .inconsistent := by simp [RowState.status, dis]
    rw [status]
    rcases d with d | d <;>
      cases st <;> simp [Holds, Met, Failed, Pending, Unknown, Inconsistent, d]
  have d : ¬ Disordered h ρ.condition := fun x => dis (by simp [crep.disordered.mpr x])
  have u : ¬ Unsettled h ρ := fun x => dis (by simp [rep.unsettled.mpr x])
  by_cases zero : s.report.revision = 0
  · have none := none_accepted rep zero
    have no : ∀ {P : List (Event κ) → Report → List (Event κ) → Prop},
        ¬ ∃ b r a, Accepted h ρ b r a ∧ P b r a := fun ⟨b, r, a, acc, _⟩ => none b a r acc
    have status : s.status cs t = .pending := by simp [RowState.status, zero, dis]
    rw [status]
    cases st <;> simp only [Holds, Met, Failed, Pending, Unknown, Inconsistent, reduceCtorEq,
      true_iff, no, d, u, not_false_eq_true, true_and, false_or, and_false]
    exact .inl fun b r a => none b a r
  · obtain ⟨b, a, acc, conf, fwd, cur⟩ := rep.accepted zero
    have conflicting : Conflicting ρ b s.report a ↔
        (s.conflict || s.forward || decide (s.report.stop < s.report.start)) = true := by
      simp only [Conflicting, Bool.or_eq_true, decide_eq_true_eq, conf, fwd]
      constructor
      · rintro (x | x | x) <;> simp [x]
      · rintro ((x | x) | x) <;> simp [x]
    have counts : Counts h ρ b s.report ↔
        (s.current && decide (s.report.version = cs.version)) = true := by
      simp only [Counts, Bool.and_eq_true, cur, decide_eq_true_eq, crep.version]
      constructor
      · rintro ⟨x, y, z⟩
        exact ⟨⟨x, y⟩, z.symm⟩
      · rintro ⟨⟨x, y⟩, z⟩
        exact ⟨x, y, z.symm⟩
    have status : s.status cs t = classify
        (s.conflict || s.forward || decide (s.report.stop < s.report.start))
        (decide (t < s.report.received)) (s.current && decide (s.report.version = cs.version))
        cs.recovered (decide (t < s.report.start)) (decide (s.report.stop < t))
        s.report.outcome := by
      unfold RowState.status classify
      rw [ite_eq_right dis, ite_eq_right zero]
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      rfl
    have recovered := crep.recovered
    have none : ¬ ∀ b' r' a', ¬ Accepted h ρ b' r' a' := fun all => all b s.report a acc
    rw [status, classify_iff]
    have q : t < s.report.received ↔ decide (t < s.report.received) = true := by simp
    have q' : s.report.received ≤ t ↔ decide (t < s.report.received) = false := by
      simp [UInt64.not_lt]
    have e : t < s.report.start ↔ decide (t < s.report.start) = true := by simp
    have e' : s.report.start ≤ t ↔ decide (t < s.report.start) = false := by
      simp [UInt64.not_lt]
    have l : s.report.stop < t ↔ decide (s.report.stop < t) = true := by simp
    have l' : t ≤ s.report.stop ↔ decide (s.report.stop < t) = false := by
      simp [UInt64.not_lt]
    generalize (s.conflict || s.forward || decide (s.report.stop < s.report.start)) = c
      at conflicting ⊢
    generalize (s.current && decide (s.report.version = cs.version)) = k at counts ⊢
    generalize cs.recovered = r at recovered ⊢
    generalize decide (t < s.report.received) = qb at q q' ⊢
    generalize decide (t < s.report.start) = eb at e e' ⊢
    generalize decide (s.report.stop < t) = lb at l l' ⊢
    cases st <;> simp only [Holds, Met, Failed, Pending, Unknown, Inconsistent, d, u,
      not_false_eq_true, true_and, exists_accepted acc, none, false_or, conflicting, counts,
      ← recovered, q, q', e, e', l, l'] <;> generalize s.report.outcome = o <;>
      clear conflicting counts recovered q q' e e' l l' conf fwd cur none acc <;>
      cases o <;> cases c <;> cases k <;> cases r <;> cases qb <;> cases eb <;> cases lb <;>
      decide

/-! Notices of 3-3-1. -/

theorem noticeSteps_concat (n : Notice κ) (h : List (Event κ)) (e : Event κ) :
    noticeSteps n (h ++ [e]) = noticeSteps n h ++ match e with
      | .notice m x => if m = n then [x] else []
      | _ => [] := by
  simp only [noticeSteps, List.filterMap_append]
  congr 1
  cases e with
  | notice m x => by_cases same : m = n <;> simp [same]
  | _ => rfl

structure NoticeRep (h : List (Event κ)) (n : Notice κ) (s : NoticeState) : Prop where
  received : s.received = true ↔ .received ∈ noticeSteps n h
  copied : s.copied = true ↔ List.Sublist [.received, .copied] (noticeSteps n h)
  confirmed : s.confirmed = true ↔ List.Sublist [.received, .confirmed] (noticeSteps n h)
  relayed : s.relayed = true ↔ List.Sublist [.received, .relayed] (noticeSteps n h)
  unreachable : s.unreachable = true ↔ List.Sublist [.received, .unreachable] (noticeSteps n h)
  notam : s.notam = true ↔ List.Sublist [.received, .unreachable, .notam] (noticeSteps n h)

theorem noticeRep_nil (n : Notice κ) : NoticeRep [] n {} := by
  constructor <;> simp [noticeSteps]

theorem noticeRep_step {h : List (Event κ)} {n : Notice κ} {s : NoticeState}
    (rep : NoticeRep h n s) (x : NoticeStep) :
    NoticeRep (h ++ [.notice n x]) n (s.step x) := by
  have steps : noticeSteps n (h ++ [.notice n x]) = noticeSteps n h ++ [x] := by
    rw [noticeSteps_concat]
    simp
  rcases rep with ⟨r1, r2, r3, r4, r5, r6⟩
  cases x <;> constructor <;>
    simp [NoticeState.step, steps, Issued.sublist_two, Issued.sublist_three, r1, r2, r3, r4, r5,
      r6]

theorem noticeRep_other {h : List (Event κ)} {n : Notice κ} {s : NoticeState}
    (rep : NoticeRep h n s) {e : Event κ} (other : ∀ x, e ≠ .notice n x) :
    NoticeRep (h ++ [e]) n s := by
  have steps : noticeSteps n (h ++ [e]) = noticeSteps n h := by
    rw [noticeSteps_concat]
    cases e with
    | notice m x =>
      have : m ≠ n := fun eq => other x (by rw [eq])
      simp [this]
    | _ => simp
  rcases rep with ⟨r1, r2, r3, r4, r5, r6⟩
  exact ⟨steps ▸ r1, steps ▸ r2, steps ▸ r3, steps ▸ r4, steps ▸ r5, steps ▸ r6⟩

/-- Each outstanding step of 3-3-1 is the specification's duty. -/
theorem dues_iff {h : List (Event κ)} {n : Notice κ} {s : NoticeState} (rep : NoticeRep h n s) :
    ((s.dues n).copy = true ↔ CopyDue h n) ∧ ((s.dues n).confirm = true ↔ ConfirmDue h n) ∧
      ((s.dues n).relay = true ↔ RelayDue h n) ∧ ((s.dues n).notam = true ↔ NotamDue h n) := by
  rcases rep with ⟨r1, r2, r3, r4, r5, r6⟩
  simp only [NoticeState.dues, CopyDue, ConfirmDue, RelayDue, NotamDue, Received, ← r1, ← r2,
    ← r3, ← r4, ← r5, ← r6, Bool.and_eq_true, Bool.not_eq_true']
  cases s.received <;> cases s.copied <;> cases s.confirmed <;> cases s.relayed <;>
    cases s.unreachable <;> cases s.notam <;> cases n.authoritative <;> cases n.military <;>
    simp

/-! Advisories of 3-3-3. -/

theorem advisorySteps_concat (a : Advisory κ) (h : List (Event κ)) (e : Event κ) :
    advisorySteps a (h ++ [e]) = advisorySteps a h ++ match e with
      | .advisory b x => if b = a then [x] else []
      | _ => [] := by
  simp only [advisorySteps, List.filterMap_append]
  congr 1
  cases e with
  | advisory b x => by_cases same : b = a <;> simp [same]
  | _ => rfl

theorem issuedAt_step {h : List (Event κ)} {a : Advisory κ} {y : AdvisoryStep} {x : UInt64} :
    IssuedAt (h ++ [.advisory a y]) a x ↔
      IssuedAt h a x ∨ (.opened ∈ advisorySteps a h ∧ .issued x = y) := by
  have steps : advisorySteps a (h ++ [.advisory a y]) = advisorySteps a h ++ [y] := by
    rw [advisorySteps_concat]
    simp
  unfold IssuedAt
  rw [steps, Issued.sublist_two]

structure AdvisoryRep (h : List (Event κ)) (a : Advisory κ) (s : AdvisoryState) : Prop where
  opened : s.opened = true ↔ .opened ∈ advisorySteps a h
  issued : s.issued = true ↔ ∃ x, IssuedAt h a x
  earliest : s.issued = true → IssuedAt h a s.earliest ∧ ∀ x, IssuedAt h a x → s.earliest ≤ x

theorem advisoryRep_nil (a : Advisory κ) : AdvisoryRep [] a {} :=
  ⟨by simp [advisorySteps], by simp [IssuedAt, advisorySteps], fun no => by cases no⟩

theorem advisoryRep_step {h : List (Event κ)} {a : Advisory κ} {s : AdvisoryState}
    (rep : AdvisoryRep h a s) (y : AdvisoryStep) :
    AdvisoryRep (h ++ [.advisory a y]) a (s.step y) := by
  have steps : advisorySteps a (h ++ [.advisory a y]) = advisorySteps a h ++ [y] := by
    rw [advisorySteps_concat]
    simp
  obtain ⟨r1, r2, r3⟩ := rep
  cases y with
  | opened =>
    have same : ∀ x, IssuedAt (h ++ [.advisory a .opened]) a x ↔ IssuedAt h a x := by
      intro x
      rw [issuedAt_step]
      simp
    refine ⟨by simp [AdvisoryState.step, steps], ?_, ?_⟩
    · simp only [AdvisoryState.step, same]
      exact r2
    · simp only [AdvisoryState.step, same]
      exact r3
  | issued z =>
    by_cases op : s.opened = true
    · have m := r1.mp op
      have at_ : ∀ x, IssuedAt (h ++ [.advisory a (.issued z)]) a x ↔ IssuedAt h a x ∨ x = z := by
        intro x
        rw [issuedAt_step]
        simp [m]
      simp only [AdvisoryState.step, op, ↓reduceIte]
      refine ⟨by rw [steps]; simp [m], by simpa using ⟨z, (at_ z).mpr (.inr rfl)⟩, ?_⟩
      intro _
      simp only [at_]
      by_cases keep : (s.issued && decide (s.earliest ≤ z)) = true
      · rw [ite_eq_left keep]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at keep
        refine ⟨.inl (r3 keep.1).1, ?_⟩
        rintro x (at_x | rfl)
        · exact (r3 keep.1).2 x at_x
        · exact keep.2
      · rw [ite_eq_right keep]
        refine ⟨.inr rfl, ?_⟩
        rintro x (at_x | rfl)
        · have iss := r2.mpr ⟨x, at_x⟩
          have lt : z < s.earliest := UInt64.not_le.mp fun le => keep (by simp [iss, le])
          exact UInt64.le_of_lt (UInt64.lt_of_lt_of_le lt ((r3 iss).2 x at_x))
        · exact UInt64.le_refl _
    · have m : AdvisoryStep.opened ∉ advisorySteps a h := fun m => op (r1.mpr m)
      have same : ∀ x, IssuedAt (h ++ [.advisory a (.issued z)]) a x ↔ IssuedAt h a x := by
        intro x
        rw [issuedAt_step]
        simp [m]
      simp only [AdvisoryState.step, op, ↓reduceIte, Bool.false_eq_true]
      refine ⟨by rw [steps]; simp [r1], ?_, ?_⟩
      · simp only [same]
        exact r2
      · simp only [same]
        exact r3

theorem advisoryRep_other {h : List (Event κ)} {a : Advisory κ} {s : AdvisoryState}
    (rep : AdvisoryRep h a s) {e : Event κ} (other : ∀ x, e ≠ .advisory a x) :
    AdvisoryRep (h ++ [e]) a s := by
  have steps : advisorySteps a (h ++ [e]) = advisorySteps a h := by
    rw [advisorySteps_concat]
    cases e with
    | advisory b x =>
      have : b ≠ a := fun eq => other x (by rw [eq])
      simp [this]
    | _ => simp
  obtain ⟨r1, r2, r3⟩ := rep
  have same : ∀ x, IssuedAt (h ++ [e]) a x ↔ IssuedAt h a x := by
    intro x
    unfold IssuedAt
    rw [steps]
  refine ⟨steps ▸ r1, ?_, ?_⟩
  · simp only [same]
    exact r2
  · simp only [same]
    exact r3

/-- The checker's advisory status is the specification's, for every status. -/
theorem advisory_iff {h : List (Event κ)} {a : Advisory κ} {s : AdvisoryState}
    (rep : AdvisoryRep h a s) (t : UInt64) (st : AdvisoryStatus) :
    s.status a.deadline t = st ↔ AdvisoryHolds h a t st := by
  obtain ⟨r1, r2, r3⟩ := rep
  have before : (∃ x, IssuedAt h a x ∧ x ≤ t) ↔ (s.issued && decide (s.earliest ≤ t)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x, at_, le⟩
      have iss := r2.mpr ⟨x, at_⟩
      exact ⟨iss, UInt64.le_trans ((r3 iss).2 x at_) le⟩
    · rintro ⟨iss, le⟩
      exact ⟨s.earliest, (r3 iss).1, le⟩
  unfold AdvisoryState.status
  by_cases ho : s.opened = true
  · have yes := r1.mp ho
    rw [ite_eq_right (by simp [ho])]
    by_cases A : (s.issued && decide (s.earliest ≤ t)) = true
    · rw [ite_eq_left A]
      have iss : s.issued = true := by simp only [Bool.and_eq_true] at A; exact A.1
      have et : s.earliest ≤ t := by simp only [Bool.and_eq_true, decide_eq_true_eq] at A; exact A.2
      have b := eq_true (before.mpr A)
      have n : (∀ x, IssuedAt h a x → t < x) = False :=
        eq_false fun all => UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le (all _ (r3 iss).1) et)
      have ti : (∃ x, IssuedAt h a x ∧ x ≤ t ∧ x ≤ a.deadline) = (s.earliest ≤ a.deadline) := by
        apply propext
        constructor
        · rintro ⟨x, at_, _, le⟩
          exact UInt64.le_trans ((r3 iss).2 x at_) le
        · intro le
          exact ⟨s.earliest, (r3 iss).1, et, le⟩
      have la : (∀ x, IssuedAt h a x → x ≤ t → a.deadline < x) = (a.deadline < s.earliest) := by
        apply propext
        constructor
        · intro all
          exact all _ (r3 iss).1 et
        · intro lt x at_ _
          exact UInt64.lt_of_lt_of_le lt ((r3 iss).2 x at_)
      by_cases ed : s.earliest ≤ a.deadline
      · rw [ite_eq_left ed]
        cases st <;> simp only [AdvisoryHolds, yes, b, n, ti, la, ed, UInt64.not_lt.mpr ed,
          reduceCtorEq, not_true_eq_false, and_false, false_and, and_true]
      · rw [ite_eq_right ed]
        have lt := UInt64.not_le.mp ed
        cases st <;> simp only [AdvisoryHolds, yes, b, n, ti, la, ed, lt, reduceCtorEq,
          not_true_eq_false, and_false, false_and, and_true]
    · rw [ite_eq_right A]
      have n := eq_true fun x (at_ : IssuedAt h a x) =>
        UInt64.not_le.mp fun le => A (before.mp ⟨x, at_, le⟩)
      have b : (∃ x, IssuedAt h a x ∧ x ≤ t) = False := eq_false fun e => A (before.mp e)
      have b' : (∃ x, IssuedAt h a x ∧ x ≤ t ∧ x ≤ a.deadline) = False :=
        eq_false fun ⟨x, at_, le, _⟩ => A (before.mp ⟨x, at_, le⟩)
      by_cases td : t ≤ a.deadline
      · rw [ite_eq_left td]
        cases st <;> simp only [AdvisoryHolds, yes, n, b, b', td, UInt64.not_lt.mpr td,
          reduceCtorEq, not_true_eq_false, and_false, false_and, and_true]
      · rw [ite_eq_right td]
        have lt := UInt64.not_le.mp td
        cases st <;> simp only [AdvisoryHolds, yes, n, b, b', td, lt, reduceCtorEq,
          not_true_eq_false, and_false, false_and, and_true]
  · have no : AdvisoryStep.opened ∉ advisorySteps a h := fun m => ho (r1.mpr m)
    rw [ite_eq_left (by simpa using ho)]
    cases st <;> simp [AdvisoryHolds, no]

/-! Pilot requests of 3-3-2. -/

theorem pilotSteps_concat (p : Request κ) (h : List (Event κ)) (e : Event κ) :
    pilotSteps p (h ++ [e]) = pilotSteps p h ++ match e with
      | .pilot q x => if q = p then [x] else []
      | _ => [] := by
  simp only [pilotSteps, List.filterMap_append]
  congr 1
  cases e with
  | pilot q x => by_cases same : q = p <;> simp [same]
  | _ => rfl

theorem chainAt_get (k : Nat) (lt : k < 7) : chain[k]? = some (chainAt (UInt64.ofNat k)) := by
  have all : ∀ j : Fin 7, chain[j.val]? = some (chainAt (UInt64.ofNat j.val)) := by decide
  exact all ⟨k, lt⟩

theorem reached_concat (k : Nat) (lt : k < 7) (l : List PilotStep) (e : PilotStep) :
    Reached (k + 1) (l ++ [e]) ↔
      Reached (k + 1) l ∨ (Reached k l ∧ chainAt (UInt64.ofNat k) = e) := by
  have take : chain.take (k + 1) = chain.take k ++ [chainAt (UInt64.ofNat k)] := by
    rw [List.take_add_one, chainAt_get k lt]
    rfl
  unfold Reached
  rw [take, Issued.sublist_concat_iff]

/-- The steps of the request's current exchange, and whether the pilot has requested. -/
def exchange (p : Request κ) (h : List (Event κ)) : List PilotStep × Bool :=
  h.foldl (fun acc e => match e with
    | .change c _ => if c = p.condition then ((if acc.2 then [.requested] else []), acc.2)
      else acc
    | .pilot q x => if q = p then (acc.1 ++ [x], acc.2 || decide (x = .requested)) else acc
    | _ => acc) ([], false)

theorem exchange_concat (p : Request κ) (h : List (Event κ)) (e : Event κ) :
    exchange p (h ++ [e]) = match e with
      | .change c _ => if c = p.condition then
          ((if (exchange p h).2 then [.requested] else []), (exchange p h).2) else exchange p h
      | .pilot q x => if q = p then
          ((exchange p h).1 ++ [x], (exchange p h).2 || decide (x = .requested))
          else exchange p h
      | _ => exchange p h := by
  simp only [exchange, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e <;> rfl

theorem exchange_requested (p : Request κ) (h : List (Event κ)) :
    (exchange p h).2 = true ↔ PilotStep.requested ∈ pilotSteps p h := by
  induction h using concat_induction with
  | nil => simp [exchange, pilotSteps]
  | concat h e ih =>
    rw [exchange_concat, pilotSteps_concat]
    cases e with
    | change c w => by_cases same : c = p.condition <;> simp [same, ih]
    | pilot q x =>
      by_cases same : q = p
      · subst same
        simp only [↓reduceIte, Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_append,
          List.mem_singleton]
        exact or_congr_right ⟨Eq.symm, Eq.symm⟩
      · simp [same, ih]
    | _ => simp [ih]

theorem current_change (h : List (Event κ)) (p : Request κ) (w : UInt64)
    (P : List PilotStep → Prop) :
    Current (h ++ [.change p.condition w]) p P ↔
      P (if PilotStep.requested ∈ pilotSteps p h then [.requested] else []) := by
  unfold Current
  constructor
  · rintro (⟨b, w', a, eq, none, q⟩ | ⟨none, _⟩)
    · obtain rfl | ⟨a', y, rfl⟩ : a = [] ∨ ∃ a' y, a = a' ++ [y] := by
        simpa [List.concat_eq_append] using List.eq_nil_or_concat a
      · obtain ⟨rfl, -⟩ := List.append_singleton_inj.mp eq
        simpa [pilotSteps] using q
      · rw [← List.cons_append, ← List.append_assoc] at eq
        obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp eq
        exact absurd (show ChangeOf p.condition (.change p.condition w) from rfl)
          (none _ (by simp))
    · exact absurd (show ChangeOf p.condition (.change p.condition w) from rfl)
        (none _ (by simp))
  · intro q
    exact .inl ⟨h, w, [], by simp, by simp, by simpa [pilotSteps] using q⟩

theorem current_other (h : List (Event κ)) (p : Request κ) {e : Event κ}
    (n : ¬ ChangeOf p.condition e) (P : List PilotStep → Prop) :
    Current (h ++ [e]) p P ↔ Current h p fun s => P (s ++ pilotSteps p [e]) := by
  have steps : ∀ x : List (Event κ), pilotSteps p (x ++ [e]) = pilotSteps p x ++ pilotSteps p [e] :=
    fun x => by simp [pilotSteps, List.filterMap_append]
  unfold Current
  constructor
  · rintro (⟨b, w, a, eq, none, q⟩ | ⟨none, q⟩)
    · obtain rfl | ⟨a', y, rfl⟩ : a = [] ∨ ∃ a' y, a = a' ++ [y] := by
        simpa [List.concat_eq_append] using List.eq_nil_or_concat a
      · obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp eq
        exact absurd rfl n
      · rw [← List.cons_append, ← List.append_assoc] at eq
        obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
        refine .inl ⟨b, w, a', rfl, fun x m => none x (by simp [m]), ?_⟩
        rw [steps, ← List.append_assoc] at q
        exact q
    · refine .inr ⟨fun x m => none x (by simp [m]), ?_⟩
      rw [steps] at q
      exact q
  · rintro (⟨b, w, a, rfl, none, q⟩ | ⟨none, q⟩)
    · refine .inl ⟨b, w, a ++ [e], by simp, fun x m => ?_, ?_⟩
      · rcases List.mem_append.mp m with m | m
        · exact none x m
        · rw [List.mem_singleton.mp m]
          exact n
      · rw [steps, ← List.append_assoc]
        exact q
    · refine .inr ⟨fun x m => ?_, by rw [steps]; exact q⟩
      rcases List.mem_append.mp m with m | m
      · exact none x m
      · rw [List.mem_singleton.mp m]
        exact n

/-- The specification's exchange is the computed one. -/
theorem current_iff_exchange (h : List (Event κ)) (p : Request κ) (P : List PilotStep → Prop) :
    Current h p P ↔ P (exchange p h).1 := by
  induction h using concat_induction generalizing P with
  | nil => simp [Current, exchange, pilotSteps]
  | concat h e ih =>
    by_cases ch : ChangeOf p.condition e
    · cases e with
      | change c w =>
        cases ch
        rw [current_change, exchange_concat]
        simp only [↓reduceIte]
        by_cases r : (exchange p h).2 = true
        · have m := (exchange_requested p h).mp r
          simp [r, m]
        · have m : PilotStep.requested ∉ pilotSteps p h :=
            fun x => r ((exchange_requested p h).mpr x)
          simp [r, m]
      | _ => cases ch
    · rw [current_other h p ch, ih, exchange_concat]
      cases e with
      | change c w =>
        have : c ≠ p.condition := ch
        simp [this, pilotSteps]
      | pilot q x =>
        by_cases same : q = p
        · simp [same, pilotSteps]
        · simp [same, pilotSteps]
      | _ => simp [pilotSteps]

theorem improper_concat (h : List (Event κ)) (p : Request κ) (e : Event κ) :
    Improper (h ++ [e]) p ↔ Improper h p ∨ (e = .pilot p .advised ∧ ¬ MayAdvise h p) := by
  unfold Improper
  rw [split_concat (P := fun b _ => ¬ MayAdvise b p)]
  constructor
  · rintro (found | ⟨eq, not⟩)
    · exact .inl found
    · exact .inr ⟨eq.symm, not⟩
  · rintro (found | ⟨eq, not⟩)
    · exact .inl found
    · exact .inr ⟨eq.symm, not⟩

theorem ownRisk_concat (h : List (Event κ)) (p : Request κ) (e : Event κ) :
    OwnRisk (h ++ [e]) p ↔ OwnRisk h p ∨ (e = .pilot p .advised ∧ MayAdvise h p) := by
  unfold OwnRisk
  rw [split_concat (P := fun b _ => MayAdvise b p)]
  constructor
  · rintro (found | ⟨eq, yes⟩)
    · exact .inl found
    · exact .inr ⟨eq.symm, yes⟩
  · rintro (found | ⟨eq, yes⟩)
    · exact .inl found
    · exact .inr ⟨eq.symm, yes⟩

structure PilotRep (h : List (Event κ)) (p : Request κ) (s : PilotState) : Prop where
  bound : s.stage.toNat ≤ 7
  reached : ∀ k ≤ 7, Reached k (exchange p h).1 ↔ k ≤ s.stage.toNat
  requested : s.requested = (exchange p h).2
  improper : s.improper = true ↔ Improper h p
  ownRisk : s.ownRisk = true ↔ OwnRisk h p

theorem pilotRep_nil (p : Request κ) : PilotRep [] p {} := by
  refine ⟨by decide, fun k _ => ?_, rfl, by simp [Improper], by simp [OwnRisk]⟩
  cases k with
  | zero => simp [Reached]
  | succ j => simp [Reached, exchange, chain]

theorem pilot_mayAdvise {h : List (Event κ)} {p : Request κ} {s : PilotState} {c : CondState}
    (rep : PilotRep h p s) (crep : CondRep h p.condition c) :
    s.mayAdvise c = true ↔ MayAdvise h p := by
  unfold MayAdvise PilotState.mayAdvise
  rw [current_iff_exchange, rep.reached 6 (by have := rep.bound; omega), ← crep.disordered]
  simp [UInt64.le_iff_toNat_le]

theorem reached_carried (k : Nat) (r : Bool) :
    Reached k (if r then [.requested] else []) ↔ k ≤ (if r then 1 else 0) := by
  cases r
  · cases k with
    | zero => simp [Reached]
    | succ j => simp [Reached, chain]
  · cases k with
    | zero => simp [Reached]
    | succ j =>
      cases j with
      | zero => simp [Reached, chain]
      | succ i => simp [Reached, chain]

theorem pilotRep_step {h : List (Event κ)} {p : Request κ} {s : PilotState} {c : CondState}
    (rep : PilotRep h p s) (crep : CondRep h p.condition c) (x : PilotStep) :
    PilotRep (h ++ [.pilot p x]) p (s.step c x) := by
  have ex : exchange p (h ++ [.pilot p x]) =
      ((exchange p h).1 ++ [x], (exchange p h).2 || decide (x = .requested)) := by
    rw [exchange_concat]
    simp
  have bound := rep.bound
  have stage : (s.step c x).stage.toNat =
      if s.stage.toNat < 7 ∧ x = chainAt s.stage then s.stage.toNat + 1 else s.stage.toNat := by
    simp only [PilotState.step, UInt64.lt_iff_toNat_lt]
    split
    · next cond =>
      rw [ite_eq_left (by simpa using cond)]
      have : s.stage.toNat + 1 < 2 ^ 64 := by omega
      simp [UInt64.toNat_add, Nat.mod_eq_of_lt this]
    · next cond =>
      rw [ite_eq_right (by simpa using cond)]
  have may := pilot_mayAdvise rep crep
  refine ⟨?_, fun k le => ?_, ?_, ?_, ?_⟩
  · rw [stage]
    split <;> omega
  · rw [ex]
    cases k with
    | zero => simp [Reached]
    | succ j =>
      rw [reached_concat j (by omega), rep.reached (j + 1) le, rep.reached j (by omega), stage]
      have back : UInt64.ofNat s.stage.toNat = s.stage := by simp
      by_cases eq : j = s.stage.toNat
      · subst eq
        rw [back]
        by_cases hx : x = chainAt s.stage
        · simp [hx, show s.stage.toNat < 7 by omega]
        · simp [hx, Ne.symm hx]
      · by_cases cond : s.stage.toNat < 7 ∧ x = chainAt s.stage
        · rw [ite_eq_left cond]
          constructor
          · rintro (le | ⟨le, _⟩) <;> omega
          · intro le
            exact .inl (by omega)
        · rw [ite_eq_right cond]
          constructor
          · rintro (le | ⟨le, _⟩) <;> omega
          · intro le
            exact .inl le
  · rw [ex, ← rep.requested]
    rfl
  · rw [improper_concat, ← rep.improper, ← may]
    simp only [PilotState.step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Event.pilot.injEq, true_and, Bool.not_eq_true]
  · rw [ownRisk_concat, ← rep.ownRisk, ← may]
    simp only [PilotState.step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Event.pilot.injEq, true_and]

theorem pilotRep_restart {h : List (Event κ)} {p : Request κ} {s : PilotState}
    (rep : PilotRep h p s) (w : UInt64) :
    PilotRep (h ++ [.change p.condition w]) p s.restart := by
  have ex : exchange p (h ++ [.change p.condition w]) =
      ((if (exchange p h).2 then [.requested] else []), (exchange p h).2) := by
    rw [exchange_concat]
    simp
  refine ⟨?_, fun k le => ?_, ?_, ?_, ?_⟩
  · simp only [PilotState.restart]
    split <;> simp
  · rw [ex, reached_carried, ← rep.requested]
    simp only [PilotState.restart]
    split <;> simp
  · rw [ex]
    exact rep.requested
  · rw [improper_concat, ← rep.improper]
    simp [PilotState.restart]
  · rw [ownRisk_concat, ← rep.ownRisk]
    simp [PilotState.restart]

theorem pilotRep_other {h : List (Event κ)} {p : Request κ} {s : PilotState}
    (rep : PilotRep h p s) {e : Event κ} (other : ∀ x, e ≠ .pilot p x)
    (nc : ¬ ChangeOf p.condition e) : PilotRep (h ++ [e]) p s := by
  have ex : exchange p (h ++ [e]) = exchange p h := by
    rw [exchange_concat]
    cases e with
    | change c w =>
      have : c ≠ p.condition := nc
      simp [this]
    | pilot q x =>
      have : q ≠ p := fun eq => other x (by rw [eq])
      simp [this]
    | _ => rfl
  refine ⟨rep.bound, fun k le => ex ▸ rep.reached k le, ex ▸ rep.requested, ?_, ?_⟩
  · rw [improper_concat, ← rep.improper]
    simp [other]
  · rw [ownRisk_concat, ← rep.ownRisk]
    simp [other]

/-- The duties and the permissions of 3-3-2 are the specification's. -/
theorem pilot_iff {h : List (Event κ)} {p : Request κ} {s : PilotState} {c : CondState}
    (rep : PilotRep h p s) (crep : CondRep h p.condition c) :
    (s.informDue = true ↔ InformDue h p) ∧ (s.denyDue = true ↔ DenyDue h p) ∧
      (s.mayAdvise c = true ↔ MayAdvise h p) ∧ (s.improper = true ↔ Improper h p) ∧
      (s.ownRisk = true ↔ OwnRisk h p) := by
  have bound := rep.bound
  refine ⟨?_, ?_, pilot_mayAdvise rep crep, rep.improper, rep.ownRisk⟩
  · unfold InformDue
    rw [current_iff_exchange]
    simp only [PilotState.informDue, rep.reached 1 (by omega), rep.reached 2 (by omega),
      decide_eq_true_eq, ← UInt64.toNat_inj]
    simp only [UInt64.reduceToNat]
    omega
  · unfold DenyDue
    rw [current_iff_exchange]
    simp only [PilotState.denyDue, rep.reached 3 (by omega), rep.reached 4 (by omega),
      decide_eq_true_eq, ← UInt64.toNat_inj]
    simp only [UInt64.reduceToNat]
    omega

/-! The joint book. -/

omit [DecidableEq κ] in
theorem queries_concat (h : List (Event κ)) (e : Event κ) :
    queries (h ++ [e]) = queries h + match e with
      | .query _ _ => 1
      | _ => 0 := by
  simp only [queries, List.filter_append, List.length_append]
  cases e <;> rfl

structure Represents (h : List (Event κ)) (b : Book κ) : Prop where
  conditions : ∀ c, CondRep h c (b.conditions c)
  rows : ∀ ρ, RowRep h ρ (b.rows ρ)
  notices : ∀ n, NoticeRep h n (b.notices n)
  advisories : ∀ a, AdvisoryRep h a (b.advisories a)
  pilots : ∀ p, PilotRep h p (b.pilots p)
  answers : b.answers.length = queries h

theorem represents_nil : Represents ([] : List (Event κ)) Book.empty :=
  ⟨condRep_nil, rowRep_nil, noticeRep_nil, advisoryRep_nil, pilotRep_nil, rfl⟩

theorem represents_step {h : List (Event κ)} {b : Book κ} (rep : Represents h b) (e : Event κ) :
    Represents (h ++ [e]) (b.step e) := by
  obtain ⟨cs, rs, ns, as, ps, ans⟩ := rep
  cases e with
  | change c v =>
    refine ⟨fun d => ?_, fun σ => ?_,
      fun n => noticeRep_other (ns n) (by simp), fun a => advisoryRep_other (as a) (by simp),
      fun q => ?_, by simp [Book.step, queries_concat, ans]⟩
    · simp only [Book.step]
      split
      · next same =>
        subst same
        exact condRep_change (cs d) v
      · next other =>
        exact condRep_other (cs d) fun w => ⟨by simp [Ne.symm other], by simp⟩
    · simp only [Book.step]
      split
      · next disorder =>
        obtain ⟨same, up⟩ := disorder
        subst same
        rw [(cs σ.condition).version] at up
        exact rowRep_disturb (rs σ) (UInt64.not_lt.mp up)
      · next calm =>
        refine rowRep_other (rs σ) (by simp) fun w eq => ?_
        cases eq
        rw [← (cs σ.condition).version]
        exact Classical.byContradiction fun n => calm ⟨rfl, n⟩
    · simp only [Book.step]
      split
      · next same =>
        subst same
        exact pilotRep_restart (ps q) v
      · next other =>
        exact pilotRep_other (ps q) (by simp) fun x => other (Eq.symm x)
  | recover c v =>
    refine ⟨fun d => ?_, fun σ => rowRep_other (rs σ) (by simp) (by simp),
      fun n => noticeRep_other (ns n) (by simp), fun a => advisoryRep_other (as a) (by simp),
      fun p => pilotRep_other (ps p) (by simp) (by simp [ChangeOf]),
      by simp [Book.step, queries_concat, ans]⟩
    simp only [Book.step]
    split
    · next same =>
      subst same
      exact condRep_recover (cs d) v
    · next other =>
      exact condRep_other (cs d) fun w => ⟨by simp, by simp [Ne.symm other]⟩
  | report ρ r =>
    refine ⟨fun d => condRep_other (cs d) (by simp), fun σ => ?_,
      fun n => noticeRep_other (ns n) (by simp), fun a => advisoryRep_other (as a) (by simp),
      fun p => pilotRep_other (ps p) (by simp) (by simp [ChangeOf]),
      by simp [Book.step, queries_concat, ans]⟩
    simp only [Book.step]
    split
    · next same =>
      subst same
      exact rowRep_report (rs σ) (cs σ.condition) r
    · next other =>
      exact rowRep_other (rs σ) (fun x => by simp [Ne.symm other]) (by simp)
  | query ρ t =>
    exact ⟨fun d => condRep_other (cs d) (by simp),
      fun σ => rowRep_other (rs σ) (by simp) (by simp),
      fun n => noticeRep_other (ns n) (by simp), fun a => advisoryRep_other (as a) (by simp),
      fun p => pilotRep_other (ps p) (by simp) (by simp [ChangeOf]),
      by simp [Book.step, queries_concat, ans]⟩
  | notice n x =>
    refine ⟨fun d => condRep_other (cs d) (by simp),
      fun σ => rowRep_other (rs σ) (by simp) (by simp),
      fun m => ?_, fun a => advisoryRep_other (as a) (by simp),
      fun p => pilotRep_other (ps p) (by simp) (by simp [ChangeOf]),
      by simp [Book.step, queries_concat, ans]⟩
    simp only [Book.step]
    split
    · next same =>
      subst same
      exact noticeRep_step (ns m) x
    · next other =>
      exact noticeRep_other (ns m) fun y => by simp [Ne.symm other]
  | advisory a x =>
    refine ⟨fun d => condRep_other (cs d) (by simp),
      fun σ => rowRep_other (rs σ) (by simp) (by simp),
      fun n => noticeRep_other (ns n) (by simp), fun c => ?_,
      fun p => pilotRep_other (ps p) (by simp) (by simp [ChangeOf]),
      by simp [Book.step, queries_concat, ans]⟩
    simp only [Book.step]
    split
    · next same =>
      subst same
      exact advisoryRep_step (as c) x
    · next other =>
      exact advisoryRep_other (as c) fun y => by simp [Ne.symm other]
  | pilot p x =>
    refine ⟨fun d => condRep_other (cs d) (by simp),
      fun σ => rowRep_other (rs σ) (by simp) (by simp),
      fun n => noticeRep_other (ns n) (by simp), fun a => advisoryRep_other (as a) (by simp),
      fun q => ?_, by simp [Book.step, queries_concat, ans]⟩
    simp only [Book.step]
    split
    · next same =>
      subst same
      exact pilotRep_step (ps q) (cs q.condition) x
    · next other =>
      exact pilotRep_other (ps q) (fun y => by simp [Ne.symm other]) (by simp [ChangeOf])

theorem run_concat (h : List (Event κ)) (e : Event κ) : run (h ++ [e]) = (run h).step e := by
  simp [run, List.foldl_append]

theorem run_represents (h : List (Event κ)) : Represents h (run h) := by
  induction h using concat_induction with
  | nil => exact represents_nil
  | concat h e ih =>
    rw [run_concat]
    exact represents_step ih e

/-- After every history, the checker's status of every row at every query time is the
specification's: exact positive and negative results for all five statuses. -/
theorem status_spec (h : List (Event κ)) (ρ : Row κ) (t : UInt64) (st : Status) :
    (run h).status ρ t = st ↔ Holds h ρ t st :=
  status_iff ((run_represents h).rows ρ) ((run_represents h).conditions ρ.condition) t st

/-- The outstanding steps of 3-3-1 after every history are the specification's duties. -/
theorem dues_spec (h : List (Event κ)) (n : Notice κ) :
    ((((run h).notices n).dues n).copy = true ↔ CopyDue h n) ∧
      ((((run h).notices n).dues n).confirm = true ↔ ConfirmDue h n) ∧
      ((((run h).notices n).dues n).relay = true ↔ RelayDue h n) ∧
      ((((run h).notices n).dues n).notam = true ↔ NotamDue h n) :=
  dues_iff ((run_represents h).notices n)

theorem advisory_spec (h : List (Event κ)) (a : Advisory κ) (t : UInt64) (st : AdvisoryStatus) :
    ((run h).advisories a).status a.deadline t = st ↔ AdvisoryHolds h a t st :=
  advisory_iff ((run_represents h).advisories a) t st

theorem pilot_spec (h : List (Event κ)) (p : Request κ) :
    (((run h).pilots p).informDue = true ↔ InformDue h p) ∧
      (((run h).pilots p).denyDue = true ↔ DenyDue h p) ∧
      ((run h).mayAdvise p = true ↔ MayAdvise h p) ∧
      (((run h).pilots p).improper = true ↔ Improper h p) ∧
      (((run h).pilots p).ownRisk = true ↔ OwnRisk h p) :=
  pilot_iff ((run_represents h).pilots p) ((run_represents h).conditions p.condition)

/-- The checker's decision on every authorization is the specification's, for every decision. -/
theorem decision_spec (h : List (Event κ)) (a : Authorization κ) (t : UInt64) (d : Decision) :
    (run h).decision a t = d ↔ Decides h a t d := by
  have met : ∀ ρ, (run h).status ρ t = .met ↔ Met h ρ t := fun ρ => status_spec h ρ t .met
  have failed : ∀ ρ, (run h).status ρ t = .failed ↔ Failed h ρ t :=
    fun ρ => status_spec h ρ t .failed
  have F : (a.required.any fun ρ => (run h).status ρ t == .failed) = true ↔
      ∃ ρ ∈ a.required, Failed h ρ t := by
    simp only [List.any_eq_true, beq_iff_eq, failed]
  have M : (a.required.all fun ρ => (run h).status ρ t == .met) = true ↔
      ∀ ρ ∈ a.required, Met h ρ t := by
    simp only [List.all_eq_true, beq_iff_eq, met]
  have both : ∀ ρ, Met h ρ t → ¬ Failed h ρ t := fun ρ m f => by
    rw [← met] at m
    rw [← failed, m] at f
    cases f
  unfold Book.decision
  by_cases f : ∃ ρ ∈ a.required, Failed h ρ t
  · rw [ite_eq_left (F.mpr f)]
    obtain ⟨ρ, mem, fl⟩ := f
    cases d <;> simp only [Decides, reduceCtorEq, false_iff, true_iff]
    · exact fun all => both ρ (all ρ mem) fl
    · exact ⟨ρ, mem, fl⟩
    · exact fun ⟨nf, _⟩ => nf ρ mem fl
  · rw [ite_eq_right fun x => f (F.mp x)]
    by_cases m : ∀ ρ ∈ a.required, Met h ρ t
    · rw [ite_eq_left (M.mpr m)]
      cases d <;> simp only [Decides, reduceCtorEq, false_iff, true_iff]
      · exact m
      · exact f
      · exact fun ⟨_, ρ, mem, nm⟩ => nm (m ρ mem)
    · rw [ite_eq_right fun x => m (M.mp x)]
      cases d <;> simp only [Decides, reduceCtorEq, false_iff, true_iff]
      · exact m
      · exact f
      · exact ⟨fun ρ mem fl => f ⟨ρ, mem, fl⟩, by simpa using m⟩

/-! Answers. -/

theorem answers_concat (h : List (Event κ)) (e : Event κ) :
    (run (h ++ [e])).answers = (run h).answers ++ match e with
      | .query ρ t => [(run h).status ρ t]
      | _ => [] := by
  rw [run_concat]
  cases e <;> simp [Book.step]

/-- Later events never revise an earlier answer. -/
theorem answers_prefix (h g : List (Event κ)) :
    ∃ more, (run (h ++ g)).answers = (run h).answers ++ more := by
  induction g using concat_induction with
  | nil => exact ⟨[], by simp⟩
  | concat g e ih =>
    obtain ⟨more, eq⟩ := ih
    rw [← List.append_assoc, answers_concat, eq, List.append_assoc]
    exact ⟨_, rfl⟩

/-- The answer to each query is the specification's status on the events before it. -/
theorem answer_at {h before after : List (Event κ)} {ρ : Row κ} {t : UInt64}
    (split : h = before ++ .query ρ t :: after) :
    ∃ st, (run h).answers[queries before]? = some st ∧ Holds before ρ t st := by
  obtain ⟨more, eq⟩ := answers_prefix (before ++ [.query ρ t]) after
  have whole : h = (before ++ [.query ρ t]) ++ after := by rw [split]; simp
  refine ⟨(run before).status ρ t, ?_, (status_spec before ρ t _).mp rfl⟩
  rw [whole, eq, answers_concat, ← (run_represents before).answers]
  simp

/-! Separation of the machines. -/

/-- Every duty of every notice and advisory and every advisory record of every pilot request is
the same after the two histories, and so are the duties and the permission of every request
that `keep` selects. -/
def SameDuties (h h' : List (Event κ)) (keep : Request κ → Prop) : Prop :=
  (∀ n, (CopyDue h n ↔ CopyDue h' n) ∧ (ConfirmDue h n ↔ ConfirmDue h' n) ∧
    (RelayDue h n ↔ RelayDue h' n) ∧ (NotamDue h n ↔ NotamDue h' n)) ∧
  (∀ a t st, AdvisoryHolds h a t st ↔ AdvisoryHolds h' a t st) ∧
  (∀ p, (Improper h p ↔ Improper h' p) ∧ (OwnRisk h p ↔ OwnRisk h' p) ∧
    (keep p → (InformDue h p ↔ InformDue h' p) ∧ (DenyDue h p ↔ DenyDue h' p) ∧
      (MayAdvise h p ↔ MayAdvise h' p)))

theorem sameDuties_of {h h' : List (Event κ)} {keep : Request κ → Prop}
    (notices : (run h).notices = (run h').notices)
    (advisories : (run h).advisories = (run h').advisories)
    (flags : ∀ p, ((run h).pilots p).improper = ((run h').pilots p).improper ∧
      ((run h).pilots p).ownRisk = ((run h').pilots p).ownRisk)
    (kept : ∀ p, keep p → (run h).pilots p = (run h').pilots p ∧
      (run h).mayAdvise p = (run h').mayAdvise p) :
    SameDuties h h' keep := by
  refine ⟨fun n => ?_, fun a t st => ?_, fun p => ?_⟩
  · have one := dues_spec h n
    have two := dues_spec h' n
    rw [notices] at one
    exact ⟨one.1.symm.trans two.1, one.2.1.symm.trans two.2.1, one.2.2.1.symm.trans two.2.2.1,
      one.2.2.2.symm.trans two.2.2.2⟩
  · rw [← advisory_spec, ← advisory_spec, advisories]
  · have one := pilot_spec h p
    have two := pilot_spec h' p
    refine ⟨?_, ?_, fun k => ⟨?_, ?_, ?_⟩⟩
    · rw [← one.2.2.2.1, ← two.2.2.2.1, (flags p).1]
    · rw [← one.2.2.2.2, ← two.2.2.2.2, (flags p).2]
    · rw [← one.1, ← two.1, (kept p k).1]
    · rw [← one.2.1, ← two.2.1, (kept p k).1]
    · rw [← one.2.2.1, ← two.2.2.1, (kept p k).2]

theorem holds_of {h h' : List (Event κ)} {ρ : Row κ}
    (row : (run h).rows ρ = (run h').rows ρ)
    (condition : (run h).conditions ρ.condition = (run h').conditions ρ.condition)
    (t : UInt64) (st : Status) : Holds h ρ t st ↔ Holds h' ρ t st := by
  rw [← status_spec, ← status_spec, Book.status, Book.status, row, condition]

theorem decides_of {h h' : List (Event κ)} (same : ∀ σ t st, Holds h σ t st ↔ Holds h' σ t st)
    (a : Authorization κ) (t : UInt64) (d : Decision) : Decides h a t d ↔ Decides h' a t d := by
  have met : ∀ σ, Met h σ t ↔ Met h' σ t := fun σ => same σ t .met
  have failed : ∀ σ, Failed h σ t ↔ Failed h' σ t := fun σ => same σ t .failed
  cases d <;> simp only [Decides, met, failed]

/-- A report, such as the report that reopens a runway, changes no duty, no permission, and no
other row: it releases no earlier duty, grants no request, and makes no other fact true. -/
theorem report_frame (h : List (Event κ)) (ρ : Row κ) (r : Report) :
    SameDuties (h ++ [.report ρ r]) h (fun _ => True) ∧
      ∀ σ, σ ≠ ρ → ∀ t st, Holds (h ++ [.report ρ r]) σ t st ↔ Holds h σ t st := by
  refine ⟨sameDuties_of (by rw [run_concat]; rfl) (by rw [run_concat]; rfl)
    (fun _ => by rw [run_concat]; exact ⟨rfl, rfl⟩)
    (fun _ _ => by rw [run_concat]; exact ⟨rfl, rfl⟩),
    fun σ other t st => holds_of ?_ (by rw [run_concat]; rfl) t st⟩
  rw [run_concat]
  simp [Book.step, other]

/-- A change ends no notice duty and changes no advisory, no advisory record of a request, no
duty or permission of a request with another dependency, and no row of another condition. -/
theorem change_frame (h : List (Event κ)) (c : κ) (v : UInt64) :
    SameDuties (h ++ [.change c v]) h (·.condition ≠ c) ∧
      ∀ σ : Row κ, σ.condition ≠ c → ∀ t st,
        Holds (h ++ [.change c v]) σ t st ↔ Holds h σ t st := by
  refine ⟨sameDuties_of (by rw [run_concat]; rfl) (by rw [run_concat]; rfl)
    (fun p => ?_) (fun p other => ?_),
    fun σ other t st => holds_of ?_ ?_ t st⟩
  · rw [run_concat]
    simp only [Book.step]
    split <;> exact ⟨rfl, rfl⟩
  · rw [run_concat]
    simp [Book.step, Book.mayAdvise, other]
  · rw [run_concat]
    simp [Book.step, other]
  · rw [run_concat]
    simp [Book.step, other]

/-- A recovery changes no duty, no permission, and no row of another condition. -/
theorem recover_frame (h : List (Event κ)) (c : κ) (v : UInt64) :
    SameDuties (h ++ [.recover c v]) h (fun _ => True) ∧
      ∀ σ : Row κ, σ.condition ≠ c → ∀ t st,
        Holds (h ++ [.recover c v]) σ t st ↔ Holds h σ t st := by
  refine ⟨sameDuties_of (by rw [run_concat]; rfl) (by rw [run_concat]; rfl)
    (fun _ => by rw [run_concat]; exact ⟨rfl, rfl⟩) (fun p _ => ⟨by rw [run_concat]; rfl, ?_⟩),
    fun σ other t st => holds_of (by rw [run_concat]; rfl) ?_ t st⟩
  · rw [run_concat]
    simp only [Book.step, Book.mayAdvise]
    split
    · next same =>
      rw [same]
      unfold CondState.recover
      split <;> rfl
    · rfl
  · rw [run_concat]
    simp [Book.step, other]

/-- Notices, advisories, pilot steps, and queries change no row and no decision: a pending
notification is not a negative observation, and an own-risk advisory is not a clearance. -/
theorem duty_frame (h : List (Event κ)) (e : Event κ)
    (duty : (∃ n x, e = .notice n x) ∨ (∃ a x, e = .advisory a x) ∨ (∃ p x, e = .pilot p x) ∨
      ∃ ρ t, e = .query ρ t) :
    (∀ σ t st, Holds (h ++ [e]) σ t st ↔ Holds h σ t st) ∧
      ∀ a t d, Decides (h ++ [e]) a t d ↔ Decides h a t d := by
  have same : ∀ σ t st, Holds (h ++ [e]) σ t st ↔ Holds h σ t st := by
    intro σ t st
    apply holds_of <;> rw [run_concat] <;>
      rcases duty with ⟨n, x, rfl⟩ | ⟨a, x, rfl⟩ | ⟨p, x, rfl⟩ | ⟨ρ, t, rfl⟩ <;> rfl
  exact ⟨same, decides_of same⟩

/-! Restart of a pilot exchange. -/

theorem exchange_append_free (p : Request κ) (x g : List (Event κ))
    (none : ∀ e ∈ g, ¬ ChangeOf p.condition e) :
    (exchange p (x ++ g)).1 = (exchange p x).1 ++ pilotSteps p g := by
  induction g using concat_induction with
  | nil => simp [pilotSteps]
  | concat g e ih =>
    have rest : ∀ e ∈ g, ¬ ChangeOf p.condition e := fun y m => none y (by simp [m])
    have last : ¬ ChangeOf p.condition e := none e (by simp)
    rw [← List.append_assoc, exchange_concat, pilotSteps_concat]
    cases e with
    | change c w =>
      have : c ≠ p.condition := last
      simp [this, ih rest]
    | pilot q y =>
      by_cases same : q = p
      · simp [same, ih rest]
      · simp [same, ih rest]
    | _ => simp [ih rest]

/-- A change of a request's dependency restarts its exchange, whatever came before: until the
next change, the exchange holds the pilot's earlier request, if any, and the request's steps after
the change. -/
theorem restart (h g : List (Event κ)) (p : Request κ) (w : UInt64)
    (none : ∀ e ∈ g, ¬ ChangeOf p.condition e) (P : List PilotStep → Prop) :
    Current (h ++ .change p.condition w :: g) p P ↔
      P ((if PilotStep.requested ∈ pilotSteps p h then [.requested] else []) ++
        pilotSteps p g) := by
  rw [current_iff_exchange, show h ++ Event.change p.condition w :: g =
      (h ++ [.change p.condition w]) ++ g by simp, exchange_append_free p _ g none,
    exchange_concat]
  simp only [↓reduceIte]
  by_cases r : (exchange p h).2 = true
  · have m := (exchange_requested p h).mp r
    simp [r, m]
  · have m : PilotStep.requested ∉ pilotSteps p h := fun x => r ((exchange_requested p h).mpr x)
    simp [r, m]

/-- Right after a change of its dependency, an own-risk advisory is not permitted. -/
theorem restart_withdraws (h : List (Event κ)) (p : Request κ) (w : UInt64) :
    ¬ MayAdvise (h ++ [.change p.condition w]) p := by
  rintro ⟨-, cur⟩
  rw [show h ++ [Event.change p.condition w] = h ++ .change p.condition w :: [] from rfl,
    restart h [] p w (by simp)] at cur
  have := List.Sublist.length_le cur
  split at this <;> simp [chain, pilotSteps] at this

/-- After a change of its dependency, an own-risk advisory needs fresh information to the pilot,
new persistence, a new denial, further insistence, and a new judgment, all after the change. -/
theorem restart_requires (h g : List (Event κ)) (p : Request κ) (w : UInt64)
    (none : ∀ e ∈ g, ¬ ChangeOf p.condition e)
    (may : MayAdvise (h ++ .change p.condition w :: g) p) :
    List.Sublist [.informed, .persisted, .denied, .insisted, .judged] (pilotSteps p g) := by
  have cur := (restart h g p w none (Reached 6)).mp may.2
  simp only [Reached, chain, List.take] at cur
  split at cur
  · exact List.cons_sublist_cons.mp cur
  · exact List.sublist_of_cons_sublist cur

/-- A pilot who requested before a change of the dependency must be told the current condition
again. -/
theorem restart_informs (h : List (Event κ)) (p : Request κ) (w : UInt64)
    (asked : PilotStep.requested ∈ pilotSteps p h) :
    InformDue (h ++ [.change p.condition w]) p := by
  unfold InformDue
  rw [show h ++ [Event.change p.condition w] = h ++ .change p.condition w :: [] from rfl,
    restart h [] p w (by simp)]
  simp only [asked, ↓reduceIte, show pilotSteps p ([] : List (Event κ)) = [] from rfl,
    List.append_nil]
  exact ⟨by simp [Reached, chain], by simp [Reached, chain]⟩

/-! Rows over changes, recoveries, and reports. -/

/-- The checker decides a row only from a current, consistent report in its lifetime, on a
condition that is not disordered. -/
theorem status_decided {s : RowState} {cs : CondState} {t : UInt64} {st : Status}
    (decided : st = .met ∨ st = .failed) :
    s.status cs t = st ↔ (cs.disordered || s.unsettled) = false ∧ s.report.revision ≠ 0 ∧
      (s.conflict || s.forward || decide (s.report.stop < s.report.start)) = false ∧
      ¬ t < s.report.received ∧ (s.current && decide (s.report.version = cs.version)) = true ∧
      ¬ (t < s.report.start ∨ s.report.stop < t) ∧
      (match s.report.outcome with
        | .positive => Status.met | .negative => .failed | .indeterminate => .unknown) = st := by
  have ni : Status.inconsistent ≠ st := by rcases decided with rfl | rfl <;> decide
  have np : Status.pending ≠ st := by rcases decided with rfl | rfl <;> decide
  have nu : Status.unknown ≠ st := by rcases decided with rfl | rfl <;> decide
  unfold RowState.status
  by_cases d : (cs.disordered || s.unsettled) = true
  · rw [ite_eq_left d]
    simp only [d, ni, Bool.true_eq_false, false_and]
  rw [ite_eq_right d]
  have d' : (cs.disordered || s.unsettled) = false := Bool.eq_false_iff.mpr d
  by_cases z : s.report.revision = 0
  · rw [ite_eq_left z]
    simp [z, np]
  rw [ite_eq_right z]
  by_cases c : (s.conflict || s.forward || decide (s.report.stop < s.report.start)) = true
  · rw [ite_eq_left c]
    simp only [c, ni, Bool.true_eq_false, false_and, and_false]
  rw [ite_eq_right c]
  have c' : (s.conflict || s.forward || decide (s.report.stop < s.report.start)) = false :=
    Bool.eq_false_iff.mpr c
  by_cases q : t < s.report.received
  · rw [ite_eq_left q]
    simp only [q, nu, not_true_eq_false, false_and, and_false]
  rw [ite_eq_right q]
  by_cases k : (s.current && decide (s.report.version = cs.version)) = true
  · rw [ite_eq_right (by simp [k])]
    by_cases l : t < s.report.start ∨ s.report.stop < t
    · rw [ite_eq_left l]
      simp only [l, nu, not_true_eq_false, false_and, and_false]
    · rw [ite_eq_right l]
      simp only [d', z, c', q, k, l, ne_eq, not_false_eq_true, true_and]
      cases s.report.outcome <;> exact Iff.rfl
  · rw [ite_eq_left (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr k)]
    have k' : (s.current && decide (s.report.version = cs.version)) = false :=
      Bool.eq_false_iff.mpr k
    simp only [k', Bool.false_eq_true, false_and, and_false, iff_false]
    split <;> simp [np, nu]

/-- After any change of its condition, a row is neither met nor failed: a change to a greater
version invalidates its evidence, and any other change makes the condition disordered. -/
theorem change_invalidates (h : List (Event κ)) (c : κ) (v : UInt64) {ρ : Row κ}
    (dep : ρ.condition = c) (t : UInt64) :
    ¬ Met (h ++ [.change c v]) ρ t ∧ ¬ Failed (h ++ [.change c v]) ρ t := by
  subst dep
  by_cases fresh : version h ρ.condition < v
  · have ver : version (h ++ [.change ρ.condition v]) ρ.condition = v := by
      rw [version_change, ite_eq_left fresh]
    have never : ∀ before r after, Accepted (h ++ [.change ρ.condition v]) ρ before r after →
        ¬ Counts (h ++ [.change ρ.condition v]) ρ before r := by
      rintro before r after ⟨eq, _⟩ ⟨rv, _, vh⟩
      have le := before_le eq (by simp) ρ.condition
      rw [← rv, ← vh, ver] at le
      exact absurd fresh (UInt64.not_lt.mpr le)
    exact ⟨fun ⟨_, _, b, r, a, acc, _, _, counts, _⟩ => never b r a acc counts,
      fun ⟨_, _, b, r, a, acc, _, _, counts, _⟩ => never b r a acc counts⟩
  · have d : Disordered (h ++ [.change ρ.condition v]) ρ.condition := by
      rw [disordered_concat]
      exact .inr ⟨v, rfl, UInt64.not_lt.mp fresh, by rw [version_change, ite_eq_right fresh]⟩
    exact ⟨fun m => m.1 d, fun f => f.1 d⟩

/-- A change of a row's condition that does not raise its version leaves the row inconsistent
until a report of the row settles it: a fresh revision made for a greater version after its
observed recovery. -/
theorem disorder_until (h g : List (Event κ)) (ρ : Row κ) (w t : UInt64)
    (le : w ≤ version h ρ.condition)
    (none : ¬ ∃ b' r a', g = b' ++ .report ρ r :: a' ∧
      Settles (h ++ .change ρ.condition w :: b') ρ r) :
    Holds (h ++ .change ρ.condition w :: g) ρ t .inconsistent :=
  .inr (.inl ⟨h, w, g, rfl, le, none⟩)

/-- A recovery neither makes nor ends a met or failed row. -/
theorem recover_keeps (h : List (Event κ)) (c : κ) (v : UInt64) (ρ : Row κ) (t : UInt64) :
    (Met (h ++ [.recover c v]) ρ t ↔ Met h ρ t) ∧
      (Failed (h ++ [.recover c v]) ρ t ↔ Failed h ρ t) := by
  have keep : ∀ st, (st = .met ∨ st = .failed) →
      (Holds (h ++ [.recover c v]) ρ t st ↔ Holds h ρ t st) := by
    intro st decided
    rw [← status_spec, ← status_spec, run_concat]
    simp only [Book.status, Book.step]
    split
    · next same =>
      rw [same]
      unfold CondState.recover
      split
      · rw [status_decided decided, status_decided decided]
      · exact Iff.rfl
    · exact Iff.rfl
  exact ⟨keep .met (.inl rfl), keep .failed (.inr rfl)⟩

/-- Only a report of the row decides it: no change, recovery, report of another row, notice,
advisory, pilot step, or query makes a row met or failed that was not. -/
theorem decided_by_report (h : List (Event κ)) (e : Event κ) (ρ : Row κ) (t : UInt64)
    (st : Status) (decided : st = .met ∨ st = .failed)
    (now : Holds (h ++ [e]) ρ t st) (before : ¬ Holds h ρ t st) : ∃ r, e = .report ρ r := by
  cases e with
  | change c v =>
    by_cases dep : ρ.condition = c
    · have := change_invalidates h c v dep t
      rcases decided with rfl | rfl
      · exact absurd now this.1
      · exact absurd now this.2
    · exact absurd (((change_frame h c v).2 ρ dep t st).mp now) before
  | recover c v =>
    have := recover_keeps h c v ρ t
    rcases decided with rfl | rfl
    · exact absurd (this.1.mp now) before
    · exact absurd (this.2.mp now) before
  | report σ r =>
    by_cases same : σ = ρ
    · exact ⟨r, by rw [same]⟩
    · exact absurd (((report_frame h σ r).2 ρ (Ne.symm same) t st).mp now) before
  | query σ x =>
    exact absurd (((duty_frame h _ (.inr (.inr (.inr ⟨σ, x, rfl⟩)))).1 ρ t st).mp now) before
  | notice n x =>
    exact absurd (((duty_frame h _ (.inl ⟨n, x, rfl⟩)).1 ρ t st).mp now) before
  | advisory a x =>
    exact absurd (((duty_frame h _ (.inr (.inl ⟨a, x, rfl⟩))).1 ρ t st).mp now) before
  | pilot p x =>
    exact absurd (((duty_frame h _ (.inr (.inr (.inl ⟨p, x, rfl⟩)))).1 ρ t st).mp now) before

/-- A met row of a changed condition has an observed recovery for the condition's version after
the change that announced it, and after the recovery a positive report made for that version,
received by the query time, whose lifetime contains it. -/
theorem met_requires {h : List (Event κ)} {ρ : Row κ} {t : UInt64} (met : Met h ρ t)
    (changed : version h ρ.condition ≠ 0) :
    ∃ b₁ b₂ a r, h = b₁ ++ .recover ρ.condition (version h ρ.condition) :: b₂ ++
        .report ρ r :: a ∧ Event.change ρ.condition (version h ρ.condition) ∈ b₁ ∧
      r.version = version h ρ.condition ∧ r.outcome = .positive ∧ r.received ≤ t ∧
      r.start ≤ t ∧ t ≤ r.stop := by
  obtain ⟨_, _, before, r, after, ⟨eq, _⟩, _, received, ⟨rv, recovered, vh⟩, start, stop,
    positive⟩ := met
  have same : version before ρ.condition = version h ρ.condition := by rw [vh, rv]
  rcases recovered with zero | ⟨b₁, b₂, split, mem⟩
  · exact absurd (same ▸ zero) changed
  · rw [same] at split mem
    refine ⟨b₁, b₂, after, r, ?_, mem, by rw [rv, same], positive, received, start, stop⟩
    rw [← split]
    exact eq

/-- After a change to a greater version, an observed recovery for it, and a fresh report for
that version that is positive, received, and in its lifetime at the query time, the row is met. -/
theorem restore (h : List (Event κ)) {c : κ} {v : UInt64} (fresh : version h c < v)
    {ρ : Row κ} (dep : ρ.condition = c) {r : Report}
    (newer : ∀ y ∈ reportsOf ρ h, y.revision < r.revision) (positive : 0 < r.revision)
    (made : r.version = v) (lifetime : r.start ≤ t ∧ t ≤ r.stop) (received : r.received ≤ t)
    (outcome : r.outcome = .positive) :
    Met (h ++ [.change c v, .recover c v, .report ρ r]) ρ t := by
  change Holds _ ρ t .met
  rw [← status_spec]
  have rep := run_represents h
  have top : ((run h).rows ρ).report.revision < r.revision := by
    rw [(rep.rows ρ).top]
    by_cases zero : greatest ((reportsOf ρ h).map (·.revision)) = 0
    · rw [zero]
      exact positive
    · obtain ⟨y, mem, eq⟩ := List.mem_map.mp (greatest_mem zero)
      rw [← eq]
      exact newer y mem
  have steps : run (h ++ [.change c v, .recover c v, .report ρ r]) =
      (((run h).step (.change c v)).step (.recover c v)).step (.report ρ r) := by
    simp [run, List.foldl_append]
  rw [steps, Book.status, status_decided (.inl rfl)]
  simp only [Book.step, dep, ↓reduceIte, CondState.change, CondState.recover,
    (rep.conditions c).version, fresh, RowState.step, not_true_eq_false, and_false]
  simp only [top, ↓reduceIte, made]
  have lt : ¬ r.stop < r.start := UInt64.not_lt.mpr (UInt64.le_trans lifetime.1 lifetime.2)
  have nonzero : r.revision ≠ 0 := by
    intro zero
    rw [zero] at positive
    exact absurd positive (by simp)
  simp [lt, nonzero, UInt64.not_lt.mpr received, UInt64.not_lt.mpr lifetime.1,
    UInt64.not_lt.mpr lifetime.2, outcome]

/-- A report older than one the row already holds changes none of its statuses. -/
theorem stale_ignored (h : List (Event κ)) (ρ : Row κ) {x y : Report}
    (held : Event.report ρ y ∈ h) (older : x.revision < y.revision) (t : UInt64) (st : Status) :
    Holds (h ++ [.report ρ x]) ρ t st ↔ Holds h ρ t st := by
  have rep := run_represents h
  have le : y.revision ≤ ((run h).rows ρ).report.revision := by
    rw [(rep.rows ρ).top]
    exact le_greatest (List.mem_map_of_mem (mem_reportsOf.mpr held))
  have stale : ¬ ((run h).rows ρ).report.revision < x.revision :=
    UInt64.not_lt.mpr (UInt64.le_of_lt (UInt64.lt_of_lt_of_le older le))
  have differ : x.revision ≠ ((run h).rows ρ).report.revision := fun eq =>
    absurd (UInt64.lt_of_lt_of_le older le) (by rw [eq]; exact UInt64.lt_irrefl _)
  apply holds_of _ (by rw [run_concat]; rfl)
  rw [run_concat]
  simp [Book.step, RowState.step, stale, differ]

theorem rowRep_retransmit {h : List (Event κ)} {ρ : Row κ} {s : RowState} (rep : RowRep h ρ s)
    (cs : CondState) {r r' : Report} (held : Event.report ρ r ∈ h)
    (revision : r'.revision = r.revision) (content : r'.content = r.content) :
    s.step cs r' = s := by
  have le : r.revision ≤ s.report.revision := by
    rw [rep.top]
    exact le_greatest (List.mem_map_of_mem (mem_reportsOf.mpr held))
  unfold RowState.step
  rw [ite_eq_right (by rw [revision]; exact UInt64.not_lt.mpr le)]
  split
  · next clash =>
    obtain ⟨eq, nonzero, differ⟩ := clash
    obtain ⟨b, a, ⟨split, _, lower, _⟩, conf, _, _⟩ := rep.accepted nonzero
    have conflict : s.conflict = true := by
      apply conf.mpr
      have mem := mem_reportsOf.mpr held
      rw [split, reportsOf_split] at mem
      rcases List.mem_append.mp mem with early | mem
      · have := lower r early
        rw [← revision, eq] at this
        exact absurd this (UInt64.lt_irrefl _)
      · rcases List.mem_cons.mp mem with same | later
        · exact absurd (by rw [content, same]) differ
        · exact ⟨r, later, by rw [← revision, eq], by rw [← content]; exact differ⟩
    rw [← conflict]
  · rfl

/-- A retransmission of a report that the row holds, with any receipt time, changes none of its
statuses. -/
theorem retransmission_ignored (h : List (Event κ)) (ρ : Row κ) {r r' : Report}
    (held : Event.report ρ r ∈ h) (revision : r'.revision = r.revision)
    (content : r'.content = r.content) (t : UInt64) (st : Status) :
    Holds (h ++ [.report ρ r']) ρ t st ↔ Holds h ρ t st := by
  apply holds_of _ (by rw [run_concat]; rfl)
  rw [run_concat]
  simp only [Book.step, ↓reduceIte]
  exact rowRep_retransmit ((run_represents h).rows ρ) _ held revision content

/-- A failed required row refuses the authorization. -/
theorem failed_refuses {h : List (Event κ)} {a : Authorization κ} {ρ : Row κ} {t : UInt64}
    (required : ρ ∈ a.required) (failed : Failed h ρ t) : Decides h a t .refused :=
  ⟨ρ, required, failed⟩

end Demos.ATC.Conditions
