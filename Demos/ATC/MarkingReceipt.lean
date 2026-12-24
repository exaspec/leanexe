module

public import Demos.ATC.Marking

@[expose] public section

/-! The marking calls at the issue of a crossing instruction, composed with the crossing model's
passage requirement, and the physical test at the marking on the same stream.

## Stream

The host receives one stream of items in receipt order: reports with their receipt ticks, one
issue marker with the clock tick of the instruction, and one entry marker with the interval of
the observed physical entry over the holding position marking.  The stream's order is the receipt
order, also between items with equal receipt ticks, and no definition reads a receipt tick.  The
host records the issue marker whatever the crossing model decides, and evaluates both tests on
every instruction it records.  A `Binding` names the designated departure operation, the airport
and strip of the physical runway, and the named point.  One binding serves both tests, and the
stream holds one instruction and one entry for it.

## The test at issue

`atIssue` trims the stream to the reports received before the first issue marker (`atIssue_iff`).
The host calls the marking program twice on them, with the singleton interval of the issue tick
as the entry interval and completeness flag true.  The first call takes all received reports, and
its answer is inconsistent exactly when one of their intervals is inverted.  The second takes the
received passage reports alone, and its answer is met exactly when every received passage interval
is ordered and a passage that names the binding ends before the issue tick.  `evidence` reads the
two answers: favorable when the first is not inconsistent and the second is met.  The flag
excludes a missing observation from every assignment and does not assert that the record is
complete, so a failed answer of either call means nothing here.  The reading reads only
inconsistent and met, and neither depends on the flag (`evidence_incomplete`), so a missing
observation never gives a favorable reading.  A turn never does either.

`Evident` states the reading's meaning over assignments of times to every received report:
some assignment exists, and every assignment puts a passage report that names the binding before
the instruction.  Equal times prove no order, so a passage that may end at the issue tick does not
count.

## The crossing model

`Demos.ATC.Marking.history` with the issue query projects the received reports that end before
the issue tick, newest first, each with the plan's departure aircraft.  For a plan whose
departure and crossing point the binding names (`Demos.ATC.Marking.Matches`), the plan's passage
event is in that history exactly when a qualifying passage ended before the issue tick.  The
theorems about `Demos.ATC.Policy.Allows` take the crossing model's history at the instruction as
any history that holds the plan's passage event if the projection does (`grant`), and, for the
converse, only if the projection does, with every received interval ordered (`allows_iff`).  An
inverted interval blocks the reading while the projected history may still hold the passage, so
the converse needs that hypothesis.  The theorems state the other requirements of the policy as
separate hypotheses and claim nothing about them.

## The physical test

`physical` decides the condition of 3-7-2(g)(1) at the entry with the marking program on every
report of a stream prefix, turns and passages, with the entry's interval and the supplied
completeness flag, which the host sets only for a record it accepts as complete.  Evaluated on a
longer prefix, it uses later reports, so late evidence can change it, while the reading at issue
depends only on the prefix before the issue marker.

## Host assumptions

The supplier guarantees one clock for all intervals and ticks, the identity of every report, and
truthful observations.  The stream holds at most one issue marker and one entry marker for the
binding, and only the first of each is read.  The issue marker records the transmission of the
plan's unconditional crossing instruction, `.cross p.crossing false`, at its tick, whatever the
crossing model decided.  The entry marker records the observed entry of the plan's crossing
aircraft over the holding position marking at the binding's point.  The words of the binding
identify the departure, the runway, and the point exactly.  When `Demos.ATC.Marking.Matches`
holds, the plan's departure runway and operation and its crossing point are those that the
binding's words name.  The binding names no aircraft, and the host assumes that the plan's
departure aircraft flies the designated operation. -/

namespace Demos.ATC.Marking.Receipt

/-- One item of the stream: a report with its receipt tick, the issue marker with the
instruction's clock tick, or the entry marker with the entry's interval. -/
inductive Item where
  | report (r : Report) (receipt : UInt64)
  | issue (tick : UInt64)
  | entry (time : Interval)
  deriving DecidableEq, Repr

/-- The designated departure operation, the airport and strip of the physical runway, and the
named point. -/
structure Binding where
  operation : UInt64
  airport : UInt64
  strip : UInt64
  point : UInt64
  deriving DecidableEq, Repr

/-- The marking query of the binding with an entry interval. -/
def Binding.query (b : Binding) (i : Interval) : Query :=
  ⟨b.operation, b.airport, b.strip, b.point, i⟩

/-- The tick of the first issue marker and the reports received before it, in receipt order. -/
def atIssue : List Item → Option (UInt64 × List Report)
  | [] => none
  | .report r _ :: s => (atIssue s).map fun x => (x.1, r :: x.2)
  | .issue t :: _ => some (t, [])
  | .entry _ :: s => atIssue s

/-- Every report of the stream, in receipt order. -/
def reports : List Item → List Report
  | [] => []
  | .report r _ :: s => r :: reports s
  | _ :: s => reports s

/-- The interval of the first entry marker. -/
def entryOf : List Item → Option Interval
  | [] => none
  | .entry e :: _ => some e
  | _ :: s => entryOf s

/-- The passage reports. -/
def passages (l : List Report) : List Report := l.filter fun r => r.sighting == .passage

/-- The host's reading of its two calls at issue tick `t` on the received reports `l`. -/
def evidence (b : Binding) (t : UInt64) (l : List Report) : Bool :=
  classify (b.query ⟨t, t⟩) l true != .inconsistent &&
    classify (b.query ⟨t, t⟩) (passages l) true == .met

/-- The reading at issue, when the stream holds an issue marker. -/
def issueFinding (b : Binding) (s : List Item) : Option Bool :=
  (atIssue s).map fun x => evidence b x.1 x.2

/-- The physical test on every report of the stream, when the stream holds an entry marker. -/
def physical (b : Binding) (complete : Bool) (s : List Item) : Option Status :=
  (entryOf s).map fun e => classify (b.query e) (reports s) complete

/-- The meaning of a favorable reading: some assignment of times to the received reports exists,
and every one puts a passage report that names the binding before the instruction. -/
def Evident (q : Query) (l : List Report) : Prop :=
  (∃ w, Admissible q l true w) ∧ ∀ w, Admissible q l true w →
    ∃ k, ∃ hk : k < l.length, l[k].sighting = .passage ∧ l[k].Qualifies q ∧ Precedes w k

/-! The reading at issue. -/

theorem mem_passages {r : Report} {l : List Report} :
    r ∈ passages l ↔ r ∈ l ∧ r.sighting = .passage := by
  simp [passages]

/-- The reading is favorable exactly when every received interval is ordered and a received
passage that names the binding ends before the issue tick. -/
theorem evidence_bounds (b : Binding) (t : UInt64) (l : List Report) :
    evidence b t l = true ↔ (∀ r ∈ l, r.time.lo ≤ r.time.hi) ∧
      ∃ r ∈ l, r.sighting = .passage ∧ r.Qualifies (b.query ⟨t, t⟩) ∧ r.time.hi < t := by
  have c := (classify_bounds (b.query ⟨t, t⟩) l true).1
  have m := (classify_bounds (b.query ⟨t, t⟩) (passages l) true).2.1
  simp only [evidence, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨n, met⟩
    have ord : Ordered (b.query ⟨t, t⟩) l := Classical.byContradiction fun o => n (c.mpr o)
    obtain ⟨-, r, mem, qr, lt⟩ := m.mp met
    obtain ⟨mem, pas⟩ := mem_passages.mp mem
    exact ⟨ord.2, r, mem, pas, qr, lt⟩
  · rintro ⟨ord, r, mem, pas, qr, lt⟩
    have o : Ordered (b.query ⟨t, t⟩) l := ⟨UInt64.le_refl t, ord⟩
    refine ⟨fun i => c.mp i o, m.mpr ⟨⟨UInt64.le_refl t, fun x mx => ?_⟩, r, ?_, qr, lt⟩⟩
    · exact ord x (mem_passages.mp mx).1
    · exact mem_passages.mpr ⟨mem, pas⟩

/-- The reading is favorable exactly when the received record has an assignment of times and
every assignment puts a qualifying passage before the instruction. -/
theorem evidence_iff (b : Binding) (t : UInt64) (l : List Report) :
    evidence b t l = true ↔ Evident (b.query ⟨t, t⟩) l := by
  rw [evidence_bounds]
  constructor
  · rintro ⟨ord, r, mem, pas, qr, lt⟩
    refine ⟨(admissible_iff _ l true).mpr ⟨UInt64.le_refl t, ord⟩, fun w a => ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_index mem
    refine ⟨k, hk, pas, qr, .inl ?_⟩
    exact UInt64.lt_of_le_of_lt (a.2.1 k hk).2 (UInt64.lt_of_lt_of_le lt a.1.1)
  · rintro ⟨ex, all⟩
    have ord := ((admissible_iff _ l true).mp ex).2
    refine ⟨ord, Classical.byContradiction fun none => ?_⟩
    let w : World :=
      ⟨t, fun k => if h : k < l.length then l[k].time.hi else 0, fun _ => false, false⟩
    have a : Admissible (b.query ⟨t, t⟩) l true w := by
      refine ⟨⟨UInt64.le_refl t, UInt64.le_refl t⟩, fun k hk => ?_, fun _ => rfl⟩
      simp only [w, hk, dite_true]
      exact ⟨ord _ (List.getElem_mem hk), UInt64.le_refl _⟩
    obtain ⟨k, hk, pas, qr, pre⟩ := all w a
    have time : w.time k = l[k].time.hi := by simp [w, hk]
    rcases pre with lt | ⟨-, f⟩
    · rw [time] at lt
      exact none ⟨l[k], List.getElem_mem hk, pas, qr, lt⟩
    · exact absurd f (by simp [w])

/-- The reading is favorable exactly when the specification's answer for all received reports is
not inconsistent and its answer for the received passage reports is met. -/
theorem evidence_answers (b : Binding) (t : UInt64) (l : List Report) :
    evidence b t l = true ↔ ¬ Answers (b.query ⟨t, t⟩) l true .inconsistent ∧
      Answers (b.query ⟨t, t⟩) (passages l) true .met := by
  rw [← classify_iff, ← classify_iff]
  simp [evidence]

/-- The completeness flag does not change a met answer, so a missing observation never gives
one. -/
theorem incomplete_met (q : Query) (l : List Report) :
    classify q l false = .met ↔ classify q l true = .met := by
  rw [(classify_bounds q l false).2.1, (classify_bounds q l true).2.1]

/-- The reading of calls with completeness flag false is the same. -/
theorem evidence_incomplete (b : Binding) (t : UInt64) (l : List Report) :
    (classify (b.query ⟨t, t⟩) l false != .inconsistent &&
      classify (b.query ⟨t, t⟩) (passages l) false == .met) = evidence b t l := by
  have i : classify (b.query ⟨t, t⟩) l false = .inconsistent ↔
      classify (b.query ⟨t, t⟩) l true = .inconsistent := by
    rw [(classify_bounds _ l false).1, (classify_bounds _ l true).1]
  have m := incomplete_met (b.query ⟨t, t⟩) (passages l)
  rw [Bool.eq_iff_iff]
  simp only [evidence, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, i, m]

/-! The crossing model's passage requirement. -/

/-- A report projects to the plan's passage exactly when it is a passage that qualifies. -/
theorem project_passed {q : Query} {p : Plan} (m : Matches q p) (r : Report) :
    project p r = .observed (.passed p.behind p.crossing.point) ↔
      r.sighting = .passage ∧ r.Qualifies q := by
  have c := project_condition m r
  cases hs : r.sighting with
  | turn => simp [project, hs]
  | passage =>
    have nt : project p r ≠ .observed (.observedTurn p.behind) := by simp [project, hs]
    simp only [true_and]
    constructor
    · intro e
      exact c.mp (.inl e)
    · intro qr
      rcases c.mpr qr with e | e
      · exact e
      · exact absurd e nt

/-- The plan's passage is in the history before the query's entry exactly when a qualifying
passage ends before the entry interval begins. -/
theorem passed_mem_history {q : Query} {p : Plan} (m : Matches q p) (l : List Report) :
    Event.observed (.passed p.behind p.crossing.point) ∈ history p q l ↔
      ∃ r ∈ l, r.sighting = .passage ∧ r.Qualifies q ∧ r.time.hi < q.entry.lo := by
  unfold history
  simp only [List.mem_map, mem_newestFirst, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨mem, lt⟩, e⟩
    obtain ⟨s, qr⟩ := (project_passed m r).mp e
    exact ⟨r, mem, s, qr, lt⟩
  · rintro ⟨r, mem, s, qr, lt⟩
    exact ⟨r, ⟨mem, lt⟩, (project_passed m r).mpr ⟨s, qr⟩⟩

/-- For a matching plan, the reading is favorable exactly when every received interval is
ordered and the plan's passage is in the projected history before the issue tick. -/
theorem evidence_history {b : Binding} {t : UInt64} {p : Plan} (m : Matches (b.query ⟨t, t⟩) p)
    (l : List Report) :
    evidence b t l = true ↔ (∀ r ∈ l, r.time.lo ≤ r.time.hi) ∧
      Event.observed (.passed p.behind p.crossing.point) ∈ history p (b.query ⟨t, t⟩) l := by
  rw [evidence_bounds, passed_mem_history m]
  exact Iff.rfl

/-- A favorable reading meets the passage requirement of `Demos.ATC.Policy.Allows` for a crossing
on any history that holds the plan's passage event if the projected history does, so the policy
allows the crossing when its other requirements hold. -/
theorem grant {a : Airport} {p : Plan} {b : Binding} {t : UInt64} {l : List Report}
    {h : History} {c : Crossing} {conditional : Bool} (m : Matches (b.query ⟨t, t⟩) p)
    (ev : evidence b t l = true)
    (sub : Event.observed (.passed p.behind p.crossing.point) ∈ history p (b.query ⟨t, t⟩) l →
      Event.observed (.passed p.behind p.crossing.point) ∈ h)
    (sup : Policy.Supported a p h) (ex : FAA.Explicit p c conditional)
    (co : FAA.Coordinated p h) (rb : ¬ FAA.ReadbackDue p h) (iss : ¬ Policy.Issued p h)
    (rs : ¬ Policy.Reserved h) :
    Policy.Allows a p h (.cross c conditional) := by
  unfold Policy.Allows
  exact ⟨sup, ex, co, sub ((evidence_history m l).mp ev).2, rb, iss, rs⟩

/-- Under the policy's other requirements, on a history that holds the plan's passage event
exactly when the projected history does, the policy allows the crossing exactly when the reading
is favorable, for a received record whose intervals are ordered. -/
theorem allows_iff {a : Airport} {p : Plan} {b : Binding} {t : UInt64} {l : List Report}
    {h : History} {c : Crossing} {conditional : Bool} (m : Matches (b.query ⟨t, t⟩) p)
    (ord : ∀ r ∈ l, r.time.lo ≤ r.time.hi)
    (same : Event.observed (.passed p.behind p.crossing.point) ∈ h ↔
      Event.observed (.passed p.behind p.crossing.point) ∈ history p (b.query ⟨t, t⟩) l)
    (sup : Policy.Supported a p h) (ex : FAA.Explicit p c conditional)
    (co : FAA.Coordinated p h) (rb : ¬ FAA.ReadbackDue p h) (iss : ¬ Policy.Issued p h)
    (rs : ¬ Policy.Reserved h) :
    Policy.Allows a p h (.cross c conditional) ↔ evidence b t l = true := by
  constructor
  · rintro ⟨-, -, -, pa, -⟩
    exact (evidence_history m l).mpr ⟨ord, same.mp pa⟩
  · intro ev
    exact grant m ev same.mpr sup ex co rb iss rs

/-! The stream. -/

/-- `atIssue` returns the tick of the stream's first issue marker and the reports before it. -/
theorem atIssue_iff (s : List Item) (t : UInt64) (l : List Report) :
    atIssue s = some (t, l) ↔ ∃ pre post, s = pre ++ .issue t :: post ∧
      (∀ u, Item.issue u ∉ pre) ∧ l = reports pre := by
  induction s generalizing l with
  | nil => simp [atIssue]
  | cons i s ih =>
    cases i with
    | report r k =>
      constructor
      · intro h
        simp only [atIssue] at h
        cases hs : atIssue s with
        | none => simp [hs] at h
        | some y =>
          obtain ⟨y₁, y₂⟩ := y
          simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨pre, post, e, n, rfl⟩ := (ih y₂).mp hs
          refine ⟨.report r k :: pre, post, by simp [e], fun u mu => ?_, by simp [reports]⟩
          rcases List.mem_cons.mp mu with x | x
          · cases x
          · exact n u x
      · rintro ⟨pre, post, e, n, rfl⟩
        cases pre with
        | nil => simp at e
        | cons x pre =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have rest : atIssue (pre ++ .issue t :: post) = some (t, reports pre) :=
            (ih _).mpr ⟨pre, post, rfl, fun u mu => n u (List.mem_cons_of_mem _ mu), rfl⟩
          simp [atIssue, rest, reports]
    | issue u =>
      constructor
      · intro h
        simp only [atIssue, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], s, rfl, by simp, rfl⟩
      · rintro ⟨pre, post, e, n, rfl⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Item.issue.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rfl
        | cons x pre =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, -⟩ := e
          exact (n u (List.mem_cons.mpr (.inl rfl))).elim
    | entry v =>
      constructor
      · intro h
        simp only [atIssue] at h
        obtain ⟨pre, post, e, n, rfl⟩ := (ih l).mp h
        refine ⟨.entry v :: pre, post, by simp [e], fun u mu => ?_, by simp [reports]⟩
        rcases List.mem_cons.mp mu with x | x
        · cases x
        · exact n u x
      · rintro ⟨pre, post, e, n, rfl⟩
        cases pre with
        | nil => simp at e
        | cons x pre =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          simp only [atIssue]
          exact (ih _).mpr ⟨pre, post, rfl, fun u mu => n u (List.mem_cons_of_mem _ mu),
            by simp [reports]⟩

/-- `entryOf` returns the interval of the stream's first entry marker. -/
theorem entryOf_iff (s : List Item) (e : Interval) :
    entryOf s = some e ↔ ∃ pre post, s = pre ++ .entry e :: post ∧ ∀ i, Item.entry i ∉ pre := by
  induction s with
  | nil => simp [entryOf]
  | cons i s ih =>
    cases i with
    | entry v =>
      constructor
      · intro h
        simp only [entryOf, Option.some.injEq] at h
        subst h
        exact ⟨[], s, rfl, by simp⟩
      · rintro ⟨pre, post, x, n⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Item.entry.injEq] at x
          obtain ⟨rfl, -⟩ := x
          rfl
        | cons y pre =>
          simp only [List.cons_append, List.cons.injEq] at x
          obtain ⟨rfl, -⟩ := x
          exact (n v (List.mem_cons.mpr (.inl rfl))).elim
    | report r k =>
      constructor
      · intro h
        obtain ⟨pre, post, x, n⟩ := ih.mp h
        refine ⟨.report r k :: pre, post, by simp [x], fun i mi => ?_⟩
        rcases List.mem_cons.mp mi with y | y
        · cases y
        · exact n i y
      · rintro ⟨pre, post, x, n⟩
        cases pre with
        | nil => simp at x
        | cons y pre =>
          simp only [List.cons_append, List.cons.injEq] at x
          obtain ⟨rfl, rfl⟩ := x
          exact ih.mpr ⟨pre, post, rfl, fun i mi => n i (List.mem_cons_of_mem _ mi)⟩
    | issue u =>
      constructor
      · intro h
        obtain ⟨pre, post, x, n⟩ := ih.mp h
        refine ⟨.issue u :: pre, post, by simp [x], fun i mi => ?_⟩
        rcases List.mem_cons.mp mi with y | y
        · cases y
        · exact n i y
      · rintro ⟨pre, post, x, n⟩
        cases pre with
        | nil => simp at x
        | cons y pre =>
          simp only [List.cons_append, List.cons.injEq] at x
          obtain ⟨rfl, rfl⟩ := x
          exact ih.mpr ⟨pre, post, rfl, fun i mi => n i (List.mem_cons_of_mem _ mi)⟩

/-- The reading at issue is the reading of the reports before the issue marker at its tick. -/
theorem issueFinding_eq (b : Binding) {s : List Item} {t : UInt64} {l : List Report}
    (iss : atIssue s = some (t, l)) : issueFinding b s = some (evidence b t l) := by
  simp [issueFinding, iss]

theorem atIssue_append {s : List Item} {x : UInt64 × List Report} (h : atIssue s = some x)
    (more : List Item) : atIssue (s ++ more) = some x := by
  induction s generalizing x with
  | nil => simp [atIssue] at h
  | cons i s ih =>
    cases i with
    | report r k =>
      simp only [atIssue, List.cons_append] at h ⊢
      cases hs : atIssue s with
      | none => simp [hs] at h
      | some y =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        rw [ih hs]
        simp [h]
    | issue t => simpa [atIssue] using h
    | entry e =>
      simp only [atIssue, List.cons_append] at h ⊢
      exact ih h

/-- The reading at issue depends only on the stream before the issue marker: every extension of
a stream that holds the marker keeps it. -/
theorem issue_stable (b : Binding) {s : List Item} (h : (atIssue s).isSome) (more : List Item) :
    issueFinding b (s ++ more) = issueFinding b s := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  simp only [issueFinding, atIssue_append hx, hx]

theorem reports_append (s more : List Item) : reports (s ++ more) = reports s ++ reports more := by
  induction s with
  | nil => rfl
  | cons i s ih => cases i <;> simp [reports, ih]

theorem atIssue_reports {s : List Item} {t : UInt64} {l : List Report}
    (h : atIssue s = some (t, l)) : ∀ r ∈ l, r ∈ reports s := by
  induction s generalizing l with
  | nil => simp [atIssue] at h
  | cons i s ih =>
    cases i with
    | report r k =>
      simp only [atIssue] at h
      cases hs : atIssue s with
      | none => simp [hs] at h
      | some y =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        obtain ⟨y₁, y₂⟩ := y
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro x mx
        rcases List.mem_cons.mp mx with e | e
        · simp [reports, e]
        · simp [reports, ih hs x e]
    | issue t' =>
      simp only [atIssue, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp
    | entry e =>
      simp only [atIssue] at h
      intro x mx
      simp [reports, ih h x mx]

/-- The physical answer is the specification's answer for every report of the stream, with the
entry's interval and the supplied completeness flag. -/
theorem physical_iff (b : Binding) (complete : Bool) (s : List Item) (st : Status) :
    physical b complete s = some st ↔
      ∃ e, entryOf s = some e ∧ Answers (b.query e) (reports s) complete st := by
  unfold physical
  cases entryOf s with
  | none => simp
  | some e => simp [classify_iff]

/-- A favorable reading at issue gives a met physical answer on every extension of the stream
whose entry interval begins no earlier than the issue tick and whose record is consistent, with
the same binding and either completeness flag. -/
theorem favorable_met {b : Binding} {s more : List Item} {t : UInt64} {l : List Report}
    {e : Interval} {complete : Bool} (iss : atIssue s = some (t, l))
    (ev : evidence b t l = true) (en : entryOf (s ++ more) = some e) (late : t ≤ e.lo)
    (cons : physical b complete (s ++ more) ≠ some .inconsistent) :
    physical b complete (s ++ more) = some .met := by
  unfold physical at cons ⊢
  rw [en] at cons ⊢
  simp only [Option.map_some, ne_eq, Option.some.injEq] at cons ⊢
  obtain ⟨-, r, mem, -, qr, lt⟩ := (evidence_bounds b t l).mp ev
  have bounds := classify_bounds (b.query e) (reports (s ++ more)) complete
  have ord : Ordered (b.query e) (reports (s ++ more)) :=
    Classical.byContradiction fun n => cons (bounds.1.mpr n)
  refine bounds.2.1.mpr ⟨ord, r, ?_, qr, UInt64.lt_of_lt_of_le lt late⟩
  rw [reports_append]
  exact List.mem_append_left _ (atIssue_reports iss r mem)

end Demos.ATC.Marking.Receipt
