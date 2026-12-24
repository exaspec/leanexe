module

public import Demos.ATC.MarkingSpec
public import Demos.ATC.Refinement

@[expose] public section

/-! The reducer of the physical crossing test.  A fold over the reports keeps three flags: some
supplied interval is inverted, some matching report ends before the entry interval begins, and
some matching report begins no later than the entry interval ends.  The conclusion reads them
with the entry interval and the caller's completeness.  Every step compares words and computes
none. -/

namespace Demos.ATC.Marking

/-- The report matches the designated departure, runway, and, for a passage, point. -/
def Report.qualifies (q : Query) (r : Report) : Bool :=
  r.operation == q.operation && r.airport == q.airport && r.strip == q.strip &&
    (r.sighting == .turn || r.point == q.point)

/-- `inverted`: some report's interval is inverted.  `sure`: some matching report ends before the
entry interval begins.  `possible`: some matching report begins no later than the entry interval
ends. -/
structure Acc where
  inverted : Bool := false
  sure : Bool := false
  possible : Bool := false
  deriving DecidableEq, Repr

def Acc.absorb (q : Query) (a : Acc) (r : Report) : Acc :=
  ⟨a.inverted || decide (r.time.hi < r.time.lo),
    a.sure || (r.qualifies q && decide (r.time.hi < q.entry.lo)),
    a.possible || (r.qualifies q && decide (r.time.lo ≤ q.entry.hi))⟩

def Acc.finish (entry : Interval) (a : Acc) (complete : Bool) : Status :=
  if a.inverted || decide (entry.hi < entry.lo) then .inconsistent
  else if a.sure then .met
  else if complete && !a.possible then .failed
  else .unknown

/-- The answer of the reducer for a record. -/
def classify (q : Query) (l : List Report) (complete : Bool) : Status :=
  (l.foldl (Acc.absorb q) {}).finish q.entry complete

/-! The fold. -/

theorem qualifies_iff (q : Query) (r : Report) : r.qualifies q = true ↔ r.Qualifies q := by
  simp [Report.qualifies, Report.Qualifies, and_assoc]

theorem foldl_absorb (q : Query) (l : List Report) (a : Acc) :
    l.foldl (Acc.absorb q) a =
      ⟨a.inverted || l.any (fun r => decide (r.time.hi < r.time.lo)),
        a.sure || l.any (fun r => r.qualifies q && decide (r.time.hi < q.entry.lo)),
        a.possible || l.any (fun r => r.qualifies q && decide (r.time.lo ≤ q.entry.hi))⟩ := by
  induction l generalizing a with
  | nil => simp
  | cons r l ih =>
    simp only [List.foldl_cons, ih, Acc.absorb, List.any_cons, Bool.or_assoc]

/-- The three flags after a record. -/
theorem fold_spec (q : Query) (l : List Report) :
    ((l.foldl (Acc.absorb q) {}).inverted = true ↔ ∃ r ∈ l, r.time.hi < r.time.lo) ∧
    ((l.foldl (Acc.absorb q) {}).sure = true ↔
      ∃ r ∈ l, r.Qualifies q ∧ r.time.hi < q.entry.lo) ∧
    ((l.foldl (Acc.absorb q) {}).possible = true ↔
      ∃ r ∈ l, r.Qualifies q ∧ r.time.lo ≤ q.entry.hi) := by
  rw [foldl_absorb]
  simp [List.any_eq_true, qualifies_iff]

/-! Assignments. -/

/-- Every supplied interval is ordered. -/
def Ordered (q : Query) (l : List Report) : Prop :=
  q.entry.lo ≤ q.entry.hi ∧ ∀ r ∈ l, r.time.lo ≤ r.time.hi

theorem mem_index {l : List Report} {r : Report} (m : r ∈ l) : ∃ k, ∃ hk : k < l.length, l[k] = r :=
  List.mem_iff_getElem.mp m

/-- An assignment exists exactly when every supplied interval is ordered. -/
theorem admissible_iff (q : Query) (l : List Report) (complete : Bool) :
    (∃ w, Admissible q l complete w) ↔ Ordered q l := by
  constructor
  · rintro ⟨w, ⟨lo, hi⟩, times, -⟩
    refine ⟨UInt64.le_trans lo hi, fun r m => ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_index m
    obtain ⟨a, b⟩ := times k hk
    exact UInt64.le_trans a b
  · rintro ⟨e, all⟩
    refine ⟨⟨q.entry.lo, fun k => (l[k]?.getD ⟨.turn, 0, 0, 0, 0, ⟨0, 0⟩⟩).time.lo,
      fun _ => false, false⟩, ⟨UInt64.le_refl _, e⟩, fun k hk => ?_, fun _ => rfl⟩
    simp only [List.getElem?_eq_getElem hk, Option.getD_some]
    exact ⟨UInt64.le_refl _, all _ (List.getElem_mem hk)⟩

/-- Every assignment holds exactly when some matching report ends before the entry interval
begins. -/
theorem always_iff {q : Query} {l : List Report} {complete : Bool} (ord : Ordered q l) :
    (∀ w, Admissible q l complete w → Holds q l w) ↔
      ∃ r ∈ l, r.Qualifies q ∧ r.time.hi < q.entry.lo := by
  constructor
  · intro all
    refine Classical.byContradiction fun none => ?_
    have late : ∀ k (hk : k < l.length), l[k].Qualifies q → q.entry.lo ≤ l[k].time.hi :=
      fun k hk m => UInt64.not_lt.mp fun lt => none ⟨l[k], List.getElem_mem hk, m, lt⟩
    let w : World := ⟨q.entry.lo, fun k => (l[k]?.getD ⟨.turn, 0, 0, 0, 0, ⟨0, 0⟩⟩).time.hi,
      fun _ => false, false⟩
    have adm : Admissible q l complete w := by
      refine ⟨⟨UInt64.le_refl _, ord.1⟩, fun k hk => ?_, fun _ => rfl⟩
      simp only [w, List.getElem?_eq_getElem hk, Option.getD_some]
      exact ⟨ord.2 _ (List.getElem_mem hk), UInt64.le_refl _⟩
    rcases all w adm with miss | ⟨k, hk, m, pre⟩
    · cases miss
    · simp only [w, List.getElem?_eq_getElem hk, Option.getD_some, Precedes] at pre
      rcases pre with lt | ⟨-, f⟩
      · exact absurd (late k hk m) (UInt64.not_le.mpr lt)
      · cases f
  · rintro ⟨r, mem, m, lt⟩ w ⟨⟨elo, -⟩, times, -⟩
    obtain ⟨k, hk, rfl⟩ := mem_index mem
    exact .inr ⟨k, hk, m, .inl (UInt64.lt_of_le_of_lt (times k hk).2
      (UInt64.lt_of_lt_of_le lt elo))⟩

/-- Some assignment holds exactly when the record may be incomplete or some matching report
begins no later than the entry interval ends. -/
theorem sometimes_iff {q : Query} {l : List Report} {complete : Bool} (ord : Ordered q l) :
    (∃ w, Admissible q l complete w ∧ Holds q l w) ↔
      complete = false ∨ ∃ r ∈ l, r.Qualifies q ∧ r.time.lo ≤ q.entry.hi := by
  constructor
  · rintro ⟨w, ⟨⟨-, ehi⟩, times, miss⟩, missing | ⟨k, hk, m, pre⟩⟩
    · cases complete
      · exact .inl rfl
      · rw [miss rfl] at missing
        cases missing
    · refine .inr ⟨l[k], List.getElem_mem hk, m, ?_⟩
      have le : w.time k ≤ w.entry := by
        rcases pre with lt | ⟨eq, -⟩
        · exact UInt64.le_of_lt lt
        · exact UInt64.le_of_eq eq
      exact UInt64.le_trans (times k hk).1 (UInt64.le_trans le ehi)
  · rintro (incomplete | ⟨r, mem, m, le⟩)
    · refine ⟨⟨q.entry.lo, fun k => (l[k]?.getD ⟨.turn, 0, 0, 0, 0, ⟨0, 0⟩⟩).time.lo,
        fun _ => false, true⟩, ⟨⟨UInt64.le_refl _, ord.1⟩, fun k hk => ?_, ?_⟩, .inl rfl⟩
      · simp only [List.getElem?_eq_getElem hk, Option.getD_some]
        exact ⟨UInt64.le_refl _, ord.2 _ (List.getElem_mem hk)⟩
      · intro c
        rw [incomplete] at c
        cases c
    · obtain ⟨k, hk, rfl⟩ := mem_index mem
      refine ⟨⟨q.entry.hi, fun j => (l[j]?.getD ⟨.turn, 0, 0, 0, 0, ⟨0, 0⟩⟩).time.lo,
        fun _ => true, false⟩, ⟨⟨ord.1, UInt64.le_refl _⟩, fun j hj => ?_, fun _ => rfl⟩,
        .inr ⟨k, hk, m, ?_⟩⟩
      · simp only [List.getElem?_eq_getElem hj, Option.getD_some]
        exact ⟨UInt64.le_refl _, ord.2 _ (List.getElem_mem hj)⟩
      · simp only [Precedes, List.getElem?_eq_getElem hk, Option.getD_some, and_true]
        exact UInt64.lt_or_eq_of_le le

/-! The reducer and the specification. -/

/-- The reducer's answer in terms of the intervals: inconsistent when some interval is inverted,
met when some matching report ends before the entry interval begins, failed when the record is
complete and every matching report begins after the entry interval ends, and unknown
otherwise. -/
theorem classify_bounds (q : Query) (l : List Report) (complete : Bool) :
    (classify q l complete = .inconsistent ↔ ¬ Ordered q l) ∧
    (classify q l complete = .met ↔
      Ordered q l ∧ ∃ r ∈ l, r.Qualifies q ∧ r.time.hi < q.entry.lo) ∧
    (classify q l complete = .failed ↔ Ordered q l ∧ complete = true ∧
      ∀ r ∈ l, r.Qualifies q → q.entry.hi < r.time.lo) ∧
    (classify q l complete = .unknown ↔ Ordered q l ∧
      (¬ ∃ r ∈ l, r.Qualifies q ∧ r.time.hi < q.entry.lo) ∧
      (complete = false ∨ ∃ r ∈ l, r.Qualifies q ∧ r.time.lo ≤ q.entry.hi)) := by
  obtain ⟨inv, sure, poss⟩ := fold_spec q l
  have ord : Ordered q l ↔ ¬ ((l.foldl (Acc.absorb q) {}).inverted ||
      decide (q.entry.hi < q.entry.lo)) = true := by
    simp only [Bool.or_eq_true, inv, decide_eq_true_eq, not_or, Ordered, not_exists, not_and,
      UInt64.not_lt]
    constructor
    · rintro ⟨e, all⟩
      exact ⟨fun r m => all r m, e⟩
    · rintro ⟨all, e⟩
      exact ⟨e, fun r m => all r m⟩
  have none_iff : (¬ ∃ r ∈ l, r.Qualifies q ∧ r.time.lo ≤ q.entry.hi) ↔
      ∀ r ∈ l, r.Qualifies q → q.entry.hi < r.time.lo := by
    simp only [not_exists, not_and, UInt64.not_le]
  have link : ((l.foldl (Acc.absorb q) {}).inverted || decide (q.entry.hi < q.entry.lo)) = false →
      (l.foldl (Acc.absorb q) {}).sure = true → (l.foldl (Acc.absorb q) {}).possible = true := by
    intro b su
    have o := ord.mpr (by rw [b]; simp)
    obtain ⟨r, mem, qr, lt⟩ := sure.mp su
    exact poss.mpr ⟨r, mem, qr, UInt64.le_trans (o.2 r mem)
      (UInt64.le_trans (UInt64.le_of_lt lt) o.1)⟩
  unfold classify Acc.finish
  rw [ord, none_iff.symm, ← sure, ← poss]
  generalize ((l.foldl (Acc.absorb q) {}).inverted || decide (q.entry.hi < q.entry.lo)) = bad
    at link ⊢
  generalize (l.foldl (Acc.absorb q) {}).sure = s at link ⊢
  generalize (l.foldl (Acc.absorb q) {}).possible = p at link ⊢
  cases bad <;> cases s <;> cases p <;> cases complete <;> simp_all

/-- The reducer's answer is the specification's, for every answer. -/
theorem classify_iff (q : Query) (l : List Report) (complete : Bool) (st : Status) :
    classify q l complete = st ↔ Answers q l complete st := by
  obtain ⟨bi, bm, bf, bu⟩ := classify_bounds q l complete
  by_cases ord : Ordered q l
  · have adm : ∃ w, Admissible q l complete w := (admissible_iff q l complete).mpr ord
    have always := always_iff (complete := complete) ord
    have some := sometimes_iff (complete := complete) ord
    have never : (∀ w, Admissible q l complete w → ¬ Holds q l w) ↔
        ¬ ∃ w, Admissible q l complete w ∧ Holds q l w := by
      constructor
      · rintro all ⟨w, a, h⟩
        exact all w a h
      · intro n w a h
        exact n ⟨w, a, h⟩
    have counter : (∃ w, Admissible q l complete w ∧ ¬ Holds q l w) ↔
        ¬ ∀ w, Admissible q l complete w → Holds q l w := by
      constructor
      · rintro ⟨w, a, h⟩ all
        exact h (all w a)
      · intro n
        refine Classical.byContradiction fun c => n fun w a => ?_
        exact Classical.byContradiction fun h => c ⟨w, a, h⟩
    cases st <;> simp only [Answers]
    · rw [bm, always]
      exact ⟨fun ⟨_, e⟩ => ⟨adm, e⟩, fun ⟨_, e⟩ => ⟨ord, e⟩⟩
    · rw [bf, never, some]
      constructor
      · rintro ⟨-, c, all⟩
        refine ⟨c, adm, ?_⟩
        rintro (f | ⟨r, mem, m, le⟩)
        · rw [c] at f
          cases f
        · exact absurd le (UInt64.not_le.mpr (all r mem m))
      · rintro ⟨c, -, n⟩
        refine ⟨ord, c, fun r mem m => UInt64.not_le.mp fun le => n (.inr ⟨r, mem, m, le⟩)⟩
    · rw [bu, some, counter, always]
      exact ⟨fun ⟨_, n, s⟩ => ⟨s, n⟩, fun ⟨s, n⟩ => ⟨ord, n, s⟩⟩
    · rw [bi]
      exact ⟨fun n => absurd ord n, fun n => absurd adm n⟩
  · have none : ¬ ∃ w, Admissible q l complete w := fun e =>
      ord ((admissible_iff q l complete).mp e)
    cases st <;> simp only [Answers]
    · rw [bm]
      exact ⟨fun ⟨o, _⟩ => absurd o ord, fun ⟨e, _⟩ => absurd e none⟩
    · rw [bf]
      exact ⟨fun ⟨o, _⟩ => absurd o ord, fun ⟨_, e, _⟩ => absurd e none⟩
    · rw [bu]
      exact ⟨fun ⟨o, _⟩ => absurd o ord, fun ⟨⟨w, a, _⟩, _⟩ => absurd ⟨w, a⟩ none⟩
    · rw [bi]
      exact ⟨fun _ => none, fun _ => ord⟩

/-- A consistent record has an assignment of times. -/
theorem consistent_witness {q : Query} {l : List Report} {complete : Bool}
    (c : classify q l complete ≠ .inconsistent) : ∃ w, Admissible q l complete w :=
  Classical.byContradiction fun n => c ((classify_iff q l complete .inconsistent).mpr n)

/-- An unknown answer has an assignment in which the condition holds and one in which it fails. -/
theorem unknown_witnesses {q : Query} {l : List Report} {complete : Bool}
    (u : classify q l complete = .unknown) :
    (∃ w, Admissible q l complete w ∧ Holds q l w) ∧
      ∃ w, Admissible q l complete w ∧ ¬ Holds q l w :=
  (classify_iff q l complete .unknown).mp u

/-- An inverted interval of any supplied report, related or not, makes the record
inconsistent. -/
theorem inverted_inconsistent {q : Query} {l : List Report} {r : Report} (mem : r ∈ l)
    (inv : r.time.hi < r.time.lo) (complete : Bool) : classify q l complete = .inconsistent :=
  (classify_bounds q l complete).1.mpr fun ⟨_, all⟩ =>
    absurd (all r mem) (UInt64.not_le.mpr inv)

/-! Records. -/

/-- The answer depends only on which reports the record holds: repeated reports and their order
change nothing. -/
theorem classify_congr {q : Query} {l l' : List Report} (same : ∀ r, r ∈ l ↔ r ∈ l')
    (complete : Bool) : classify q l complete = classify q l' complete := by
  unfold classify
  rw [foldl_absorb, foldl_absorb]
  have any : ∀ (f : Report → Bool), l.any f = l'.any f := by
    intro f
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, same]
  rw [any, any, any]

/-- Late reports with ordered intervals keep a met answer. -/
theorem met_kept {q : Query} {l : List Report} {complete : Bool}
    (met : classify q l complete = .met) {l' : List Report}
    (ok : ∀ r ∈ l', r.time.lo ≤ r.time.hi) (complete' : Bool) :
    classify q (l ++ l') complete' = .met := by
  obtain ⟨⟨e, all⟩, r, mem, m, lt⟩ := (classify_bounds q l complete).2.1.mp met
  refine (classify_bounds q (l ++ l') complete').2.1.mpr ⟨⟨e, fun x mx => ?_⟩, r,
    List.mem_append_left _ mem, m, lt⟩
  rcases List.mem_append.mp mx with a | b
  · exact all x a
  · exact ok x b

/-! The ordered case and the crossing model. -/

theorem runwayOf_inj {a s a' s' : UInt64} : runwayOf a s = runwayOf a' s' ↔ a = a' ∧ s = s' := by
  simp [runwayOf, UInt64.toNat_inj]

theorem mem_insertNewest (r x : Report) (l : List Report) :
    x ∈ insertNewest r l ↔ x = r ∨ x ∈ l := by
  induction l with
  | nil => simp [insertNewest]
  | cons y l ih =>
    unfold insertNewest
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (e | e | m)
        · exact .inr (.inl e)
        · exact .inl e
        · exact .inr (.inr m)
      · rintro (e | e | m)
        · exact .inr (.inl e)
        · exact .inl e
        · exact .inr (.inr m)

theorem mem_newestFirst (x : Report) (l : List Report) : x ∈ newestFirst l ↔ x ∈ l := by
  induction l with
  | nil => simp [newestFirst]
  | cons y l ih =>
    simp only [newestFirst, List.foldr_cons] at ih ⊢
    rw [mem_insertNewest, ih, List.mem_cons]

theorem perm_insertNewest (r : Report) (l : List Report) : (insertNewest r l).Perm (r :: l) := by
  induction l with
  | nil => simp [insertNewest]
  | cons y l ih =>
    unfold insertNewest
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap r y l)

theorem sorted_insertNewest (r : Report) {l : List Report}
    (s : l.Pairwise fun a b => b.time.lo ≤ a.time.lo) :
    (insertNewest r l).Pairwise fun a b => b.time.lo ≤ a.time.lo := by
  induction l with
  | nil => simp [insertNewest]
  | cons y l ih =>
    rw [List.pairwise_cons] at s
    unfold insertNewest
    split
    · rename_i h
      refine List.pairwise_cons.mpr ⟨fun x mx => ?_, List.pairwise_cons.mpr s⟩
      rcases List.mem_cons.mp mx with e | m
      · rw [e]
        exact h
      · exact UInt64.le_trans (s.1 x m) h
    · rename_i h
      refine List.pairwise_cons.mpr ⟨fun x mx => ?_, ih s.2⟩
      rcases (mem_insertNewest r x l).mp mx with e | m
      · rw [e]
        exact UInt64.le_of_lt (UInt64.not_le.mp h)
      · exact s.1 x m

/-- `newestFirst` reorders the reports, each once per occurrence, by descending start of their
intervals. -/
theorem newestFirst_order (l : List Report) :
    (newestFirst l).Perm l ∧ (newestFirst l).Pairwise fun a b => b.time.lo ≤ a.time.lo := by
  induction l with
  | nil => simp [newestFirst]
  | cons y l ih =>
    simp only [newestFirst, List.foldr_cons] at ih ⊢
    exact ⟨(perm_insertNewest y _).trans (ih.1.cons y), sorted_insertNewest y ih.2⟩

/-- The history surely before the entry projects exactly the reports whose intervals end before
the entry's begins, newest first by the start of their intervals.  The history possibly before
it projects the reports whose intervals begin no later than the entry's ends, in the same
order. -/
theorem history_order (p : Plan) (q : Query) (l : List Report) :
    (∃ s : List Report, s.Perm (l.filter fun r => decide (r.time.hi < q.entry.lo)) ∧
      s.Pairwise (fun a b => b.time.lo ≤ a.time.lo) ∧ history p q l = s.map (project p)) ∧
    ∃ s : List Report, s.Perm (l.filter fun r => decide (r.time.lo ≤ q.entry.hi)) ∧
      s.Pairwise (fun a b => b.time.lo ≤ a.time.lo) ∧ possibleHistory p q l = s.map (project p) :=
  ⟨⟨_, (newestFirst_order _).1, (newestFirst_order _).2, rfl⟩,
    ⟨_, (newestFirst_order _).1, (newestFirst_order _).2, rfl⟩⟩

/-- A report's projected event is the plan's passage or turn exactly when the report matches
the query. -/
theorem project_condition {q : Query} {p : Plan} (m : Matches q p) (r : Report) :
    (project p r = .observed (.passed p.behind p.crossing.point) ∨
      project p r = .observed (.observedTurn p.behind)) ↔ r.Qualifies q := by
  obtain ⟨hr, ho, hp⟩ := m
  have behind : p.behind =
      ⟨runwayOf q.airport q.strip, p.behind.aircraft, ⟨q.operation.toNat⟩⟩ := by
    rw [← hr, ← ho]
  rw [behind, hp]
  obtain ⟨s, op, a, st, pt, t⟩ := r
  cases s <;> simp [project, Report.Qualifies, runwayOf, UInt64.toNat_inj] <;> constructor <;>
    intro h <;> simp [h]

/-- `Demos.ATC.FAA.DepartureCondition` on the projected reports that a test selects holds exactly
when a selected report matches the query. -/
theorem condition_filter {q : Query} {p : Plan} (m : Matches q p) (l : List Report)
    (f : Report → Bool) :
    FAA.DepartureCondition p ((newestFirst (l.filter f)).map (project p)) ↔
      ∃ r ∈ l, r.Qualifies q ∧ f r = true := by
  unfold FAA.DepartureCondition
  simp only [List.mem_map, mem_newestFirst, List.mem_filter]
  constructor
  · rintro (⟨r, ⟨mem, sel⟩, e⟩ | ⟨r, ⟨mem, sel⟩, e⟩)
    · exact ⟨r, mem, (project_condition m r).mp (.inl e), sel⟩
    · exact ⟨r, mem, (project_condition m r).mp (.inr e), sel⟩
  · rintro ⟨r, mem, qr, sel⟩
    rcases (project_condition m r).mpr qr with e | e
    · exact .inl ⟨r, ⟨mem, sel⟩, e⟩
    · exact .inr ⟨r, ⟨mem, sel⟩, e⟩

/-- The departure condition on the history surely before the entry holds exactly when a matching
report ends before the entry interval begins. -/
theorem departure_iff {q : Query} {p : Plan} (m : Matches q p) (l : List Report) :
    FAA.DepartureCondition p (history p q l) ↔
      ∃ r ∈ l, r.Qualifies q ∧ r.time.hi < q.entry.lo := by
  unfold history
  rw [condition_filter m]
  simp only [decide_eq_true_eq]

/-- The departure condition on the history possibly before the entry holds exactly when a
matching report begins no later than the entry interval ends. -/
theorem possible_iff {q : Query} {p : Plan} (m : Matches q p) (l : List Report) :
    FAA.DepartureCondition p (possibleHistory p q l) ↔
      ∃ r ∈ l, r.Qualifies q ∧ r.time.lo ≤ q.entry.hi := by
  unfold possibleHistory
  rw [condition_filter m]
  simp only [decide_eq_true_eq]

/-- For every consistent record, the answer in terms of the crossing model: met exactly when the
departure condition holds on the history surely before the entry, failed exactly when the record
is complete and the condition fails on the history possibly before it, and unknown exactly when
the condition fails on the first and the record is incomplete or the condition holds on the
second. -/
theorem intervals {q : Query} {l : List Report} {p : Plan} (m : Matches q p) (ord : Ordered q l)
    (complete : Bool) :
    (classify q l complete = .met ↔ FAA.DepartureCondition p (history p q l)) ∧
    (classify q l complete = .failed ↔
      complete = true ∧ ¬ FAA.DepartureCondition p (possibleHistory p q l)) ∧
    (classify q l complete = .unknown ↔ ¬ FAA.DepartureCondition p (history p q l) ∧
      (complete = false ∨ FAA.DepartureCondition p (possibleHistory p q l))) := by
  obtain ⟨-, bm, bf, bu⟩ := classify_bounds q l complete
  have none : (∀ r ∈ l, r.Qualifies q → q.entry.hi < r.time.lo) ↔
      ¬ ∃ r ∈ l, r.Qualifies q ∧ r.time.lo ≤ q.entry.hi := by
    constructor
    · rintro all ⟨r, mem, qr, le⟩
      exact absurd le (UInt64.not_le.mpr (all r mem qr))
    · intro n r mem qr
      exact UInt64.not_le.mp fun le => n ⟨r, mem, qr, le⟩
  rw [departure_iff m, possible_iff m, bm, bf, bu, none]
  simp only [ord, true_and]

/-- With exact times and no matching report at the entry's time, the departure condition has the
same value on the history surely before the entry and on the history possibly before it. -/
theorem agree {q : Query} {l : List Report} {p : Plan} (m : Matches q p) (ex : Exact q l)
    (sep : Separated q l) :
    FAA.DepartureCondition p (possibleHistory p q l) ↔
      FAA.DepartureCondition p (history p q l) := by
  rw [departure_iff m, possible_iff m]
  constructor
  · rintro ⟨r, mem, qr, le⟩
    refine ⟨r, mem, qr, ?_⟩
    rw [← ex.2 r mem]
    rw [← ex.1] at le
    rcases UInt64.lt_or_eq_of_le le with lt | eq
    · exact lt
    · exact absurd eq (sep r mem qr)
  · rintro ⟨r, mem, qr, lt⟩
    refine ⟨r, mem, qr, ?_⟩
    rw [← ex.1, ex.2 r mem]
    exact UInt64.le_of_lt lt

/-- With exact times and no matching report at the entry's time, the answer is the ordinary
before over the ordered history: met exactly when `Demos.ATC.FAA.DepartureCondition` holds on the
history before the entry, failed for a complete record and unknown for an incomplete one exactly
when it does not. -/
theorem ordered {q : Query} {l : List Report} {p : Plan} (m : Matches q p) (ex : Exact q l)
    (sep : Separated q l) (complete : Bool) :
    (classify q l complete = .met ↔ FAA.DepartureCondition p (history p q l)) ∧
    (complete = true →
      (classify q l complete = .failed ↔ ¬ FAA.DepartureCondition p (history p q l))) ∧
    (complete = false →
      (classify q l complete = .unknown ↔ ¬ FAA.DepartureCondition p (history p q l))) := by
  have ord : Ordered q l :=
    ⟨UInt64.le_of_eq ex.1, fun r mem => UInt64.le_of_eq (ex.2 r mem)⟩
  obtain ⟨bm, bf, bu⟩ := intervals (complete := complete) m ord
  rw [agree m ex sep] at bf bu
  refine ⟨bm, fun c => ?_, fun c => ?_⟩
  · rw [bf]
    simp [c]
  · rw [bu]
    simp [c]

/-- With exact times, a matching report at the entry's time and none earlier leave the order
open: the answer is unknown, complete record or not. -/
theorem tie {q : Query} {l : List Report} (ex : Exact q l)
    (at_ : ∃ r ∈ l, r.Qualifies q ∧ r.time.lo = q.entry.lo)
    (none : ¬ ∃ r ∈ l, r.Qualifies q ∧ r.time.lo < q.entry.lo) (complete : Bool) :
    classify q l complete = .unknown := by
  have ord : Ordered q l :=
    ⟨UInt64.le_of_eq ex.1, fun r mem => UInt64.le_of_eq (ex.2 r mem)⟩
  refine (classify_bounds q l complete).2.2.2.mpr ⟨ord, fun ⟨r, mem, qr, lt⟩ => ?_, ?_⟩
  · exact none ⟨r, mem, qr, (ex.2 r mem) ▸ lt⟩
  · obtain ⟨r, mem, qr, eq⟩ := at_
    exact .inr ⟨r, mem, qr, by rw [eq, ex.1]; exact UInt64.le_refl _⟩

/-- A record whose matching reports are all turns projects no passage of the designated
departure at the crossing point, in either history. -/
theorem no_passage {q : Query} {p : Plan} (m : Matches q p) {l : List Report}
    (turns : ∀ r ∈ l, r.Qualifies q → r.sighting = .turn) :
    Event.observed (.passed p.behind p.crossing.point) ∉ history p q l ∧
      Event.observed (.passed p.behind p.crossing.point) ∉ possibleHistory p q l := by
  have none : ∀ f : Report → Bool, Event.observed (.passed p.behind p.crossing.point) ∉
      (newestFirst (l.filter f)).map (project p) := by
    intro f inh
    simp only [List.mem_map, mem_newestFirst, List.mem_filter] at inh
    obtain ⟨r, ⟨mem, -⟩, e⟩ := inh
    have qr := (project_condition m r).mp (.inl e)
    have t := turns r mem qr
    simp [project, t] at e
  exact ⟨none _, none _⟩

/-- A record whose matching reports are all turns leaves the crossing model's instruction policy
without the passage that it requires: the policy refuses the crossing instruction on the history
surely before the entry with any events before and after it that hold no such passage. -/
theorem passage_absent {q : Query} {p : Plan} (m : Matches q p) {l : List Report}
    (turns : ∀ r ∈ l, r.Qualifies q → r.sighting = .turn) {h₁ h₂ : History}
    (n₁ : Event.observed (.passed p.behind p.crossing.point) ∉ h₁)
    (n₂ : Event.observed (.passed p.behind p.crossing.point) ∉ h₂) (a : Airport) (c : Crossing)
    (conditional : Bool) :
    ¬ Policy.Allows a p (h₁ ++ history p q l ++ h₂) (.cross c conditional) := by
  rintro ⟨-, -, -, passed, -⟩
  simp only [List.mem_append] at passed
  rcases passed with (inh | inh) | inh
  · exact n₁ inh
  · exact (no_passage m turns).1 inh
  · exact n₂ inh

end Demos.ATC.Marking
