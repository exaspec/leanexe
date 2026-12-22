module

public import Demos.ATC.SpecialDutySpec

@[expose] public section

/-! The checks of the three duties and their equivalence with the specification.  `judge` and
`weigh` decide the fact-based checks in closed form, and `answer_iff` with an enumeration of the
admitted cases and a kernel table over every combination of facts makes each equal to `Answer`.
The follow-up monitor folds `advance` over the record from `Phase.waiting`, and `verdict` reads
the phase with the completeness flag. -/

namespace Demos.ATC.SpecialDuty

/-- Three-valued conjunction of facts without conflict. -/
def Fact.and (a b : Fact) : Fact :=
  if a == .no || b == .no then .no else if a == .yes && b == .yes then .yes else .unknown

/-- The duty check. -/
def judge (d : Duty) (f : Delivery Fact) : Code :=
  let second := if d.composite then f.second else .yes
  if f.applicable == .conflict || f.addressed == .conflict || f.first == .conflict ||
      second == .conflict || f.closed == .conflict || f.complete == .conflict then .inconsistent
  else if f.applicable == .no then .outside
  else if f.applicable == .unknown then .unknown
  else
    let s := f.addressed.and (f.first.and second)
    if s == .yes then .met
    else if s == .unknown then .unknown
    else if f.closed == .no then .pending
    else if f.closed == .yes && f.complete == .yes then .failed
    else .unknown

/-- The preference check. -/
def weigh (f : Choice Fact) : Code :=
  if f.context == .conflict || f.extended == .conflict || f.feasible == .conflict ||
      f.issued == .conflict then .inconsistent
  else if f.context == .no || f.extended == .no || f.feasible == .no then .outside
  else if f.context == .yes && f.extended == .yes && f.feasible == .yes then
    (if f.issued == .yes then .met else if f.issued == .no then .failed else .unknown)
  else .unknown

/-- The monitor's phase, words 0 to 2: waiting, cleared, or closed without a clearance. -/
inductive Phase where
  | waiting | cleared | closed
  deriving DecidableEq, Repr

def Luaw.same (a b : Luaw) : Bool :=
  a.plane == b.plane && a.visit == b.visit && a.lane == b.lane && a.instruction == b.instruction

/-- One observation: a matching clearance or closure ends the waiting phase. -/
def advance (d : Luaw) (p : Phase) (n : Note) : Phase :=
  match p with
  | .waiting =>
    if n.about.same d then
      match n.act with
      | .takeoff => .cleared
      | .clearance => .cleared
      | .reminder => .waiting
      | .message => .waiting
      | .closure => .closed
    else .waiting
  | .cleared => .cleared
  | .closed => .closed

def verdict (p : Phase) (complete : Bool) : Code :=
  match p with
  | .waiting => .pending
  | .cleared => .met
  | .closed => if complete then .failed else .unknown

/-- The follow-up check of a record. -/
def monitor (d : Luaw) (l : List Note) (complete : Bool) : Code :=
  verdict (l.foldl (advance d) .waiting) complete

/-! Answers over enumerated cases. -/

/-- The common code of a list, inconsistent for none and unknown for two different ones. -/
def summary : List Code → Code
  | [] => .inconsistent
  | c :: cs => if cs.all (· == c) then c else .unknown

theorem answer_iff {W : Type} {Admits : W → Prop} {outcome : W → Code} (l : List W)
    (mem : ∀ w, w ∈ l ↔ Admits w) (c : Code) :
    Answer Admits outcome c ↔ summary (l.map outcome) = c := by
  cases l with
  | nil =>
    have none : ¬ ∃ w, Admits w := fun ⟨w, a⟩ => by simpa using (mem w).mpr a
    simp only [List.map_nil, summary]
    constructor
    · rintro (⟨-, h⟩ | ⟨e, -⟩ | ⟨-, w, -, a, -⟩)
      · exact h.symm
      · exact absurd e none
      · exact absurd ⟨w, a⟩ none
    · intro h
      exact .inl ⟨none, h.symm⟩
  | cons w ws =>
    have aw : Admits w := (mem w).mp (List.mem_cons.mpr (.inl rfl))
    have key : (ws.map outcome).all (· == outcome w) = true ↔
        ∀ x, Admits x → outcome x = outcome w := by
      simp only [List.all_eq_true, List.mem_map, beq_iff_eq]
      constructor
      · intro h x ax
        rcases List.mem_cons.mp ((mem x).mpr ax) with rfl | m
        · rfl
        · exact h _ ⟨x, m, rfl⟩
      · rintro h _ ⟨x, m, rfl⟩
        exact h x ((mem x).mp (List.mem_cons_of_mem _ m))
    simp only [List.map_cons, summary]
    split
    · rename_i a
      have e := key.mp a
      constructor
      · rintro (⟨n, -⟩ | ⟨-, all⟩ | ⟨-, x, y, ax, ay, ne⟩)
        · exact absurd ⟨w, aw⟩ n
        · exact all w aw
        · exact absurd ((e x ax).trans (e y ay).symm) ne
      · intro h
        exact .inr (.inl ⟨⟨w, aw⟩, fun x ax => (e x ax).trans h⟩)
    · rename_i a
      have e : ¬ ∀ x, Admits x → outcome x = outcome w := fun e => a (key.mpr e)
      have ⟨x, ax, ne⟩ : ∃ x, Admits x ∧ outcome x ≠ outcome w :=
        Classical.byContradiction fun n => e fun x ax =>
          Classical.byContradiction fun h => n ⟨x, ax, h⟩
      constructor
      · rintro (⟨n, -⟩ | ⟨-, all⟩ | ⟨h, -⟩)
        · exact absurd ⟨w, aw⟩ n
        · exact absurd ((all x ax).trans (all w aw).symm) ne
        · exact h.symm
      · intro h
        exact .inr (.inr ⟨h.symm, x, w, ax, aw, ne⟩)

def Fact.values : Fact → List Bool
  | .unknown => [true, false]
  | .yes => [true]
  | .no => [false]
  | .conflict => []

theorem Fact.mem_values (f : Fact) (b : Bool) : b ∈ f.values ↔ f.Admits b := by
  cases f <;> cases b <;> simp [Fact.values, Fact.Admits]

def Fact.all : List Fact := [.unknown, .yes, .no, .conflict]

theorem Fact.mem_all (f : Fact) : f ∈ Fact.all := by cases f <;> simp [Fact.all]

def Duty.all : List Duty := [.ground, .avoid, .altitude, .caution, .landContact, .holdReason]

theorem Duty.mem_all (d : Duty) : d ∈ Duty.all := by cases d <;> simp [Duty.all]

/-- The admitted cases of a duty's facts. -/
def Delivery.cases (d : Duty) (f : Delivery Fact) : List (Delivery Bool) :=
  f.applicable.values.flatMap fun a => f.addressed.values.flatMap fun m =>
    f.first.values.flatMap fun i =>
      (if d.composite then f.second.values else [true, false]).flatMap fun j =>
        f.closed.values.flatMap fun c => f.complete.values.map fun k => ⟨a, m, i, j, c, k⟩

theorem Delivery.mem_second (d : Duty) (f : Delivery Fact) (j : Bool) :
    j ∈ (if d.composite then f.second.values else [true, false]) ↔
      (d.composite = true → f.second.Admits j) := by
  cases d.composite <;> cases j <;> simp [Fact.mem_values]

theorem Delivery.mem_cases (d : Duty) (f : Delivery Fact) (w : Delivery Bool) :
    w ∈ Delivery.cases d f ↔ f.Admits d w := by
  simp only [Delivery.cases, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, m, hm, i, hi, j, hj, c, hc, k, hk, rfl⟩
    exact ⟨(Fact.mem_values _ _).mp ha, (Fact.mem_values _ _).mp hm,
      (Fact.mem_values _ _).mp hi, (Delivery.mem_second d f j).mp hj,
      (Fact.mem_values _ _).mp hc, (Fact.mem_values _ _).mp hk⟩
  · rintro ⟨ha, hm, hi, hj, hc, hk⟩
    exact ⟨_, (Fact.mem_values _ _).mpr ha, _, (Fact.mem_values _ _).mpr hm, _,
      (Fact.mem_values _ _).mpr hi, _, (Delivery.mem_second d f _).mpr hj, _,
      (Fact.mem_values _ _).mpr hc, _, (Fact.mem_values _ _).mpr hk, rfl⟩

/-- The admitted cases of a decision's facts. -/
def Choice.cases (f : Choice Fact) : List (Choice Bool) :=
  f.context.values.flatMap fun x => f.extended.values.flatMap fun e =>
    f.feasible.values.flatMap fun p => f.issued.values.map fun i => ⟨x, e, p, i⟩

theorem Choice.mem_cases (f : Choice Fact) (w : Choice Bool) :
    w ∈ Choice.cases f ↔ f.Admits w := by
  simp only [Choice.cases, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, e, he, p, hp, i, hi, rfl⟩
    exact ⟨(Fact.mem_values _ _).mp hx, (Fact.mem_values _ _).mp he,
      (Fact.mem_values _ _).mp hp, (Fact.mem_values _ _).mp hi⟩
  · rintro ⟨hx, he, hp, hi⟩
    exact ⟨_, (Fact.mem_values _ _).mpr hx, _, (Fact.mem_values _ _).mpr he, _,
      (Fact.mem_values _ _).mpr hp, _, (Fact.mem_values _ _).mpr hi, rfl⟩

/-- A test of every duty and every combination of its facts. -/
def everyDelivery (P : Duty → Delivery Fact → Bool) : Bool :=
  Duty.all.all fun d => Fact.all.all fun a => Fact.all.all fun m => Fact.all.all fun i =>
    Fact.all.all fun j => Fact.all.all fun c => Fact.all.all fun k => P d ⟨a, m, i, j, c, k⟩

theorem everyDelivery_spec {P : Duty → Delivery Fact → Bool} (h : everyDelivery P = true)
    (d : Duty) (f : Delivery Fact) : P d f = true := by
  simp only [everyDelivery, List.all_eq_true] at h
  obtain ⟨a, m, i, j, c, k⟩ := f
  exact h d (Duty.mem_all d) a (Fact.mem_all a) m (Fact.mem_all m) i (Fact.mem_all i) j
    (Fact.mem_all j) c (Fact.mem_all c) k (Fact.mem_all k)

/-- A test of every combination of a decision's facts. -/
def everyChoice (P : Choice Fact → Bool) : Bool :=
  Fact.all.all fun x => Fact.all.all fun e => Fact.all.all fun p => Fact.all.all fun i =>
    P ⟨x, e, p, i⟩

theorem everyChoice_spec {P : Choice Fact → Bool} (h : everyChoice P = true) (f : Choice Fact) :
    P f = true := by
  simp only [everyChoice, List.all_eq_true] at h
  obtain ⟨x, e, p, i⟩ := f
  exact h x (Fact.mem_all x) e (Fact.mem_all e) p (Fact.mem_all p) i (Fact.mem_all i)

theorem judge_summary (d : Duty) (f : Delivery Fact) :
    judge d f = summary ((Delivery.cases d f).map (Delivery.outcome d)) := by
  have t : everyDelivery (fun d f =>
      judge d f == summary ((Delivery.cases d f).map (Delivery.outcome d))) = true := by
    decide +kernel
  exact eq_of_beq (everyDelivery_spec t d f)

theorem weigh_summary (f : Choice Fact) :
    weigh f = summary ((Choice.cases f).map Choice.outcome) := by
  have t : everyChoice (fun f => weigh f == summary ((Choice.cases f).map Choice.outcome)) =
      true := by
    decide +kernel
  exact eq_of_beq (everyChoice_spec t f)

/-! The duty and the preference. -/

/-- The duty check gives exactly the specification's answer. -/
theorem judge_iff (d : Duty) (f : Delivery Fact) (c : Code) :
    judge d f = c ↔ Answer (f.Admits d) (Delivery.outcome d) c := by
  rw [answer_iff (Delivery.cases d f) (Delivery.mem_cases d f), judge_summary]

/-- The preference check gives exactly the specification's answer. -/
theorem weigh_iff (f : Choice Fact) (c : Code) :
    weigh f = c ↔ Answer f.Admits Choice.outcome c := by
  rw [answer_iff (Choice.cases f) (Choice.mem_cases f), weigh_summary]

/-- A met duty has an admitted case, and its applicability, its addressing, and each required
item are yes. -/
theorem judge_met (d : Duty) (f : Delivery Fact) :
    judge d f = .met ↔ (∃ w, f.Admits d w) ∧ f.applicable = .yes ∧ f.addressed = .yes ∧
      f.first = .yes ∧ (d.composite = true → f.second = .yes) := by
  have t : everyDelivery (fun d f => (judge d f == .met) ==
      (!(Delivery.cases d f).isEmpty && f.applicable == .yes && f.addressed == .yes &&
        f.first == .yes && (!d.composite || f.second == .yes))) = true := by
    decide +kernel
  have e := eq_of_beq (everyDelivery_spec t d f)
  have ne : (∃ w, f.Admits d w) ↔ (Delivery.cases d f).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    simp only [Delivery.mem_cases]
  rw [ne, ← beq_iff_eq (a := judge d f) (b := .met), e]
  cases d.composite <;> simp [and_assoc]

/-- A failed preference has its context, extended taxi, and feasibility yes and the clearance
not issued, so an unknown feasibility never gives failed. -/
theorem weigh_failed (f : Choice Fact) :
    weigh f = .failed ↔ f.context = .yes ∧ f.extended = .yes ∧ f.feasible = .yes ∧
      f.issued = .no := by
  have t : everyChoice (fun f => (weigh f == .failed) ==
      (f.context == .yes && f.extended == .yes && f.feasible == .yes && f.issued == .no)) =
      true := by
    decide +kernel
  have e := eq_of_beq (everyChoice_spec t f)
  rw [← beq_iff_eq (a := weigh f) (b := .failed), e]
  simp [and_assoc]

/-- A met preference has its four facts yes. -/
theorem weigh_met (f : Choice Fact) :
    weigh f = .met ↔ f.context = .yes ∧ f.extended = .yes ∧ f.feasible = .yes ∧
      f.issued = .yes := by
  have t : everyChoice (fun f => (weigh f == .met) ==
      (f.context == .yes && f.extended == .yes && f.feasible == .yes && f.issued == .yes)) =
      true := by
    decide +kernel
  have e := eq_of_beq (everyChoice_spec t f)
  rw [← beq_iff_eq (a := weigh f) (b := .met), e]
  simp [and_assoc]

/-! The follow-up monitor. -/

theorem Luaw.same_iff (a b : Luaw) : a.same b = true ↔ a = b := by
  obtain ⟨p, v, l, i⟩ := a
  obtain ⟨p', v', l', i'⟩ := b
  simp [Luaw.same, and_assoc]

theorem advance_waiting (d : Luaw) (x : Note) :
    advance d .waiting x =
      if x.Clears d then .cleared else if x.Closes d then .closed else .waiting := by
  obtain ⟨a, u⟩ := x
  by_cases s : u = d
  · subst s
    cases a <;> simp [advance, Note.Clears, Note.Closes, (Luaw.same_iff u u).mpr rfl]
  · have n : u.same d = false := by
      cases h : u.same d
      · rfl
      · exact absurd ((Luaw.same_iff u d).mp h) s
    simp [advance, Note.Clears, Note.Closes, n, s]

theorem fold_stuck (d : Luaw) (p : Phase) (h : p ≠ .waiting) (l : List Note) :
    l.foldl (advance d) p = p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have : advance d p x = p := by cases p <;> simp_all [advance]
    simp only [List.foldl_cons, this, ih]

theorem followed_cons (d : Luaw) (x : Note) (l : List Note) :
    Followed d (x :: l) ↔ x.Clears d ∨ (¬ x.Closes d ∧ Followed d l) := by
  constructor
  · rintro ⟨pre, n, post, e, c, none⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact .inl c
    | cons y pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact .inr ⟨none _ (List.mem_cons.mpr (.inl rfl)),
        pre, n, post, rfl, c, fun z m => none z (List.mem_cons_of_mem _ m)⟩
  · rintro (c | ⟨nc, pre, n, post, rfl, c, none⟩)
    · exact ⟨[], x, l, rfl, c, by simp⟩
    · refine ⟨x :: pre, n, post, rfl, c, fun z m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact nc
      · exact none z m

theorem not_followed_nil (d : Luaw) : ¬ Followed d [] := by
  rintro ⟨pre, n, post, e, -⟩
  simp at e

/-- The phase after the record states the rule: cleared exactly when a matching clearance comes
before every matching closure, closed exactly when not and a matching closure is in the record,
and waiting otherwise. -/
theorem phase_iff (d : Luaw) (l : List Note) :
    (l.foldl (advance d) .waiting = .cleared ↔ Followed d l) ∧
    (l.foldl (advance d) .waiting = .closed ↔ ¬ Followed d l ∧ ∃ x ∈ l, x.Closes d) ∧
    (l.foldl (advance d) .waiting = .waiting ↔ ¬ Followed d l ∧ ∀ x ∈ l, ¬ x.Closes d) := by
  induction l with
  | nil => simp [not_followed_nil]
  | cons x l ih =>
    simp only [List.foldl_cons, advance_waiting, followed_cons, List.mem_cons,
      forall_eq_or_imp, exists_eq_or_imp]
    by_cases c : x.Clears d
    · have nc : ¬ x.Closes d := fun h => by
        rcases c.2 with e | e <;> simp [h.2] at e
      simp [c, nc, fold_stuck d .cleared (by decide)]
    · by_cases k : x.Closes d
      · simp [c, k, fold_stuck d .closed (by decide)]
      · simp only [c, k, ↓reduceIte, false_or, not_false_eq_true, true_and, ih]

/-- The monitor gives exactly the rule's finding. -/
theorem monitor_iff (d : Luaw) (l : List Note) (complete : Bool) (c : Code) :
    monitor d l complete = c ↔ Finding d l complete c := by
  obtain ⟨hc, hl, hw⟩ := phase_iff d l
  unfold monitor
  generalize l.foldl (advance d) .waiting = p at hc hl hw
  cases p with
  | waiting =>
    obtain ⟨nf, nc⟩ := hw.mp rfl
    have ne : ¬ ∃ x ∈ l, x.Closes d := fun ⟨x, m, h⟩ => nc x m h
    cases c
    case pending => exact ⟨fun _ => ⟨nf, nc⟩, fun _ => rfl⟩
    all_goals simp [verdict, Finding, nf, ne]
  | cleared =>
    have f := hc.mp rfl
    cases c <;> simp [verdict, Finding, f]
  | closed =>
    obtain ⟨nf, x, m, h⟩ := hl.mp rfl
    have e : ∃ x ∈ l, x.Closes d := ⟨x, m, h⟩
    cases complete <;> cases c <;> simp [verdict, Finding, nf, e]

/-- A met follow-up has a matching clearance in the record before every matching closure. -/
theorem monitor_met (d : Luaw) (l : List Note) (complete : Bool) :
    monitor d l complete = .met ↔
      ∃ pre n post, l = pre ++ n :: post ∧ n.Clears d ∧ ∀ x ∈ pre, ¬ x.Closes d :=
  monitor_iff d l complete .met

/-- Once a matching clearance or closure is in the record, every extension keeps the finding for
the same completeness. -/
theorem stable (d : Luaw) {l : List Note} (h : Followed d l ∨ ∃ x ∈ l, x.Closes d)
    (more : List Note) (complete : Bool) :
    monitor d (l ++ more) complete = monitor d l complete := by
  have ne : l.foldl (advance d) .waiting ≠ .waiting := fun e => by
    obtain ⟨nf, nc⟩ := (phase_iff d l).2.2.mp e
    rcases h with f | ⟨x, m, k⟩
    · exact nf f
    · exact nc x m k
  simp only [monitor, List.foldl_append, fold_stuck d _ ne]

end Demos.ATC.SpecialDuty
