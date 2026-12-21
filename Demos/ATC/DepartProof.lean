module

public import Demos.ATC.Depart
public import Demos.ATC.IssuedProof

@[expose] public section

/-! The flags of a visit agree with the specification after every chronological history, and the
findings of every act agree with `Meets`.  Each reply therefore states the tests on the history
before its record.  The flags and replies of a visit depend only on that visit's records, so all
interleavings with the same records of the visit agree.  The remaining theorems state the
selected FAA criteria and the project's rules over the specification. -/

namespace Demos.ATC.Depart

/-- One more element of a history: some element with a start condition on the elements before
it, and no later stop.  The new element can start it, or it held before and the new element does
not stop it. -/
theorem split_concat {α : Type} {h : List α} {e : α} {start : List α → α → Prop}
    {stop : α → Prop} :
    (∃ b x r, h ++ [e] = b ++ x :: r ∧ start b x ∧ ∀ y ∈ r, ¬ stop y) ↔
      start h e ∨ ((∃ b x r, h = b ++ x :: r ∧ start b x ∧ ∀ y ∈ r, ¬ stop y) ∧ ¬ stop e) := by
  constructor
  · rintro ⟨b, x, r, eq, sx, none⟩
    obtain rfl | ⟨r', y, rfl⟩ : r = [] ∨ ∃ r' y, r = r' ++ [y] := by
      simpa [List.concat_eq_append] using List.eq_nil_or_concat r
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl sx
    · rw [← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨hh, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr ⟨⟨b, x, r', hh, sx, fun z hz => none z (List.mem_append_left _ hz)⟩,
        none _ (by simp)⟩
  · rintro (se | ⟨⟨b, x, r, rfl, sx, none⟩, ne⟩)
    · exact ⟨h, e, [], rfl, se, by simp⟩
    · refine ⟨b, x, r ++ [e], by simp, sx, ?_⟩
      intro y hy
      rcases List.mem_append.mp hy with m | m
      · exact none y m
      · rw [List.mem_singleton] at m
        subst m
        exact ne

/-- One more element of a history: `Since` holds when the element starts it, or when it held
before and the element does not stop it. -/
theorem since_concat {α : Type} {h : List α} {e : α} {start stop : α → Prop} :
    Since (h ++ [e]) start stop ↔ start e ∨ (Since h start stop ∧ ¬ stop e) :=
  split_concat (start := fun _ x => start x)

/-- Without a start in `t`, `Since` stays false. -/
theorem since_absent {α : Type} {h t : List α} {start stop : α → Prop}
    (no : ¬ Since h start stop) (none : ∀ y ∈ t, ¬ start y) : ¬ Since (h ++ t) start stop := by
  induction t using Issued.concat_induction with
  | nil => simpa using no
  | concat t e ih =>
    rw [← List.append_assoc, since_concat]
    rintro (se | ⟨s, _⟩)
    · exact none e (by simp) se
    · exact ih (fun y hy => none y (List.mem_append_left _ hy)) s

/-- Without a stop in `t`, `Since` stays true. -/
theorem since_extend {α : Type} {h t : List α} {start stop : α → Prop}
    (s : Since h start stop) (none : ∀ y ∈ t, ¬ stop y) : Since (h ++ t) start stop := by
  obtain ⟨b, x, r, rfl, sx, no⟩ := s
  refine ⟨b, x, r ++ t, by simp, sx, ?_⟩
  intro y hy
  rcases List.mem_append.mp hy with m | m
  · exact no y m
  · exact none y m

section concat

variable {h : List Record} {v : Visit} {r : Record}

theorem clearanceActive_concat :
    ClearanceActive (h ++ [r]) v ↔
      Seen v [.clear] r ∨ (ClearanceActive h v ∧ ¬ Seen v [.cancel, .reject, .exit] r) :=
  since_concat

theorem conflict_concat :
    Conflict (h ++ [r]) v ↔
      (Seen v [.lineUp] r ∧ ClearanceActive h v) ∨
        (Conflict h v ∧ ¬ Seen v [.cancel, .reject, .exit] r) :=
  split_concat (start := fun b x => Seen v [.lineUp] x ∧ ClearanceActive b v)

theorem instructed_concat :
    Instructed (h ++ [r]) v ↔
      Seen v [.lineUp, .clear] r ∨ (Instructed h v ∧ ¬ Seen v [.cancel] r) :=
  since_concat

theorem inPosition_concat :
    InPosition (h ++ [r]) v ↔
      Seen v [.lineUp] r ∨ (InPosition h v ∧ ¬ Seen v [.roll, .reject, .exit] r) :=
  since_concat

theorem occupied_concat :
    Occupied (h ++ [r]) v ↔
      Seen v [.enter, .roll, .reject] r ∨ (Occupied h v ∧ ¬ Seen v [.exit] r) :=
  since_concat

theorem started_concat : Started (h ++ [r]) v ↔ Started h v ∨ Seen v [.roll, .reject] r := by
  simp [Started, or_and_right, exists_or]

theorem spent_concat : Spent (h ++ [r]) v ↔ Spent h v ∨ Seen v [.roll, .reject, .exit] r := by
  simp [Spent, or_and_right, exists_or]

end concat

theorem trace_concat (v : Visit) (h : List Record) (r : Record) :
    trace v (h ++ [r]) = absorb v (trace v h) r := by
  simp [trace, List.foldl_append]

theorem run_concat (v : Visit) (h : List Record) (r : Record) :
    run v (h ++ [r]) =
      if r.visit = v then (step (run v h) r.mode r.act r.judgment).1 else run v h := by
  simp only [run, trace_concat, absorb]
  split <;> rfl

theorem replies_concat (v : Visit) (h : List Record) (r : Record) :
    replies v (h ++ [r]) =
      replies v h ++ (if r.visit = v then [assess (run v h) r.act r.judgment] else []) := by
  simp only [replies, run, trace_concat, absorb]
  split <;> simp [step]

/-- Each flag has its meaning on the history. -/
structure Represents (v : Visit) (h : List Record) (s : Flags) : Prop where
  clearance : s.clearance = true ↔ ClearanceActive h v
  instructed : s.instructed = true ↔ Instructed h v
  position : s.position = true ↔ InPosition h v
  occupied : s.occupied = true ↔ Occupied h v
  started : s.started = true ↔ Started h v
  spent : s.spent = true ↔ Spent h v
  conflict : s.conflict = true ↔ Conflict h v

theorem initial_represents (v : Visit) : Represents v [] initial := by
  constructor <;>
    simp [initial, ClearanceActive, Instructed, InPosition, Occupied, Started, Spent, Conflict,
      Since]

theorem represents_concat {v : Visit} {h : List Record} {s : Flags} (rep : Represents v h s)
    (r : Record) :
    Represents v (h ++ [r]) (if r.visit = v then (step s r.mode r.act r.judgment).1 else s) := by
  obtain ⟨w, m, a, j⟩ := r
  obtain ⟨c, i, p, o, st, sp, k⟩ := rep
  by_cases same : w = v
  · subst same
    cases m <;> cases a <;> constructor <;>
      simp [step, next, clearanceActive_concat, conflict_concat, instructed_concat,
        inPosition_concat, occupied_concat, started_concat, spent_concat, Seen, c, i, p, o, st,
        sp, k]
  · constructor <;>
      simp [same, clearanceActive_concat, conflict_concat, instructed_concat, inPosition_concat,
        occupied_concat, started_concat, spent_concat, Seen, c, i, p, o, st, sp, k]

/-- The flags after any chronological history. -/
theorem run_represents (v : Visit) (h : List Record) : Represents v h (run v h) := by
  induction h using Issued.concat_induction with
  | nil => exact initial_represents v
  | concat h r ih =>
    rw [run_concat]
    exact represents_concat ih r

theorem next_reachable {s : Flags} (r : s.reachable = true) (a : Act) :
    (next s a).reachable = true := by
  obtain ⟨c, i, p, o, st, sp, k⟩ := s
  cases a <;> cases c <;> cases i <;> cases p <;> cases o <;> cases st <;> cases sp <;>
    cases k <;> simp_all [next, Flags.reachable]

theorem run_reachable (v : Visit) (h : List Record) : (run v h).reachable = true := by
  induction h using Issued.concat_induction with
  | nil => rfl
  | concat h r ih =>
    rw [run_concat]
    split
    · cases r.mode
      · exact ih
      · exact next_reachable ih r.act
    · exact ih

/-- The flags after the observed acts `as` from the initial flags. -/
def follow (as : List Act) : Flags := as.foldl next initial

/-- One sequence of observed acts for each reachable combination of flags. -/
def witnesses : List (List Act) :=
  [[], [.clear], [.enter], [.exit], [.lineUp], [.roll], [.clear, .enter], [.clear, .lineUp],
    [.clear, .roll], [.exit, .clear], [.exit, .enter], [.exit, .lineUp], [.lineUp, .cancel],
    [.lineUp, .clear], [.lineUp, .enter], [.lineUp, .exit], [.lineUp, .roll], [.roll, .exit],
    [.roll, .lineUp], [.clear, .lineUp, .enter], [.clear, .lineUp, .roll],
    [.clear, .roll, .lineUp], [.exit, .clear, .enter], [.exit, .clear, .lineUp],
    [.exit, .lineUp, .cancel], [.exit, .lineUp, .clear], [.exit, .lineUp, .enter],
    [.lineUp, .cancel, .enter], [.lineUp, .clear, .enter], [.lineUp, .exit, .enter],
    [.lineUp, .roll, .exit], [.roll, .exit, .clear], [.roll, .exit, .lineUp],
    [.roll, .lineUp, .cancel], [.roll, .lineUp, .clear], [.exit, .clear, .lineUp, .enter],
    [.exit, .lineUp, .cancel, .enter], [.exit, .lineUp, .clear, .enter],
    [.roll, .exit, .clear, .lineUp], [.roll, .exit, .lineUp, .cancel],
    [.roll, .exit, .lineUp, .clear]]

theorem witnesses_cover :
    ∀ c i p o st sp k : Bool, (Flags.mk c i p o st sp k).reachable = true →
      ∃ as ∈ witnesses, follow as = ⟨c, i, p, o, st, sp, k⟩ := by
  decide +kernel

theorem run_observed (v : Visit) (j : Judgment) (as : List Act) :
    run v (as.map fun a => ⟨v, .observe, a, j⟩) = follow as := by
  induction as using Issued.concat_induction with
  | nil => rfl
  | concat as a ih =>
    rw [List.map_append, List.map_singleton, run_concat, ih]
    simp [step, follow, List.foldl_append]

/-- The combinations of flags that `run` produces are exactly the reachable ones. -/
theorem reachable_iff (v : Visit) (s : Flags) :
    s.reachable = true ↔ ∃ h, run v h = s := by
  constructor
  · intro r
    obtain ⟨c, i, p, o, st, sp, k⟩ := s
    obtain ⟨as, _, eq⟩ := witnesses_cover c i p o st sp k r
    exact ⟨as.map fun a => ⟨v, .observe, a, ⟨false, false, false, false, false⟩⟩,
      (run_observed v _ as).trans eq⟩
  · rintro ⟨h, rfl⟩
    exact run_reachable v h

section checks

variable {v : Visit} {h : List Record} {s : Flags}

theorem rollAuthority_of (rep : Represents v h s) : rollAuthority s = true ↔ RollAuthority h v := by
  rw [RollAuthority, ← rep.clearance, ← rep.spent, ← rep.conflict, rollAuthority, clearanceFresh]
  simp [and_assoc]

theorem entryAuthority_of (rep : Represents v h s) :
    entryAuthority s = true ↔ EntryAuthority h v := by
  rw [EntryAuthority, ← rep.instructed, ← rep.spent, entryAuthority]
  simp

theorem assess_of (rep : Represents v h s) (a : Act) (j : Judgment) (t : Test) :
    (assess s a j).get t = true ↔ Meets h v j a t := by
  have ea := entryAuthority_of rep
  cases a <;> cases t <;>
    simp [assess, Findings.get, Meets, met, issueSeparation, rollSeparation, cancelSafety,
      rollAuthority, RollAuthority, clearanceFresh, and_assoc, Decidable.imp_iff_not_or, ← ea,
      ← rep.spent, ← rep.clearance, ← rep.started, ← rep.conflict]

theorem Findings.ok_iff (f : Findings) : f.ok = true ↔ ∀ t, f.get t = true := by
  obtain ⟨a, b, c, d, e, f, g, k, l⟩ := f
  constructor
  · intro ok t
    simp only [Findings.ok, Bool.and_eq_true] at ok
    cases t <;> simp [Findings.get, ok]
  · intro all
    simp only [Findings.ok, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨all .fresh, all .separation⟩, all .outstanding⟩, all .reason⟩, all .need⟩,
      all .safety⟩, all .entry⟩, all .authority⟩, all .conflict⟩

theorem permitted_of (rep : Represents v h s) (a : Act) (j : Judgment) :
    (assess s a j).ok = true ↔ Permitted h v a j := by
  rw [Findings.ok_iff]
  exact forall_congr' fun t => assess_of rep a j t

end checks

section agreement

variable (v : Visit) (h : List Record)

/-- An active takeoff clearance. -/
theorem clearance_iff : (run v h).clearance = true ↔ ClearanceActive h v :=
  (run_represents v h).clearance

/-- Holding in position or taxiing to line up and wait, 3-9-4(c)(1)(a). -/
theorem position_iff : (run v h).position = true ↔ InPosition h v :=
  (run_represents v h).position

/-- Outstanding occupancy of the runway. -/
theorem occupied_iff : (run v h).occupied = true ↔ Occupied h v :=
  (run_represents v h).occupied

theorem started_iff : (run v h).started = true ↔ Started h v :=
  (run_represents v h).started

theorem spent_iff : (run v h).spent = true ↔ Spent h v :=
  (run_represents v h).spent

/-- Conflicting instructions outstanding. -/
theorem conflict_iff : (run v h).conflict = true ↔ Conflict h v :=
  (run_represents v h).conflict

/-- The first fact of a roll: current takeoff authority. -/
theorem rollAuthority_iff : rollAuthority (run v h) = true ↔ RollAuthority h v :=
  rollAuthority_of (run_represents v h)

/-- The second fact of a roll: separation that exists, never assurance. -/
theorem rollSeparation_iff (j : Judgment) : rollSeparation j = true ↔ j.separated = true :=
  Iff.rfl

/-- The joint check of a roll. -/
theorem rollPermitted_iff (j : Judgment) :
    rollPermitted (run v h) j = true ↔ RollAuthority h v ∧ j.separated = true := by
  rw [rollPermitted, Bool.and_eq_true, rollAuthority_iff, rollSeparation_iff]

theorem rollPermitted_eq (s : Flags) (j : Judgment) :
    rollPermitted s j = (assess s .roll j).ok := by
  obtain ⟨c, i, p, o, st, sp, k⟩ := s
  obtain ⟨a, b, d, e, f⟩ := j
  cases c <;> cases sp <;> cases k <;> cases a <;> rfl

theorem entryAuthority_iff : entryAuthority (run v h) = true ↔ EntryAuthority h v :=
  entryAuthority_of (run_represents v h)

/-- Each test of each act, after any history. -/
theorem assess_iff (a : Act) (j : Judgment) (t : Test) :
    (assess (run v h) a j).get t = true ↔ Meets h v j a t :=
  assess_of (run_represents v h) a j t

theorem permitted_iff (a : Act) (j : Judgment) :
    (assess (run v h) a j).ok = true ↔ Permitted h v a j :=
  permitted_of (run_represents v h) a j

/-- The reply to the record at position `n` evaluates the tests on the records before it.
Earlier replies are unchanged. -/
theorem replies_take_succ {n : Nat} (lt : n < h.length) :
    replies v (h.take (n + 1)) =
      replies v (h.take n) ++
        (if h[n].visit = v then [assess (run v (h.take n)) h[n].act h[n].judgment] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem lt, Option.toList_some, replies_concat]

/-- Later records never change an earlier reply. -/
theorem replies_prefix (t : List Record) : replies v h <+: replies v (h ++ t) := by
  induction t using Issued.concat_induction with
  | nil => simp
  | concat t r ih =>
    rw [← List.append_assoc, replies_concat]
    exact ih.trans (List.prefix_append _ _)

/-- At every prefix, every finding of every act is the specification's test. -/
theorem prefix_agrees (n : Nat) (a : Act) (j : Judgment) (t : Test) :
    Represents v (h.take n) (run v (h.take n)) ∧
      ((assess (run v (h.take n)) a j).get t = true ↔ Meets (h.take n) v j a t) :=
  ⟨run_represents v _, assess_iff v _ a j t⟩

end agreement

section projection

theorem trace_filter (v : Visit) (h : List Record) :
    trace v (h.filter fun r => r.visit = v) = trace v h := by
  induction h using Issued.concat_induction with
  | nil => rfl
  | concat h r ih =>
    rw [List.filter_append, trace_concat]
    by_cases k : r.visit = v
    · simp [k, trace_concat, ih]
    · simp [k, ih, absorb]

theorem run_filter (v : Visit) (h : List Record) :
    run v (h.filter fun r => r.visit = v) = run v h := by
  rw [run, trace_filter, run]

theorem replies_filter (v : Visit) (h : List Record) :
    replies v (h.filter fun r => r.visit = v) = replies v h := by
  rw [replies, trace_filter, replies]

/-- Two interleavings with the same records of `v` give `v` the same flags and replies, the
state predicates below agree, and every test of every act agrees. -/
theorem interleaving {h₁ h₂ : List Record} (v : Visit)
    (same : (h₁.filter fun r => r.visit = v) = h₂.filter fun r => r.visit = v) :
    run v h₁ = run v h₂ ∧ replies v h₁ = replies v h₂ ∧
      (ClearanceActive h₁ v ↔ ClearanceActive h₂ v) ∧ (InPosition h₁ v ↔ InPosition h₂ v) ∧
      (Occupied h₁ v ↔ Occupied h₂ v) ∧ (RollAuthority h₁ v ↔ RollAuthority h₂ v) ∧
      (EntryAuthority h₁ v ↔ EntryAuthority h₂ v) ∧ (Spent h₁ v ↔ Spent h₂ v) ∧
      (Conflict h₁ v ↔ Conflict h₂ v) ∧ ∀ a j t, Meets h₁ v j a t ↔ Meets h₂ v j a t := by
  have flags : run v h₁ = run v h₂ := by rw [← run_filter v h₁, same, run_filter]
  refine ⟨flags, by rw [← replies_filter v h₁, same, replies_filter], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [← clearance_iff, ← clearance_iff, flags]
  · rw [← position_iff, ← position_iff, flags]
  · rw [← occupied_iff, ← occupied_iff, flags]
  · rw [← rollAuthority_iff, ← rollAuthority_iff, flags]
  · rw [← entryAuthority_iff, ← entryAuthority_iff, flags]
  · rw [← spent_iff, ← spent_iff, flags]
  · rw [← conflict_iff, ← conflict_iff, flags]
  · intro a j t
    rw [← assess_iff, ← assess_iff, flags]

/-- The tests of `v` read only the records of `v`. -/
theorem meets_filter (v : Visit) (h : List Record) (j : Judgment) (a : Act) (t : Test) :
    Meets h v j a t ↔ Meets (h.filter fun r => r.visit = v) v j a t := by
  rw [← assess_iff, ← assess_iff, run_filter]

end projection

section rules

variable {h : List Record} {v : Visit}

/-- A test that does not concern the act is met. -/
theorem inapplicable_met {a : Act} {t : Test} (j : Judgment) (no : ¬ Applies a t) :
    Meets h v j a t := by
  cases a <;> cases t <;> simp_all [Applies, Meets]

/-- A proposal changes neither the flags nor any test. -/
theorem propose_inert (w : Visit) (a : Act) (j : Judgment) :
    run v (h ++ [⟨w, .propose, a, j⟩]) = run v h ∧
      ∀ j' a' t, Meets (h ++ [⟨w, .propose, a, j⟩]) v j' a' t ↔ Meets h v j' a' t := by
  have flags : run v (h ++ [⟨w, .propose, a, j⟩]) = run v h := by
    rw [run_concat]
    split <;> rfl
  exact ⟨flags, fun j' a' t => by rw [← assess_iff, ← assess_iff, flags]⟩

/-- An observation is recorded whatever its findings. -/
theorem observe_recorded (a : Act) (j : Judgment) :
    run v (h ++ [⟨v, .observe, a, j⟩]) = next (run v h) a := by
  simp [run_concat, step]

/-- 3-9-4: a line up and wait instruction authorizes entry onto the runway. -/
theorem lineUp_enters (fresh : ¬ Spent h v) (j : Judgment) :
    EntryAuthority (h ++ [⟨v, .observe, .lineUp, j⟩]) v := by
  refine ⟨instructed_concat.mpr (.inl ⟨rfl, rfl, by simp⟩), ?_⟩
  rw [spent_concat]
  rintro (s | ⟨_, _, m⟩)
  · exact fresh s
  · simp at m

/-- A later cancellation, rejected takeoff, or exit ends a clearance in force.  Until a new
takeoff clearance, no clearance is in force and there is no takeoff authority. -/
theorem no_roll_after {c : Record} (ends : Seen v [.cancel, .reject, .exit] c)
    (t : List Record) (none : ∀ y ∈ t, ¬ Seen v [.clear] y) :
    ¬ ClearanceActive (h ++ c :: t) v ∧ ¬ RollAuthority (h ++ c :: t) v := by
  have off : ¬ ClearanceActive (h ++ [c]) v := by
    rw [clearanceActive_concat]
    rintro (⟨_, _, m⟩ | ⟨_, stop⟩)
    · obtain ⟨_, _, m'⟩ := ends
      rcases c with ⟨_, _, a, _⟩
      cases a <;> simp_all
    · exact stop ends
  have later := since_absent (t := t) off none
  rw [List.append_assoc, List.singleton_append] at later
  exact ⟨later, fun auth => later auth.1⟩

/-- Flags without takeoff authority: no clearance in force, a conflict, or a spent visit. -/
def Flags.withheld (s : Flags) : Bool := !s.clearance || s.conflict || s.spent

theorem withheld_next {s : Flags} (w : s.withheld = true) (a : Act) (ne : a ≠ .clear) :
    (next s a).withheld = true := by
  obtain ⟨c, i, p, o, st, sp, k⟩ := s
  cases a <;> cases c <;> cases k <;> cases sp <;> simp_all [next, Flags.withheld]

theorem withheld_extend (w : (run v h).withheld = true) (t : List Record)
    (none : ∀ y ∈ t, ¬ Seen v [.clear] y) : (run v (h ++ t)).withheld = true := by
  induction t using Issued.concat_induction with
  | nil => simpa using w
  | concat t r ih =>
    have prior := ih fun y hy => none y (List.mem_append_left _ hy)
    rw [← List.append_assoc, run_concat]
    split
    · next same =>
      obtain ⟨w', m, a, j⟩ := r
      cases m
      · exact prior
      · refine withheld_next prior a fun eq => none _ (by simp) ⟨same, rfl, by simp [eq]⟩
    · exact prior

theorem withheld_not_authority (w : (run v h).withheld = true) : ¬ RollAuthority h v := by
  rw [← rollAuthority_iff]
  generalize run v h = s at w
  obtain ⟨c, i, p, o, st, sp, k⟩ := s
  cases c <;> cases k <;> cases sp <;> simp_all [Flags.withheld, rollAuthority, clearanceFresh]

/-- 3-9-4: a line up and wait instruction never authorizes a takeoff roll.  Without a later
takeoff clearance there is no takeoff authority.  Over a clearance in force, `conflict_persists`
also withholds it until a cancellation, a rejected takeoff, or an exit. -/
theorem lineUp_withholds_roll (j : Judgment) (t : List Record)
    (none : ∀ y ∈ t, ¬ Seen v [.clear] y) :
    ¬ RollAuthority (h ++ ⟨v, .observe, .lineUp, j⟩ :: t) v := by
  apply withheld_not_authority
  have first : (run v (h ++ [⟨v, .observe, .lineUp, j⟩])).withheld = true := by
    rw [observe_recorded]
    generalize run v h = s
    obtain ⟨c, i, p, o, st, sp, k⟩ := s
    cases c <;> simp [next, Flags.withheld]
  have := withheld_extend first t none
  rwa [List.append_assoc, List.singleton_append] at this

/-- Takeoff authority needs a transmitted takeoff clearance. -/
theorem roll_needs_clearance (auth : RollAuthority h v) : ∃ r ∈ h, Seen v [.clear] r := by
  obtain ⟨⟨b, x, r, rfl, sx, _⟩, _⟩ := auth
  exact ⟨x, by simp, sx⟩

/-- 3-9-4 with the project rules: a line up and wait instruction needs a visit that is not
spent and no takeoff clearance in force. -/
theorem permitted_lineUp_iff (j : Judgment) :
    Permitted h v .lineUp j ↔ ¬ Spent h v ∧ ¬ ClearanceActive h v := by
  constructor
  · intro p
    exact ⟨p .fresh, p .conflict⟩
  · rintro ⟨fresh, free⟩ t
    cases t <;> simp [Meets, fresh, free]

/-- A takeoff clearance needs existing separation or reasonable assurance (3-9-5), and, by the
project rules, a visit that is not spent and no conflict.  No line up and wait instruction is
needed (3-9-10). -/
theorem permitted_clear_iff (j : Judgment) :
    Permitted h v .clear j ↔
      ¬ Spent h v ∧ ¬ Conflict h v ∧ (j.separated = true ∨ j.assured = true) := by
  constructor
  · intro p
    exact ⟨p .fresh, p .conflict, p .separation⟩
  · rintro ⟨fresh, calm, sep⟩ t
    cases t <;> simp [Meets, fresh, calm, sep]

/-- A roll needs current takeoff authority, a clearance in force (3-9-10) for a visit that is
not spent and without a conflict (project rules), and separation that exists (3-9-6). -/
theorem permitted_roll_iff (j : Judgment) :
    Permitted h v .roll j ↔ RollAuthority h v ∧ j.separated = true := by
  constructor
  · intro p
    exact ⟨p .authority, p .separation⟩
  · rintro ⟨⟨active, fresh, calm⟩, sep⟩ t
    cases t <;> simp [Meets, RollAuthority, active, fresh, calm, sep]

/-- A conflict keeps the clearance in force. -/
theorem conflict_active (k : Conflict h v) : ClearanceActive h v := by
  obtain ⟨b, x, r, rfl, ⟨lu, active⟩, none⟩ := k
  refine since_extend (t := x :: r) active ?_
  intro y hy
  rcases List.mem_cons.mp hy with rfl | m
  · obtain ⟨_, _, m⟩ := lu
    intro ⟨_, _, m'⟩
    simp at m
    simp [m] at m'
  · exact none y m

/-- An observed line up and wait instruction over a clearance in force is recorded: an
instruction in force, the position, and the conflict hold afterwards, and the clearance stays in
force without takeoff authority.  Its proposal fails the test `conflict`, so
the record shows the instruction without endorsing it. -/
theorem lineUp_over_clearance (active : ClearanceActive h v) (j : Judgment) :
    ¬ Meets h v j .lineUp .conflict ∧ ¬ Permitted h v .lineUp j ∧
      Conflict (h ++ [⟨v, .observe, .lineUp, j⟩]) v ∧
      ClearanceActive (h ++ [⟨v, .observe, .lineUp, j⟩]) v ∧
      Instructed (h ++ [⟨v, .observe, .lineUp, j⟩]) v ∧
      InPosition (h ++ [⟨v, .observe, .lineUp, j⟩]) v ∧
      ¬ RollAuthority (h ++ [⟨v, .observe, .lineUp, j⟩]) v := by
  have k : Conflict (h ++ [⟨v, .observe, .lineUp, j⟩]) v :=
    conflict_concat.mpr (.inl ⟨⟨rfl, rfl, by simp⟩, active⟩)
  refine ⟨fun m => m active, fun p => p .conflict active, k, conflict_active k,
    instructed_concat.mpr (.inl ⟨rfl, rfl, by simp⟩),
    inPosition_concat.mpr (.inl ⟨rfl, rfl, by simp⟩), fun auth => auth.2.2 k⟩

/-- Until a cancellation, a rejected takeoff, or an exit, a conflict persists with the clearance
in force, after any records, including line up and wait instructions and takeoff clearances.
No roll has takeoff authority, and a proposal of a takeoff clearance or a roll fails. -/
theorem conflict_persists (k : Conflict h v) (t : List Record)
    (none : ∀ y ∈ t, ¬ Seen v [.cancel, .reject, .exit] y) :
    Conflict (h ++ t) v ∧ ClearanceActive (h ++ t) v ∧ ¬ RollAuthority (h ++ t) v ∧
      ∀ j, ¬ Permitted (h ++ t) v .clear j ∧ ¬ Permitted (h ++ t) v .roll j := by
  have later : Conflict (h ++ t) v := by
    obtain ⟨b, x, r, rfl, start, no⟩ := k
    refine ⟨b, x, r ++ t, by simp, start, ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with m | m
    · exact no y m
    · exact none y m
  exact ⟨later, conflict_active later, fun auth => auth.2.2 later,
    fun _ => ⟨fun p => p .conflict later, fun p => p .conflict later⟩⟩

/-- Only a cancellation, a rejected takeoff, or an exit ends a conflict. -/
theorem conflict_ends {r : Record} (k : Conflict h v) (gone : ¬ Conflict (h ++ [r]) v) :
    Seen v [.cancel, .reject, .exit] r :=
  Decidable.byContradiction fun stays => gone (conflict_concat.mpr (.inr ⟨k, stays⟩))

/-- Reasonable assurance never permits a roll. -/
theorem assurance_insufficient (j : Judgment) (absent : j.separated = false) :
    ¬ Permitted h v .roll j := by
  rw [permitted_roll_iff]
  rintro ⟨_, sep⟩
  simp [sep] at absent

/-- 3-9-11.  Evidence of necessity is independent of the conflict and safety findings. -/
theorem permitted_cancel_iff (j : Judgment) :
    Permitted h v .cancel j ↔
      ClearanceActive h v ∧ j.reason = true ∧ j.need = true ∧
        (Started h v → j.safety = true) := by
  constructor
  · intro p
    exact ⟨p .outstanding, p .reason, p .need, p .safety⟩
  · rintro ⟨c, r, n, s⟩ t
    cases t <;> simp [Meets, c, r, n] <;> exact s

/-- After the start of the roll, a cancellation without a safety purpose fails, even when the
pilot is told the reason and circumstances require it. -/
theorem traffic_management_fails (j : Judgment) (started : Started h v)
    (purpose : j.safety = false) : ¬ Permitted h v .cancel j := by
  rw [permitted_cancel_iff]
  rintro ⟨_, _, _, s⟩
  simp [s started] at purpose

/-- Before the start of the roll, the safety purpose is not required. -/
theorem cancel_before_roll (j : Judgment) (still : ¬ Started h v) :
    Permitted h v .cancel j ↔
      ClearanceActive h v ∧ j.reason = true ∧ j.need = true := by
  rw [permitted_cancel_iff]
  exact ⟨fun ⟨c, r, n, _⟩ => ⟨c, r, n⟩, fun ⟨c, r, n⟩ => ⟨c, r, n, fun s => absurd s still⟩⟩

theorem cancellation_needs_judgment (j : Judgment) (absent : j.need = false) :
    ¬ Permitted h v .cancel j := by
  intro p
  have necessary := ((permitted_cancel_iff j).mp p).2.2.1
  simp [absent] at necessary

/-- For an unspent visit the controller has independent grounds for cancellation and tells
the pilot the reason.  The cancellation ends the conflict and the clearance. -/
theorem cancel_recovers (k : Conflict h v) (fresh : ¬ Spent h v) (j j' j'' : Judgment)
    (reason : j.reason = true) (necessary : j.need = true) (sep : j''.separated = true) :
    Permitted h v .cancel j ∧ ¬ Conflict (h ++ [⟨v, .observe, .cancel, j⟩]) v ∧
      ¬ ClearanceActive (h ++ [⟨v, .observe, .cancel, j⟩]) v ∧
      Permitted (h ++ [⟨v, .observe, .cancel, j⟩, ⟨v, .observe, .clear, j'⟩]) v .roll j'' := by
  have stop : Seen v [.cancel, .reject, .exit] (⟨v, .observe, .cancel, j⟩ : Record) :=
    ⟨rfl, rfl, by simp⟩
  have calm : ¬ Conflict (h ++ [⟨v, .observe, .cancel, j⟩]) v := by
    rw [conflict_concat]
    rintro (⟨⟨_, _, m⟩, _⟩ | ⟨_, s⟩)
    · simp at m
    · exact s stop
  have off := (no_roll_after (h := h) (t := []) stop (by simp)).1
  have safety : Started h v → j.safety = true := fun ⟨r, m, ⟨vis, mode, act⟩⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at act
    exact absurd ⟨r, m, vis, mode, by rcases act with e | e <;> simp [e]⟩ fresh
  refine ⟨(permitted_cancel_iff j).mpr ⟨conflict_active k, reason, necessary, safety⟩, calm, off,
    ?_⟩
  rw [permitted_roll_iff]
  have two : h ++ [⟨v, .observe, .cancel, j⟩, ⟨v, .observe, .clear, j'⟩] =
      (h ++ [⟨v, .observe, .cancel, j⟩]) ++ [⟨v, .observe, .clear, j'⟩] := by simp
  rw [two]
  refine ⟨⟨clearanceActive_concat.mpr (.inl ⟨rfl, rfl, by simp⟩), ?_, ?_⟩, sep⟩
  · rw [spent_concat, spent_concat]
    rintro ((s | ⟨_, _, m⟩) | ⟨_, _, m⟩)
    · exact fresh s
    · simp at m
    · simp at m
  · rw [conflict_concat]
    rintro (⟨⟨_, _, m⟩, _⟩ | ⟨c, _⟩)
    · simp at m
    · exact calm c

/-- A cancellation withdraws the authority to roll until a new takeoff clearance, and the
authority to enter until a new line up and wait instruction or takeoff clearance. -/
theorem cancel_withdraws (j : Judgment) (t : List Record) :
    ((∀ y ∈ t, ¬ Seen v [.clear] y) → ¬ RollAuthority (h ++ ⟨v, .observe, .cancel, j⟩ :: t) v) ∧
      ((∀ y ∈ t, ¬ Seen v [.lineUp, .clear] y) →
        ¬ EntryAuthority (h ++ ⟨v, .observe, .cancel, j⟩ :: t) v) := by
  refine ⟨fun none => (no_roll_after (c := ⟨v, .observe, .cancel, j⟩) ⟨rfl, rfl, by simp⟩ t
    none).2, fun none => ?_⟩
  rintro ⟨inst, _⟩
  have off : ¬ Instructed (h ++ [⟨v, .observe, .cancel, j⟩]) v := by
    rw [instructed_concat]
    rintro (⟨_, _, m⟩ | ⟨_, stop⟩)
    · simp at m
    · exact stop ⟨rfl, rfl, by simp⟩
  have := since_absent (t := t) off none
  rw [List.append_assoc, List.singleton_append] at this
  exact this inst

/-- A cancellation never frees the runway and is no evidence of an exit, a roll, or leaving the
line up and wait position. -/
theorem cancel_keeps (j : Judgment) :
    (Occupied (h ++ [⟨v, .observe, .cancel, j⟩]) v ↔ Occupied h v) ∧
      (InPosition (h ++ [⟨v, .observe, .cancel, j⟩]) v ↔ InPosition h v) ∧
      (Started (h ++ [⟨v, .observe, .cancel, j⟩]) v ↔ Started h v) ∧
      (Spent (h ++ [⟨v, .observe, .cancel, j⟩]) v ↔ Spent h v) := by
  simp [occupied_concat, inPosition_concat, started_concat, spent_concat, Seen]

/-- An observed entry, roll, or rejected takeoff records occupancy whether or not it was
authorized. -/
theorem movement_occupies (a : Act) (moves : a ∈ [.enter, .roll, .reject]) (j : Judgment) :
    Occupied (h ++ [⟨v, .observe, a, j⟩]) v :=
  occupied_concat.mpr (.inl ⟨rfl, rfl, moves⟩)

/-- A transmitted line up and wait instruction or takeoff clearance is no report of entry: it
leaves occupancy unchanged. -/
theorem issuance_not_entry (a : Act) (issued : a ∈ [.lineUp, .clear]) (j : Judgment) :
    Occupied (h ++ [⟨v, .observe, a, j⟩]) v ↔ Occupied h v := by
  rw [occupied_concat]
  simp at issued
  rcases issued with rfl | rfl <;> simp [Seen]

/-- Only an observed exit ends occupancy. -/
theorem occupied_until_exit (occ : Occupied h v) (t : List Record)
    (none : ∀ y ∈ t, ¬ Seen v [.exit] y) : Occupied (h ++ t) v :=
  since_extend occ none

theorem exit_frees (j : Judgment) : ¬ Occupied (h ++ [⟨v, .observe, .exit, j⟩]) v := by
  rw [occupied_concat]
  rintro (⟨_, _, m⟩ | ⟨_, stop⟩)
  · simp at m
  · exact stop ⟨rfl, rfl, by simp⟩

/-- A rejected takeoff leaves the runway occupied until an observed exit and ends takeoff
authority for the visit. -/
theorem reject_retains (j : Judgment) (t : List Record) :
    ((∀ y ∈ t, ¬ Seen v [.exit] y) → Occupied (h ++ ⟨v, .observe, .reject, j⟩ :: t) v) ∧
      ¬ RollAuthority (h ++ ⟨v, .observe, .reject, j⟩ :: t) v := by
  refine ⟨fun none => ⟨h, _, t, rfl, ⟨rfl, rfl, by simp⟩, none⟩, ?_⟩
  rintro ⟨_, fresh, _⟩
  exact fresh ⟨⟨v, .observe, .reject, j⟩, by simp, rfl, rfl, by simp⟩

/-- A spent visit stays spent.  No later instruction gives it authority to enter or to roll,
and a proposal of a line up and wait instruction or a takeoff clearance fails. -/
theorem spent_final (spent : Spent h v) (t : List Record) :
    Spent (h ++ t) v ∧ ¬ RollAuthority (h ++ t) v ∧ ¬ EntryAuthority (h ++ t) v ∧
      ∀ j, ¬ Permitted (h ++ t) v .lineUp j ∧ ¬ Permitted (h ++ t) v .clear j := by
  have later : Spent (h ++ t) v := by
    obtain ⟨r, m, s⟩ := spent
    exact ⟨r, List.mem_append_left _ m, s⟩
  exact ⟨later, fun a => a.2.1 later, fun a => a.2 later,
    fun _ => ⟨fun p => p .fresh later, fun p => p .fresh later⟩⟩

/-- 3-9-4(c)(1)(a): after a line up and wait instruction the aircraft is in position until a
roll, a rejected takeoff, or an exit.  A takeoff clearance, a cancellation, and an entry leave
it in position. -/
theorem inPosition_until (j : Judgment) (t : List Record)
    (none : ∀ y ∈ t, ¬ Seen v [.roll, .reject, .exit] y) :
    InPosition (h ++ ⟨v, .observe, .lineUp, j⟩ :: t) v :=
  ⟨h, _, t, rfl, ⟨rfl, rfl, by simp⟩, none⟩

theorem inPosition_ends (a : Act) (ends : a ∈ [.roll, .reject, .exit]) (j : Judgment) :
    ¬ InPosition (h ++ [⟨v, .observe, a, j⟩]) v := by
  rw [inPosition_concat]
  rintro (⟨_, _, m⟩ | ⟨_, stop⟩)
  · simp at m
    simp [m] at ends
  · exact stop ⟨rfl, rfl, ends⟩

/-- An accepting departure for every visit that is not spent and has no conflict: a takeoff
clearance, then a roll with established separation. -/
theorem departure_possible (fresh : ¬ Spent h v) (calm : ¬ Conflict h v) (j j' : Judgment)
    (sep : j'.separated = true) : Permitted (h ++ [⟨v, .observe, .clear, j⟩]) v .roll j' := by
  rw [permitted_roll_iff]
  refine ⟨⟨clearanceActive_concat.mpr (.inl ⟨rfl, rfl, by simp⟩), ?_, ?_⟩, sep⟩
  · rw [spent_concat]
    rintro (s | ⟨_, _, m⟩)
    · exact fresh s
    · simp at m
  · rw [conflict_concat]
    rintro (⟨⟨_, _, m⟩, _⟩ | ⟨c, _⟩)
    · simp at m
    · exact calm c

end rules

end Demos.ATC.Depart
