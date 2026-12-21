module

public import Demos.ATC.ConvoyCheck
public import Demos.ATC.IssuedProof

@[expose] public section

/-! The monitor against the criteria.  `Holds b fs s` gives each flag of the state `s` its
meaning over the record `fs` of the visit with binding `b`.  The issued-movement flags equal
`Issued.replay` of the projected record, so `Issued.unresolved_iff` gives the project duty.  One
`step` keeps the relation for the record with one more fact, so the state after every prefix of
every record has the meaning of that prefix.  The roster's tally is then exact for every finite
roster. -/

namespace Demos.ATC.Convoy

variable {κ : Type}

/-! ## Records with one more fact -/

section Lists

variable {x z : Fact} {P : List Fact → Prop} {fs : List Fact}

theorem occurs_snoc : Occurs x P (fs ++ [z]) ↔ Occurs x P fs ∨ (z = x ∧ P fs) := by
  constructor
  · rintro ⟨u, w, eq, p⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', y, rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr ⟨rfl, p⟩
    · have eq' : fs ++ [z] = (u ++ x :: w') ++ [y] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      exact .inl ⟨u, w', rfl, p⟩
  · rintro (⟨u, w, rfl, p⟩ | ⟨rfl, p⟩)
    · exact ⟨u, w ++ [z], by simp, p⟩
    · exact ⟨fs, [], rfl, p⟩

theorem live_snoc {start : List Fact → Fact → Prop} {stop : Fact → Prop} :
    Live start stop (fs ++ [z]) ↔ start fs z ∨ (Live start stop fs ∧ ¬stop z) := by
  constructor
  · rintro ⟨u, x, w, eq, st, sp⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', y, rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl st
    · have eq' : fs ++ [z] = (u ++ x :: w') ++ [y] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      exact .inr ⟨⟨u, x, w', rfl, st, fun y m => sp y (by simp [m])⟩, sp _ (by simp)⟩
  · rintro (st | ⟨⟨u, x, w, rfl, st, sp⟩, nz⟩)
    · exact ⟨fs, z, [], rfl, st, by simp⟩
    · refine ⟨u, x, w ++ [z], by simp, st, fun y m => ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact sp y m
      · rw [List.mem_singleton] at m
        exact m ▸ nz

theorem occurs_append (h : Occurs x P fs) (t : List Fact) : Occurs x P (fs ++ t) := by
  obtain ⟨u, w, rfl, p⟩ := h
  exact ⟨u, w ++ t, by simp, p⟩

theorem not_occurs_nil : ¬Occurs x P [] := by
  rintro ⟨u, w, eq, _⟩
  simp at eq

theorem not_live_nil {start : List Fact → Fact → Prop} {stop : Fact → Prop} :
    ¬Live start stop [] := by
  rintro ⟨u, x, w, eq, _⟩
  simp at eq

end Lists

section Named

variable {z : Fact} {fs : List Fact} {r0 : Runway} {p : Bool}

theorem occupied_snoc : Occupied (fs ++ [z]) ↔ z = .entered ∨ (Occupied fs ∧ z ≠ .clear) :=
  live_snoc

theorem site_snoc : Site (fs ++ [z]) ↔ z = .siteActive ∨ (Site fs ∧ z ≠ .siteClosed) :=
  live_snoc

theorem inArea_snoc :
    InSafetyArea (fs ++ [z]) ↔ z = .rsaEnter ∨ (InSafetyArea fs ∧ z ≠ .rsaExit) :=
  live_snoc

theorem radio_snoc : Radio (fs ++ [z]) ↔ z = .radio ∨ (Radio fs ∧ z ≠ .radioLost) :=
  live_snoc

theorem working_snoc :
    Working r0 (fs ++ [z]) ↔ z = .work r0 ∨ (Working r0 fs ∧ z ≠ .workEnd r0) :=
  live_snoc

theorem coveredBy_snoc {r : Runway} :
    CoveredBy r (fs ++ [z]) ↔
      z = .cover r ∨ (CoveredBy r fs ∧ ¬(z = .restrict ∨ z = .workEnd r ∨ z.isCover = true)) :=
  live_snoc

theorem closed_snoc :
    Closed r0 (fs ++ [z]) ↔ z = .closed r0 ∨ (Closed r0 fs ∧ z ≠ .reopened r0) :=
  live_snoc

theorem transit_snoc :
    Transit r0 p (fs ++ [z]) ↔ (z = .cross r0 ∧ (p = false ∨ .prior ∈ fs)) ∨
      (Transit r0 p fs ∧ ¬(z = .cancel ∨ z = .stopCall ∨ z = .clear)) :=
  live_snoc

theorem agreement_snoc : Agreement r0 (fs ++ [z]) ↔ Agreement r0 fs ∨ z = .loa r0 := by
  simp [Agreement, eq_comm]

theorem areaAgreement_snoc :
    AreaAgreement r0 (fs ++ [z]) ↔ AreaAgreement r0 fs ∨ z = .rsaLoa r0 := by
  simp [AreaAgreement, eq_comm]

theorem prior_snoc : Fact.prior ∈ fs ++ [z] ↔ Fact.prior ∈ fs ∨ z = .prior := by
  simp [eq_comm]

theorem conflict_snoc :
    Conflict r0 p (fs ++ [z]) ↔ Conflict r0 p fs ∨ (z = .entered ∧ ¬Authorized r0 p fs) :=
  occurs_snoc

theorem premature_snoc :
    Premature r0 p (fs ++ [z]) ↔ Premature r0 p fs ∨ (z = .cross r0 ∧ p = true ∧ .prior ∉ fs) :=
  occurs_snoc

theorem areaConflict_snoc :
    AreaConflict r0 (fs ++ [z]) ↔
      AreaConflict r0 fs ∨ (z = .rsaEnter ∧ ¬(AreaAgreement r0 fs ∧ Radio fs)) :=
  occurs_snoc

theorem crossed_snoc : Crossed (fs ++ [z]) ↔ Crossed fs ∨ (z = .clear ∧ Occupied fs) :=
  occurs_snoc

theorem malformed_snoc : Malformed (fs ++ [z]) ↔ Malformed fs ∨ (z = .clear ∧ ¬Occupied fs) :=
  occurs_snoc

end Named

/-! ## The issued-movement flags -/

theorem stepIssued_eq (r0 : Runway) (x : Issued.Flags) (f : Fact) :
    stepIssued r0 x f = match issuedFact r0 f with
      | some g => Issued.next x g
      | none => x := by
  cases f <;> simp only [stepIssued, issuedFact]
  split <;> rfl

theorem project_snoc (b : Binding κ) (fs : List Fact) (f : Fact) :
    project b (fs ++ [f]) =
      project b fs ++
        ((issuedFact b.runway f).map fun g => (⟨b.visit, g⟩ : Issued.Event κ)).toList := by
  unfold project
  rw [List.filterMap_append]
  cases h : issuedFact b.runway f <;> simp [h]

variable [DecidableEq κ]

theorem replay_snoc (b : Binding κ) (fs : List Fact) (f : Fact) :
    Issued.replay b.visit (project b (fs ++ [f])) =
      stepIssued b.runway (Issued.replay b.visit (project b fs)) f := by
  rw [project_snoc, stepIssued_eq]
  cases issuedFact b.runway f with
  | none => simp
  | some g => simp [Issued.replay_concat]

/-! ## The meaning of the flags -/

structure Holds (b : Binding κ) (fs : List Fact) (s : Member) : Prop where
  issued : s.issued = Issued.replay b.visit (project b fs)
  occupied : s.occupied = true ↔ Occupied fs
  site : s.site = true ↔ Site fs
  inArea : s.inArea = true ↔ InSafetyArea fs
  radio : s.radio = true ↔ Radio fs
  working : s.working = true ↔ Working b.runway fs
  covered : s.covered = true ↔ Covered fs
  cover : ∀ r, CoveredBy r fs ↔ s.covered = true ∧ s.coverRunway = r
  canonical : s.covered = false → s.coverRunway = noRunway
  closed : s.closed = true ↔ Closed b.runway fs
  transit : s.transit = true ↔ Transit b.runway b.predecessor fs
  agreement : s.agreement = true ↔ Agreement b.runway fs
  areaAgreement : s.areaAgreement = true ↔ AreaAgreement b.runway fs
  prior : s.prior = true ↔ Fact.prior ∈ fs
  conflict : s.conflict = true ↔ Conflict b.runway b.predecessor fs
  premature : s.premature = true ↔ Premature b.runway b.predecessor fs
  areaConflict : s.areaConflict = true ↔ AreaConflict b.runway fs
  crossed : s.crossed = true ↔ Crossed fs
  malformed : s.malformed = true ↔ Malformed fs

theorem holds_nil (b : Binding κ) : Holds b [] {} := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Occupied, Site, InSafetyArea, Radio, Working, Covered, CoveredBy, Closed, Transit,
      Agreement, AreaAgreement, Conflict, Premature, AreaConflict, Crossed, Malformed,
      not_live_nil, not_occurs_nil]

omit [DecidableEq κ] in
/-- Coverage after one more fact: a determination names its runway, and a restriction, the end of
the covering work, or a newer determination ends it. -/
theorem cover_step {b : Binding κ} {fs : List Fact} {s : Member}
    (hcov : ∀ r, CoveredBy r fs ↔ s.covered = true ∧ s.coverRunway = r) (f : Fact) (r : Runway) :
    CoveredBy r (fs ++ [f]) ↔ (step b s f).covered = true ∧ (step b s f).coverRunway = r := by
  rw [coveredBy_snoc, hcov]
  cases f
  case workEnd r0 =>
    simp only [step]
    split
    · rename_i hw
      obtain ⟨c, e⟩ := hw
      subst e
      split <;> simp [Fact.isCover] <;> grind
    · rename_i hw
      split <;> simp [Fact.isCover] <;> grind
  case cover r0 => simp [step, Fact.isCover]
  all_goals first
    | (simp only [step]; split <;> simp [Fact.isCover])
    | simp [step, Fact.isCover]

omit [DecidableEq κ] in
theorem canonical_step {b : Binding κ} {s : Member}
    (hcan : s.covered = false → s.coverRunway = noRunway) (f : Fact) :
    (step b s f).covered = false → (step b s f).coverRunway = noRunway := by
  cases f
  case workEnd r0 =>
    simp only [step]
    split
    · simp
    · split <;> simpa using hcan
  all_goals first
    | (simp only [step]; split <;> simpa using hcan)
    | exact hcan
    | simp [step]

theorem covered_of_cover {fs : List Fact} {c : Bool} {x : Runway}
    (h : ∀ r, CoveredBy r fs ↔ c = true ∧ x = r) : c = true ↔ Covered fs := by
  constructor
  · intro hc
    exact ⟨x, (h x).mpr ⟨hc, rfl⟩⟩
  · rintro ⟨r, hr⟩
    exact ((h r).mp hr).1

omit [DecidableEq κ] in
theorem step_issued (b : Binding κ) (s : Member) (f : Fact) :
    (step b s f).issued = stepIssued b.runway s.issued f := by
  cases f <;> simp only [step] <;> (repeat' split) <;> rfl

theorem holds_step {b : Binding κ} {fs : List Fact} {s : Member} (h : Holds b fs s) (f : Fact) :
    Holds b (fs ++ [f]) (step b s f) := by
  have issued : (step b s f).issued = Issued.replay b.visit (project b (fs ++ [f])) := by
    rw [step_issued, replay_snoc, h.issued]
  have cover := cover_step (b := b) h.cover f
  have canonical := canonical_step (b := b) h.canonical f
  have covered := covered_of_cover cover
  obtain ⟨-, ho, hs, ha, hr, hw, hc, -, -, hcl, ht, hag, haa, hp, hcf, hpr, hac, hcr, hm⟩ := h
  refine ⟨issued, ?_, ?_, ?_, ?_, ?_, covered, cover, canonical, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩ <;>
    simp only [occupied_snoc, site_snoc, inArea_snoc, radio_snoc, working_snoc,
      closed_snoc, transit_snoc, agreement_snoc, areaAgreement_snoc, prior_snoc, conflict_snoc,
      premature_snoc, areaConflict_snoc, crossed_snoc, malformed_snoc, Authorized, ← ho, ← hs,
      ← ha, ← hr, ← hw, ← hc, ← hcl, ← ht, ← hag, ← haa, ← hp, ← hcf, ← hpr, ← hac, ← hcr,
      ← hm] <;>
    cases f <;>
    first
      | (rename_i r
         by_cases hr : r = b.runway
         · subst hr
           simp [step] <;> grind
         · simp [step, hr] <;> grind)
      | (simp [step, Member.authorized] <;> grind)

omit [DecidableEq κ] in
theorem run_snoc (b : Binding κ) (fs : List Fact) (f : Fact) :
    run b (fs ++ [f]) = step b (run b fs) f :=
  List.foldl_append

/-- The state after every record has the meaning of that record. -/
theorem holds_run (b : Binding κ) (fs : List Fact) : Holds b fs (run b fs) := by
  induction fs using Issued.concat_induction with
  | nil => exact holds_nil b
  | concat fs f ih => rw [run_snoc]; exact holds_step ih f

/-- The project duty after every record. -/
theorem unresolved_run (b : Binding κ) (fs : List Fact) :
    (run b fs).issued.unresolved = true ↔ Unresolved b fs := by
  rw [(holds_run b fs).issued]
  exact Issued.unresolved_iff

/-! ## What one visit's state says -/

theorem summary_spec (b : Binding κ) (fs : List Fact) :
    let m := (run b fs).summary b
    m.runway = b.runway ∧ (m.malformed = true ↔ Malformed fs) ∧
      (m.occupies = true ↔ Occupies fs) ∧ (m.outstanding = true ↔ Outstanding b fs) := by
  have h := holds_run b fs
  have u := unresolved_run b fs
  refine ⟨rfl, h.malformed, ?_, ?_⟩
  · simp only [Member.summary, Occupies, ← h.occupied, ← h.site, Bool.or_eq_true]
  · simp only [Member.summary, Outstanding, AreaUnpermitted, ← u, ← h.closed, ← h.agreement,
      ← h.inArea, ← h.areaAgreement, ← h.radio, ← h.working, ← h.covered, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    grind

/-- Two records that leave the same state satisfy the same criteria. -/
theorem same_run {b : Binding κ} {fs gs : List Fact} (eq : run b fs = run b gs) :
    (Occupies fs ↔ Occupies gs) ∧ (Unresolved b fs ↔ Unresolved b gs) ∧
      (Outstanding b fs ↔ Outstanding b gs) ∧ (Malformed fs ↔ Malformed gs) ∧
      (Authorized b.runway b.predecessor fs ↔ Authorized b.runway b.predecessor gs) ∧
      (Conflict b.runway b.predecessor fs ↔ Conflict b.runway b.predecessor gs) ∧
      (Premature b.runway b.predecessor fs ↔ Premature b.runway b.predecessor gs) ∧
      (AreaConflict b.runway fs ↔ AreaConflict b.runway gs) ∧ (Crossed fs ↔ Crossed gs) := by
  have sf := summary_spec b fs
  have sg := summary_spec b gs
  have hf := holds_run b fs
  have hg := holds_run b gs
  rw [eq] at sf hf
  refine ⟨sf.2.2.1.symm.trans sg.2.2.1, ?_, sf.2.2.2.symm.trans sg.2.2.2,
    sf.2.1.symm.trans sg.2.1, ?_, hf.conflict.symm.trans hg.conflict,
    hf.premature.symm.trans hg.premature, hf.areaConflict.symm.trans hg.areaConflict,
    hf.crossed.symm.trans hg.crossed⟩
  · rw [← unresolved_run, ← unresolved_run, eq]
  · simp only [Authorized, ← hf.transit, ← hf.working, ← hf.closed, ← hf.agreement,
      ← hf.covered, hg.transit, hg.working, hg.closed, hg.agreement, hg.covered]

/-- Facts that change no flag of the visit with binding `b`: a readback, an emergency call, a
proposal, and every instruction, authorization, closure, or agreement that names another runway.
The end of work on another runway is not neutral, since it ends coverage by that work. -/
def Neutral (b : Binding κ) : Fact → Prop
  | .readback | .emergencyCall | .proposed => True
  | .cross r | .work r | .closed r | .reopened r | .loa r | .rsaLoa r => r ≠ b.runway
  | _ => False

omit [DecidableEq κ] in
theorem step_neutral {b : Binding κ} {f : Fact} (n : Neutral b f) (s : Member) :
    step b s f = s := by
  cases f <;> simp only [Neutral] at n
  all_goals first
    | simp [step, stepIssued, Issued.next, n]
    | simp [step, stepIssued, Issued.next]

/-- A neutral fact changes none of the criteria: an emergency call is no evidence of clearing, a
proposal opens no duty, and no instruction, authorization, closure, or agreement that names
another runway authorizes this one, closes it, or opens a duty on it. -/
theorem neutral_criteria {b : Binding κ} {f : Fact} (n : Neutral b f) (fs : List Fact) :
    (Occupies (fs ++ [f]) ↔ Occupies fs) ∧ (Unresolved b (fs ++ [f]) ↔ Unresolved b fs) ∧
      (Outstanding b (fs ++ [f]) ↔ Outstanding b fs) ∧ (Malformed (fs ++ [f]) ↔ Malformed fs) ∧
      (Authorized b.runway b.predecessor (fs ++ [f]) ↔ Authorized b.runway b.predecessor fs) ∧
      (Conflict b.runway b.predecessor (fs ++ [f]) ↔ Conflict b.runway b.predecessor fs) ∧
      (Premature b.runway b.predecessor (fs ++ [f]) ↔ Premature b.runway b.predecessor fs) ∧
      (AreaConflict b.runway (fs ++ [f]) ↔ AreaConflict b.runway fs) ∧
      (Crossed (fs ++ [f]) ↔ Crossed fs) :=
  same_run (by rw [run_snoc, step_neutral n])

/-- A stop transmission ends the authority of a crossing instruction and is no evidence of
clearing or of release: it leaves known occupancy, the project duty, the unresolved-member
criterion, a completed crossing, and the record's form unchanged. -/
theorem stop_not_clearing (b : Binding κ) (fs : List Fact) :
    ¬Transit b.runway b.predecessor (fs ++ [.stopCall]) ∧
      (Occupies (fs ++ [.stopCall]) ↔ Occupies fs) ∧
      (Unresolved b (fs ++ [.stopCall]) ↔ Unresolved b fs) ∧
      (Outstanding b (fs ++ [.stopCall]) ↔ Outstanding b fs) ∧
      (Crossed (fs ++ [.stopCall]) ↔ Crossed fs) ∧
      (Malformed (fs ++ [.stopCall]) ↔ Malformed fs) := by
  have hs := (summary_spec b (fs ++ [.stopCall])).2.2.2
  have hf := (summary_spec b fs).2.2.2
  have run_eq : (run b (fs ++ [.stopCall])).issued = (run b fs).issued := by
    rw [run_snoc, step_issued]
    rfl
  have summary_eq : (run b (fs ++ [.stopCall])).summary b = (run b fs).summary b := by
    rw [run_snoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [transit_snoc]
  · simp [Occupies, occupied_snoc, site_snoc]
  · rw [← unresolved_run, ← unresolved_run, run_eq]
  · rw [← hs, ← hf, summary_eq]
  · simp [crossed_snoc]
  · simp [malformed_snoc]

/-- While the participant is on the runway, the issued-movement flags hold an opening with an
entry and no clear observation or completion after it. -/
def OnRunway (s : Member) : Prop :=
  s.occupied = true → s.issued.opened = true ∧ s.issued.entered = true ∧
    s.issued.clear = false ∧ s.issued.completed = false

omit [DecidableEq κ] in
theorem onRunway_step {b : Binding κ} {s : Member} (h : OnRunway s) (f : Fact) :
    OnRunway (step b s f) := by
  unfold OnRunway at *
  cases f <;> simp only [step, stepIssued, Issued.next] <;> (repeat' split) <;> simp_all

omit [DecidableEq κ] in
theorem onRunway_run (b : Binding κ) (fs : List Fact) : OnRunway (run b fs) := by
  induction fs using Issued.concat_induction with
  | nil => simp [OnRunway, run]
  | concat fs f ih => rw [run_snoc]; exact onRunway_step ih f

/-- Occupancy by an entry implies the open project duty, so the unresolved-member criterion covers
every participant whose entry occupies the runway. -/
theorem occupied_unresolved (b : Binding κ) {fs : List Fact} (h : Occupied fs) :
    Unresolved b fs := by
  rw [← unresolved_run]
  obtain ⟨o, e, -, c⟩ := onRunway_run b fs ((holds_run b fs).occupied.mpr h)
  simp [Issued.Flags.unresolved, o, e, c]

/-! ## Properties of the criteria -/

section Properties

variable {fs : List Fact} {r0 : Runway} {p : Bool}

omit [DecidableEq κ]

/-- An observed entry establishes occupancy, whatever authorized it. -/
theorem entry_occupies (fs : List Fact) : Occupies (fs ++ [.entered]) :=
  .inl (occupied_snoc.mpr (.inl rfl))

/-- No later fact authorizes an observed conflict. -/
theorem conflict_persists (h : Conflict r0 p fs) (t : List Fact) : Conflict r0 p (fs ++ t) :=
  occurs_append h t

/-- A completed crossing ends a transit authorization and no work authorization. -/
theorem clear_ends_transit (fs : List Fact) :
    ¬Transit r0 p (fs ++ [.clear]) ∧ (Working r0 (fs ++ [.clear]) ↔ Working r0 fs) := by
  simp [transit_snoc, working_snoc]

/-- A work authorization lasts until its explicit end. -/
theorem working_lasts (h : Working r0 fs) (t : List Fact) (none : Fact.workEnd r0 ∉ t) :
    Working r0 (fs ++ t) := by
  induction t using Issued.concat_induction with
  | nil => simpa using h
  | concat t f ih =>
    rw [← List.append_assoc, working_snoc]
    simp only [List.mem_append, List.mem_singleton, not_or] at none
    exact .inr ⟨ih none.1, fun e => none.2 e.symm⟩

/-- A crossing instruction never authorizes runway operations, and a runway is closed only by
an explicit closure. -/
theorem transit_not_work (fs : List Fact) (r : Runway) :
    (Working r0 (fs ++ [.cross r]) ↔ Working r0 fs) ∧ (Closed r0 fs → .closed r0 ∈ fs) := by
  refine ⟨by simp [working_snoc], ?_⟩
  rintro ⟨u, x, w, rfl, rfl, _⟩
  simp

end Properties

/-! ## Rosters -/

theorem tally_fold (r : Runway) (ms : List (Binding κ × List Fact)) (t : Tally) :
    let t' := ms.foldl (fun t m => tally r t ((run m.1 m.2).summary m.1)) t
    (t'.occupied = true ↔ t.occupied = true ∨ ∃ m ∈ ms, m.1.runway = r ∧ Occupies m.2) ∧
    (t'.blocked = true ↔ t.blocked = true ∨ ∃ m ∈ ms, m.1.runway = r ∧ Outstanding m.1 m.2) ∧
    (t'.doubtful = true ↔ t.doubtful = true ∨ ∃ m ∈ ms, m.1.runway = r ∧ Malformed m.2) := by
  induction ms generalizing t with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons]
    obtain ⟨o, bl, d⟩ := ih (tally r t ((run m.1 m.2).summary m.1))
    obtain ⟨hr, hm, ho, hb⟩ := summary_spec m.1 m.2
    rw [o, bl, d]
    by_cases eq : m.1.runway = r
    · simp only [tally, hr, eq, ite_true, Bool.or_eq_true, hm, ho, hb, List.mem_cons,
        exists_eq_or_imp]
      grind
    · simp only [tally, hr, eq, ite_false, List.mem_cons, exists_eq_or_imp, false_and, false_or]
      grind

theorem assess_spec (r : Runway) (ro : Roster κ) :
    ((assess r ro).occupied = true ↔ Shows r ro fun _ fs => Occupies fs) ∧
    ((assess r ro).blocked = true ↔ Shows r ro Outstanding) ∧
    ((assess r ro).doubtful = true ↔ Doubtful r ro) := by
  obtain ⟨o, bl, d⟩ := tally_fold r ro.members (Tally.start ro.complete)
  refine ⟨?_, ?_, ?_⟩
  · simpa [assess, Tally.start, Shows] using o
  · simpa [assess, Tally.start, Shows] using bl
  · simpa [assess, Tally.start, Doubtful] using d

/-- The universal criterion of known occupancy, for every finite roster. -/
theorem verdict_iff (r : Runway) (ro : Roster κ) (v : Verdict) :
    (assess r ro).verdict = v ↔ Occupancy r ro v := by
  obtain ⟨o, -, d⟩ := assess_spec r ro
  unfold Tally.verdict
  cases ho : (assess r ro).occupied <;> cases hd : (assess r ro).doubtful <;> cases v <;>
    simp_all [Occupancy]

/-- The project criterion for a conflicting grant, for every finite roster. -/
theorem grant_iff (r : Runway) (ro : Roster κ) (g : Grant) :
    (assess r ro).grant = g ↔ Permits r ro g := by
  obtain ⟨-, bl, d⟩ := assess_spec r ro
  unfold Tally.grant
  cases hb : (assess r ro).blocked <;> cases hd : (assess r ro).doubtful <;> cases g <;>
    simp_all [Permits]

/-- An incomplete roster never yields a free runway or an allowed grant, even when it lists no
participant. -/
theorem incomplete_not_free (r : Runway) (ro : Roster κ) (h : ro.complete = false) :
    (assess r ro).verdict ≠ .free ∧ (assess r ro).grant ≠ .allowed := by
  constructor
  · intro free
    exact ((verdict_iff r ro .free).mp free).2 (.inl h)
  · intro allowed
    exact ((grant_iff r ro .allowed).mp allowed).2 (.inl h)

theorem verdict_eq (r : Runway) (ro : Roster κ) : (assess r ro).verdict = occupancy r ro := by
  unfold occupancy
  split
  · exact (verdict_iff r ro _).mpr ‹_›
  split
  · exact (verdict_iff r ro _).mpr ‹_›
  · apply (verdict_iff r ro _).mpr
    refine ⟨‹¬Occupancy r ro .occupied›, fun d => ‹¬Occupancy r ro .unknown› ⟨?_, d⟩⟩
    exact ‹¬Occupancy r ro .occupied›

theorem grant_eq (r : Runway) (ro : Roster κ) : (assess r ro).grant = permits r ro := by
  unfold permits
  split
  · exact (grant_iff r ro _).mpr ‹_›
  split
  · exact (grant_iff r ro _).mpr ‹_›
  · apply (grant_iff r ro _).mpr
    refine ⟨‹¬Permits r ro .blocked›, fun d => ‹¬Permits r ro .unknown› ⟨?_, d⟩⟩
    exact ‹¬Permits r ro .blocked›

/-! ## Several visits in one stream -/

theorem facts_snoc (k : κ) (h : List (Input κ)) (i : Input κ) :
    facts k (h ++ [i]) = if i.key = k then facts k h ++ [i.fact] else facts k h := by
  unfold facts
  by_cases eq : i.key = k <;> simp [eq]

/-- The state of a visit is its monitor's state after its own facts, whatever the other visits'
facts in the stream. -/
theorem trace_eq (b : Binding κ) (h : List (Input κ)) :
    trace b h = run b (facts b.visit.key h) := by
  induction h using Issued.concat_induction with
  | nil => rfl
  | concat h i ih =>
    rw [trace, List.foldl_append, ← trace, ih, facts_snoc]
    simp only [List.foldl_cons, List.foldl_nil, observe]
    by_cases eq : i.key = b.visit.key <;> simp [eq, run_snoc]

/-- Facts of other visits, another member's response or completion among them, leave the state
of the visit unchanged. -/
theorem trace_others (b : Binding κ) (h t : List (Input κ))
    (others : ∀ i ∈ t, i.key ≠ b.visit.key) : trace b (h ++ t) = trace b h := by
  have none : facts b.visit.key t = [] := by
    simp only [facts, List.filterMap_eq_nil_iff]
    intro i mem
    simp [others i mem]
  have split : facts b.visit.key (h ++ t) = facts b.visit.key h ++ facts b.visit.key t := by
    simp [facts, List.filterMap_append]
  rw [trace_eq, trace_eq, split, none, List.append_nil]

/-- An instruction to a group reaches each addressed visit once for each time the group names
it, and no other visit. -/
theorem facts_group (k : κ) (ks : List κ) (f : Fact) :
    facts k (group ks f) = (ks.filter (· = k)).map fun _ => f := by
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    by_cases eq : j = k <;> simp_all [facts, group]

end Demos.ATC.Convoy
