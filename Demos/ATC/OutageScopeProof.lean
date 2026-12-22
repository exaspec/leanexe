module

public import Demos.ATC.OutageScope
public import Demos.ATC.OutageExport

@[expose] public section

/-! The host rule for movements of uncertain air carrier status against every attribution.

An uncertain movement enters the outage checker's state only through the `operated` flag, and
monotonically: `run_between` shows that the state of the record of any attribution agrees with the
state of the lower history except in `operated`, which lies between the lower and the upper
history's.  So the words of any attribution are those of the lower or of the upper history
(`words_between`), and the two histories differ at most in the facts word and the operations
finding (`others_equal`).  `settled` gives the host's operations finding as the code of `Settled`:
the outcome of every attribution when the two histories agree, unknown included, and unknown when
two attributions give different outcomes.  `others_spec` gives the other six findings as those of every
attribution, and `capability_independent` and `scope_joint` give the capability now and the joint
decision of a proposed operation, which no attribution changes.  `ScopeCalls` states the real calls
of the compiled outage checker on the two histories after every prefix of every stream. -/

namespace Demos.ATC.Outage.Scope

open Demos.ATC.Outage Demos.ATC.Outage.Words
open Demos.ATC.Rescue (Outcome Outcome.code Outcome.code_inj)

/-! ## The projection keeps every event, key, and time -/

theorem project_append (α : Nat → Bool) (es fs : List Observed) :
    project α (es ++ fs) = project α es ++ project α fs := by
  simp [project]

/-- Every event of the stream stays in its position with its key and time, and every act other
than a movement stays as it is. -/
theorem project_frame (α : Nat → Bool) (es : List Observed) :
    project α es = es.map (Observed.resolve α) ∧
      (∀ e : Observed, (e.resolve α).key = e.key ∧ (e.resolve α).time = e.time) ∧
      ∀ a : Act, Entry.resolve α (.act a) = a :=
  ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem project_keys {α : Nat → Bool} {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0) :
    ∀ f ∈ project α es, f.key ≠ 0 := by
  intro f hf
  simp only [project, List.mem_map] at hf
  obtain ⟨e, he, rfl⟩ := hf
  exact keys e he

/-- The entries of the change `k`, with their times. -/
def sourceOf (k : UInt64) (es : List Observed) : List (Entry × UInt64) :=
  (es.filter fun e => e.key == k).map fun e => (e.entry, e.time)

def resolveP (α : Nat → Bool) (x : Entry × UInt64) : Act × UInt64 := (x.1.resolve α, x.2)

theorem recordOf_project (α : Nat → Bool) (k : UInt64) (es : List Observed) :
    recordOf k (project α es) = (sourceOf k es).map (resolveP α) := by
  simp [recordOf, project, sourceOf, resolveP, List.filter_map, Function.comp_def]

/-! ## One step changes `operated` monotonically and nothing else differently -/

/-- Whether the step on the tag `tag` at time `t` sets `operated`. -/
def opCond (s : State) (tag t : UInt64) : Bool :=
  !s.conflict && s.started && !decide (t < s.last) && tag == 6 && !s.restored

theorem step_frame (s : State) (b : Bool) (tag x y z t : UInt64) :
    step { s with operated := b } tag x y z t =
      { step s tag x y z t with operated := b || opCond s tag t } := by
  rcases s with ⟨last, started, conflict, unable, zero, passed, cd, cm, nd, nm, sd, sm, id, im,
    restored, operated, closed, closedMay⟩
  cases conflict <;> cases started <;> by_cases t1 : tag = 1 <;> by_cases lt : t < last <;>
    simp [step, advance, opCond, t1, lt]

theorem step_operated (s : State) (tag x y z t : UInt64) :
    (step s tag x y z t).operated = (s.operated || opCond s tag t) := by
  rcases s with ⟨last, started, conflict, unable, zero, passed, cd, cm, nd, nm, sd, sm, id, im,
    restored, operated, closed, closedMay⟩
  cases conflict <;> cases started <;> by_cases t1 : tag = 1 <;> by_cases lt : t < last <;>
    simp [step, advance, opCond, t1, lt]

theorem step_movement (s : State) (t : UInt64) :
    step s 6 0 0 0 t = { step s 8 0 0 0 t with operated := s.operated || opCond s 6 t } := by
  rcases s with ⟨last, started, conflict, unable, zero, passed, cd, cm, nd, nm, sd, sm, id, im,
    restored, operated, closed, closedMay⟩
  cases conflict <;> cases started <;> by_cases lt : t < last <;>
    simp [step, advance, opCond, lt]

theorem update_update (s : State) (v w : Bool) :
    { { s with operated := v } with operated := w } = { s with operated := w } := rfl

/-- One event that every attribution resolves alike. -/
theorem same_act (L : State) (a u : Bool) (c : Act) (t : UInt64) (la : L.operated = true → a = true)
    (au : a = true → u = true) :
    ∃ a' u' : Bool,
      step { L with operated := a } c.tag c.x c.y c.z t =
        { step L c.tag c.x c.y c.z t with operated := a' } ∧
      step { L with operated := u } c.tag c.x c.y c.z t =
        { step L c.tag c.x c.y c.z t with operated := u' } ∧
      ((step L c.tag c.x c.y c.z t).operated = true → a' = true) ∧ (a' = true → u' = true) := by
  refine ⟨_, _, step_frame L a _ _ _ _ _, step_frame L u _ _ _ _ _, ?_, ?_⟩
  · rw [step_operated]
    simp only [Bool.or_eq_true]
    rintro (h | h)
    · exact .inl (la h)
    · exact .inr h
  · simp only [Bool.or_eq_true]
    rintro (h | h)
    · exact .inl (au h)
    · exact .inr h

/-- An uncertain movement: the lower history takes it as `Act.clock`, the upper as
`Act.operation`, and the attribution as `b` says. -/
theorem uncertain_act (L : State) (a u b : Bool) (t : UInt64) (la : L.operated = true → a = true)
    (au : a = true → u = true) :
    ∃ a' u' : Bool,
      step { L with operated := a } (if b = true then Act.operation else Act.clock).tag
          (if b = true then Act.operation else Act.clock).x
          (if b = true then Act.operation else Act.clock).y
          (if b = true then Act.operation else Act.clock).z t =
        { step L Act.clock.tag Act.clock.x Act.clock.y Act.clock.z t with operated := a' } ∧
      step { L with operated := u } Act.operation.tag Act.operation.x Act.operation.y
          Act.operation.z t =
        { step L Act.clock.tag Act.clock.x Act.clock.y Act.clock.z t with operated := u' } ∧
      ((step L Act.clock.tag Act.clock.x Act.clock.y Act.clock.z t).operated = true →
        a' = true) ∧ (a' = true → u' = true) := by
  have c8 : opCond L 8 t = false := by simp [opCond]
  have l8 : (step L 8 0 0 0 t).operated = L.operated := by rw [step_operated, c8, Bool.or_false]
  have up : step { L with operated := u } 6 0 0 0 t =
      { step L 8 0 0 0 t with operated := u || opCond L 6 t } := by
    rw [step_frame, step_movement, update_update]
  simp only [Act.tag, Act.x, Act.y, Act.z]
  cases b
  · refine ⟨a, u || opCond L 6 t, ?_, up, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [step_frame, c8, Bool.or_false]
    · rw [l8]; exact la
    · intro h; simp [au h]
  · refine ⟨a || opCond L 6 t, u || opCond L 6 t, ?_, up, ?_, ?_⟩
    · simp only [↓reduceIte]
      rw [step_frame, step_movement, update_update]
    · rw [l8]; intro h; simp [la h]
    · simp only [Bool.or_eq_true]
      rintro (h | h)
      · exact .inl (au h)
      · exact .inr h

/-- The state of the record of any attribution agrees with the lower history's except in
`operated`, which lies between the lower and the upper history's. -/
theorem run_between (α : Nat → Bool) (src : List (Entry × UInt64)) :
    ∃ a u : Bool,
      run (src.map (resolveP α)) = { run (src.map (resolveP fun _ => false)) with operated := a } ∧
      run (src.map (resolveP fun _ => true)) =
        { run (src.map (resolveP fun _ => false)) with operated := u } ∧
      ((run (src.map (resolveP fun _ => false))).operated = true → a = true) ∧
      (a = true → u = true) := by
  induction src using Demos.ATC.Issued.concat_induction with
  | nil => exact ⟨_, _, rfl, rfl, id, id⟩
  | concat src x ih =>
    obtain ⟨a, u, hA, hU, la, au⟩ := ih
    simp only [List.map_append, List.map_cons, List.map_nil, run_snoc, hA, hU]
    generalize run (src.map (resolveP fun _ => false)) = L at la ⊢
    rcases x with ⟨e, t⟩
    cases e with
    | act c => exact same_act L a u c t la au
    | movement m =>
      cases m with
      | carrier => exact same_act L a u .operation t la au
      | noncarrier => exact same_act L a u .clock t la au
      | uncertain m => exact uncertain_act L a u (α m) t la au

/-- The state of any attribution is the state of the lower or of the upper history. -/
theorem run_cases (α : Nat → Bool) (src : List (Entry × UInt64)) :
    run (src.map (resolveP α)) = run (src.map (resolveP fun _ => false)) ∨
      run (src.map (resolveP α)) = run (src.map (resolveP fun _ => true)) := by
  obtain ⟨a, u, hA, hU, la, au⟩ := run_between α src
  rw [hA, hU]
  generalize run (src.map (resolveP fun _ => false)) = L at la ⊢
  by_cases h : a = L.operated
  · left
    rw [h]
  · right
    have ha : a = true := by
      cases a
      · cases hl : L.operated
        · exact absurd hl.symm h
        · exact la hl
      · rfl
    rw [ha, au ha]

/-! ## The words of the two histories -/

/-- The six findings other than the operations finding. -/
def others (w : Ten) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
    w.2.2.2.2.2.2.2.2.2)

theorem results_operated (s : State) (b : Bool) :
    (results { s with operated := b }).1 = (results s).1 ∧
      (results { s with operated := b }).2.2.1 = (results s).2.2.1 ∧
      others (results { s with operated := b }) = others (results s) :=
  ⟨rfl, rfl, by
    rcases s with ⟨last, started, conflict, unable, zero, passed, cd, cm, nd, nm, sd, sm, id, im,
      restored, operated, closed, closedMay⟩
    cases conflict <;> cases started <;> rfl⟩

theorem words_eq {k : UInt64} (hk : k ≠ 0) {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0)
    (α : Nat → Bool) :
    outageWords k (project α es) = results (run ((sourceOf k es).map (resolveP α))) := by
  rw [outage_fold hk _ (project_keys keys), recordOf_project]

/-- The words of the change `k` under any attribution are those of the lower or of the upper
history. -/
theorem words_between {k : UInt64} (hk : k ≠ 0) {es : List Observed}
    (keys : ∀ e ∈ es, e.key ≠ 0) (α : Nat → Bool) :
    outageWords k (project α es) = outageWords k (lower es) ∨
      outageWords k (project α es) = outageWords k (upper es) := by
  simp only [lower, upper, words_eq hk keys]
  rcases run_cases α (sourceOf k es) with h | h
  · exact .inl (by rw [h])
  · exact .inr (by rw [h])

/-- The lower and the upper history give the same last time, duties word, and six findings other
than the operations finding, and so does every attribution. -/
theorem others_equal {k : UInt64} (hk : k ≠ 0) {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0)
    (α : Nat → Bool) :
    (outageWords k (project α es)).1 = (outageWords k (lower es)).1 ∧
      (outageWords k (project α es)).2.2.1 = (outageWords k (lower es)).2.2.1 ∧
      others (outageWords k (project α es)) = others (outageWords k (lower es)) := by
  have upper_eq : outageWords k (upper es) = results { run ((sourceOf k es).map
      (resolveP fun _ => false)) with operated := (run ((sourceOf k es).map
      (resolveP fun _ => true))).operated } := by
    obtain ⟨_, u, _, hU, _, _⟩ := run_between (fun _ => true) (sourceOf k es)
    simp only [upper, words_eq hk keys]
    rw [hU]
  rcases words_between hk keys α with h | h
  · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · rw [h, upper_eq]
    simp only [lower, words_eq hk keys]
    exact results_operated _ _

theorem ops_code (s : State) : ∃ o : Outcome, (findings s).2.2.2.2.1 = o.code := by
  unfold findings
  split
  · exact ⟨.inconsistent, rfl⟩
  split
  · exact ⟨.met, rfl⟩
  · dsimp only
    split
    · exact ⟨.met, rfl⟩
    split
    · split
      · exact ⟨.failed, rfl⟩
      · exact ⟨.unknown, rfl⟩
    split
    · exact ⟨.met, rfl⟩
    · exact ⟨.pending, rfl⟩

theorem ops_word {k : UInt64} (hk : k ≠ 0) {fs : List Event} (keys : ∀ f ∈ fs, f.key ≠ 0) :
    ∃ o : Outcome, (outageWords k fs).2.2.2.2.2.2.2.1 = o.code := by
  rw [outage_fold hk fs keys]
  exact ops_code _

/-! ## The host's findings against every attribution -/

theorem ops_spec {k : UInt64} (hk : k ≠ 0) {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0)
    (α : Nat → Bool) (o : Outcome) :
    (outageWords k (project α es)).2.2.2.2.2.2.2.1 = o.code ↔
      Operations (recordOf k (project α es)) o :=
  (outage_findings hk (project α es) (project_keys keys) o).2.2.2.2.1

/-- A common operations finding of the two histories is the finding of every attribution. -/
theorem definitive {k : UInt64} (hk : k ≠ 0) {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0)
    (common : (outageWords k (lower es)).2.2.2.2.2.2.2.1 =
      (outageWords k (upper es)).2.2.2.2.2.2.2.1) (α : Nat → Bool) :
    (outageWords k (project α es)).2.2.2.2.2.2.2.1 = (outageWords k (lower es)).2.2.2.2.2.2.2.1 := by
  rcases words_between hk keys α with h | h <;> rw [h]
  exact common.symm

/-- The host's operations finding is the code of `Settled`: the outcome of every attribution when
the two histories agree, unknown included, and unknown when two attributions give different
outcomes. -/
theorem settled {k : UInt64} (hk : k ≠ 0) {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0)
    (o : Outcome) : (scope k es).2.2.2.2.1 = o.code ↔ Settled k es o := by
  have hs : (scope k es).2.2.2.2.1 =
      if (outageWords k (lower es)).2.2.2.2.2.2.2.1 = (outageWords k (upper es)).2.2.2.2.2.2.2.1
      then (outageWords k (lower es)).2.2.2.2.2.2.2.1 else 4 := by
    simp [scope, assess]
  have hL := ops_spec hk keys (fun _ => false)
  have hU := ops_spec hk keys (fun _ => true)
  rw [hs]
  split
  · next common =>
    have all := definitive hk keys common
    constructor
    · intro h
      exact .inl fun α => (ops_spec hk keys α o).mp (by rw [all α, h])
    · rintro (h | ⟨-, α, β, o₁, o₂, ne, h₁, h₂⟩)
      · exact (hL o).mpr (h _)
      · have e₁ := (ops_spec hk keys α o₁).mpr h₁
        have e₂ := (ops_spec hk keys β o₂).mpr h₂
        rw [all] at e₁ e₂
        exact absurd (Outcome.code_inj.mp (e₁.symm.trans e₂)) ne
  · next differ =>
    constructor
    · intro h
      have hu : o = .unknown := Outcome.code_inj.mp (h.symm.trans rfl)
      obtain ⟨o₁, e₁⟩ := ops_word hk (project_keys keys (α := fun _ => false))
      obtain ⟨o₂, e₂⟩ := ops_word hk (project_keys keys (α := fun _ => true))
      refine .inr ⟨hu, fun _ => false, fun _ => true, o₁, o₂, fun eq => differ ?_,
        (hL o₁).mp e₁, (hU o₂).mp e₂⟩
      simp only [lower, upper]
      rw [e₁, e₂, eq]
    · rintro (h | ⟨rfl, -⟩)
      · exact absurd (((hL o).mpr (h _)).trans ((hU o).mpr (h _)).symm) differ
      · rfl

/-- Conversely, an operations word that every attribution gives is the word of both histories and
the host's operations finding. -/
theorem definitive_converse {k : UInt64} {es : List Observed} {w : UInt64}
    (all : ∀ α : Nat → Bool, (outageWords k (project α es)).2.2.2.2.2.2.2.1 = w) :
    (outageWords k (lower es)).2.2.2.2.2.2.2.1 = w ∧
      (outageWords k (upper es)).2.2.2.2.2.2.2.1 = w ∧ (scope k es).2.2.2.2.1 = w := by
  have l : (outageWords k (lower es)).2.2.2.2.2.2.2.1 = w := all _
  have u : (outageWords k (upper es)).2.2.2.2.2.2.2.1 = w := all _
  refine ⟨l, u, ?_⟩
  simp [scope, assess, l, u]

/-- An attribution exists: the lower history is one. -/
theorem exists_attribution (es : List Observed) : ∃ α : Nat → Bool, project α es = lower es :=
  ⟨_, rfl⟩

/-- Every attribution gives exactly one operations outcome, so with `exists_attribution` the
universal of `Settled` is never vacuous. -/
theorem attribution_outcome {k : UInt64} (hk : k ≠ 0) {es : List Observed}
    (keys : ∀ e ∈ es, e.key ≠ 0) (α : Nat → Bool) :
    ∃ o, ∀ o', Operations (recordOf k (project α es)) o' ↔ o' = o := by
  obtain ⟨o, e⟩ := ops_word hk (project_keys keys (α := α))
  refine ⟨o, fun o' => ?_⟩
  rw [← ops_spec hk keys α o', e, Outcome.code_inj, eq_comm]

/-- When the two histories differ, the lower and the upper history are two attributions with
different operations outcomes, and the host reports unknown. -/
theorem disagreement {k : UInt64} (hk : k ≠ 0) {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0)
    (differ : (outageWords k (lower es)).2.2.2.2.2.2.2.1 ≠
      (outageWords k (upper es)).2.2.2.2.2.2.2.1) :
    (scope k es).2.2.2.2.1 = Outcome.unknown.code ∧
      ∃ o₁ o₂ : Outcome, o₁ ≠ o₂ ∧ Operations (recordOf k (lower es)) o₁ ∧
        Operations (recordOf k (upper es)) o₂ := by
  refine ⟨by simp [scope, assess, differ]; rfl, ?_⟩
  obtain ⟨o₁, e₁⟩ := ops_word hk (project_keys keys (α := fun _ => false))
  obtain ⟨o₂, e₂⟩ := ops_word hk (project_keys keys (α := fun _ => true))
  refine ⟨o₁, o₂, fun eq => differ ?_, (ops_spec hk keys _ o₁).mp e₁,
    (ops_spec hk keys _ o₂).mp e₂⟩
  simp only [lower, upper]
  rw [e₁, e₂, eq]

/-- The six findings other than the operations finding are those of every attribution, and of the
lower history. -/
theorem others_spec {k : UInt64} (hk : k ≠ 0) {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0)
    (o : Outcome) :
    ((scope k es).1 = o.code ↔ ∀ α, Carriers (recordOf k (project α es)) o) ∧
      ((scope k es).2.1 = o.code ↔ ∀ α, Content (recordOf k (project α es)) o) ∧
      ((scope k es).2.2.1 = o.code ↔ ∀ α, Closure (recordOf k (project α es)) o) ∧
      ((scope k es).2.2.2.1 = o.code ↔ ∀ α, Inspector (recordOf k (project α es)) o) ∧
      ((scope k es).2.2.2.2.2.1 = o.code ↔ ∀ α, Available (recordOf k (project α es)) o) ∧
      ((scope k es).2.2.2.2.2.2 = o.code ↔ ∀ α, Closed (recordOf k (project α es)) o) := by
  have F := fun α => outage_findings hk (project α es) (project_keys keys (α := α)) o
  have E := fun α => (others_equal hk keys α).2.2
  simp only [others, Prod.mk.injEq] at E
  have hs : others (outageWords k (lower es)) =
      ((scope k es).1, (scope k es).2.1, (scope k es).2.2.1, (scope k es).2.2.2.1,
        (scope k es).2.2.2.2.2.1, (scope k es).2.2.2.2.2.2) := rfl
  simp only [others, Prod.mk.injEq] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  refine ⟨⟨fun h α => ?_, fun h => ?_⟩, ⟨fun h α => ?_, fun h => ?_⟩, ⟨fun h α => ?_, fun h => ?_⟩,
    ⟨fun h α => ?_, fun h => ?_⟩, ⟨fun h α => ?_, fun h => ?_⟩, ⟨fun h α => ?_, fun h => ?_⟩⟩
  · exact (F α).1.mp (by rw [(E α).1, h1, h])
  · rw [← h1]; exact (F _).1.mpr (h _)
  · exact (F α).2.1.mp (by rw [(E α).2.1, h2, h])
  · rw [← h2]; exact (F _).2.1.mpr (h _)
  · exact (F α).2.2.1.mp (by rw [(E α).2.2.1, h3, h])
  · rw [← h3]; exact (F _).2.2.1.mpr (h _)
  · exact (F α).2.2.2.1.mp (by rw [(E α).2.2.2.1, h4, h])
  · rw [← h4]; exact (F _).2.2.2.1.mpr (h _)
  · exact (F α).2.2.2.2.2.1.mp (by rw [(E α).2.2.2.2.1, h5, h])
  · rw [← h5]; exact (F _).2.2.2.2.2.1.mpr (h _)
  · exact (F α).2.2.2.2.2.2.mp (by rw [(E α).2.2.2.2.2, h6, h])
  · rw [← h6]; exact (F _).2.2.2.2.2.2.mpr (h _)

/-- No attribution changes the six findings other than the operations finding. -/
theorem others_independent {k : UInt64} (hk : k ≠ 0) {es : List Observed}
    (keys : ∀ e ∈ es, e.key ≠ 0) (α β : Nat → Bool) (o : Outcome) :
    (Carriers (recordOf k (project α es)) o ↔ Carriers (recordOf k (project β es)) o) ∧
      (Content (recordOf k (project α es)) o ↔ Content (recordOf k (project β es)) o) ∧
      (Closure (recordOf k (project α es)) o ↔ Closure (recordOf k (project β es)) o) ∧
      (Inspector (recordOf k (project α es)) o ↔ Inspector (recordOf k (project β es)) o) ∧
      (Available (recordOf k (project α es)) o ↔ Available (recordOf k (project β es)) o) ∧
      (Closed (recordOf k (project α es)) o ↔ Closed (recordOf k (project β es)) o) := by
  have Fa := outage_findings hk (project α es) (project_keys keys (α := α)) o
  have Fb := outage_findings hk (project β es) (project_keys keys (α := β)) o
  have Ea := (others_equal hk keys α).2.2
  have Eb := (others_equal hk keys β).2.2
  simp only [others, Prod.mk.injEq] at Ea Eb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Fa.1, ← Fb.1, Ea.1, Eb.1]
  · rw [← Fa.2.1, ← Fb.2.1, Ea.2.1, Eb.2.1]
  · rw [← Fa.2.2.1, ← Fb.2.2.1, Ea.2.2.1, Eb.2.2.1]
  · rw [← Fa.2.2.2.1, ← Fb.2.2.2.1, Ea.2.2.2.1, Eb.2.2.2.1]
  · rw [← Fa.2.2.2.2.2.1, ← Fb.2.2.2.2.2.1, Ea.2.2.2.2.1, Eb.2.2.2.2.1]
  · rw [← Fa.2.2.2.2.2.2, ← Fb.2.2.2.2.2.2, Ea.2.2.2.2.2, Eb.2.2.2.2.2]

/-! ## The capability now and a proposed operation -/

theorem foldl_permit_congr (f g : UInt64 → UInt64) :
    ∀ (ks : List UInt64) (w : UInt64), (∀ k ∈ ks, f k = g k) →
      ks.foldl (fun w k => permit w (f k)) w = ks.foldl (fun w k => permit w (g k)) w
  | [], _, _ => rfl
  | k :: ks, w, h => by
    simp only [List.foldl_cons]
    rw [h k (by simp)]
    exact foldl_permit_congr f g ks _ fun x m => h x (by simp [m])

/-- No attribution changes the capability word over positive keys. -/
theorem capWord_independent {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0) {ks : List UInt64}
    (hks : ∀ k ∈ ks, k ≠ 0) (α : Nat → Bool) : capWord ks (project α es) = capWord ks (lower es) :=
  foldl_permit_congr _ _ ks 1 fun k m => by
    have e := (others_equal (hks k m) keys α).2.2
    simp only [others, Prod.mk.injEq] at e
    exact e.2.2.2.2.1

theorem cover_project {es : List Observed} {ks : List UInt64} (cover : ∀ e ∈ es, e.key ∈ ks)
    (α : Nat → Bool) : ∀ f ∈ project α es, f.key ∈ ks := by
  intro f hf
  simp only [project, List.mem_map] at hf
  obtain ⟨e, he, rfl⟩ := hf
  exact cover e he

/-- No attribution changes the capability now of the stream. -/
theorem capability_independent {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0)
    (α : Nat → Bool) (o : Outcome) : Capability (project α es) o ↔ Capability (lower es) o := by
  have hks : ∀ k ∈ es.map (·.key), k ≠ 0 := by
    intro k m
    simp only [List.mem_map] at m
    obtain ⟨e, he, rfl⟩ := m
    exact keys e he
  have cover : ∀ e ∈ es, e.key ∈ es.map (·.key) := fun e he => List.mem_map_of_mem he
  have hα := capability_word (project_keys keys (α := α)) hks (cover_project cover α) o
  have hL := capability_word (project_keys keys (α := fun _ => false)) hks
    (cover_project cover _) o
  rw [← hα, capWord_independent keys hks]
  exact hL

theorem proposal_congr' {P Q Q' : Outcome → Prop} (h : ∀ o, Q o ↔ Q' o) (o : Outcome) :
    Proposal P Q o ↔ Proposal P Q' o := by
  cases o <;> simp only [Proposal, h]

open Demos.ATC.Rescue (Operation ready conditionsRun Change Change.Valid Change.words) in
open Demos.ATC.Rescue.Words (capability) in
/-- A proposed air carrier operation: the permit word on the coverage reply and the capability
word of the lower history is the code of `Proposal` for every attribution. -/
theorem scope_joint (rs : List Change) (r l p : Option Nat) (valid : (Change.operation r l p).Valid)
    {es : List Observed} (keys : ∀ e ∈ es, e.key ≠ 0) {ks : List UInt64} (hks : ∀ k ∈ ks, k ≠ 0)
    (cover : ∀ e ∈ es, e.key ∈ ks) (o : Outcome) :
    permit
        (capability (conditionsRun rs) (Change.operation r l p).words.1
          (Change.operation r l p).words.2.1 (Change.operation r l p).words.2.2.1
          (Change.operation r l p).words.2.2.2).2
        (capWord ks (lower es)) = o.code ↔
      ∀ α : Nat → Bool, Proposal (Operation r l p (ready rs)) (Capability (project α es)) o := by
  refine (joint rs r l p valid (project_keys keys (α := fun _ => false)) hks
    (cover_project cover _) o).trans ?_
  constructor
  · intro h α
    exact (proposal_congr' (capability_independent keys α) o).mpr h
  · intro h
    exact h _

/-! ## Real calls of the compiled outage checker -/

open Wasm LeanExe.Pipeline

/-- The arguments of a call of `outage` for the change `k` on the words `w` and the event `f`. -/
def callArgs (k : UInt64) (w : Ten) (f : Event) : List UInt64 :=
  [k, w.1, w.2.1, w.2.2.1, f.key, f.act.tag, f.act.x, f.act.y, f.act.z, f.time]

/-- Calls over the two histories.  After any stream with positive keys, for the change `k` and an
event with a positive key, the call of entry 13 on the lower history's words with the event as the
lower history takes it returns the lower history's words after the event, the same holds for the
upper history, and the host's operations finding from the two is the code of `Settled`. -/
def ScopeCalls (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (k : UInt64), k ≠ 0 →
    ∀ (es : List Observed), (∀ e ∈ es, e.key ≠ 0) → ∀ (e : Observed), e.key ≠ 0 →
      Answers mod env store 13 (callArgs k (outageWords k (lower es)) (e.resolve fun _ => false))
          Ten.words (· = outageWords k (lower (es ++ [e]))) ∧
      Answers mod env store 13 (callArgs k (outageWords k (upper es)) (e.resolve fun _ => true))
          Ten.words (· = outageWords k (upper (es ++ [e]))) ∧
      ∀ o, (scope k (es ++ [e])).2.2.2.2.1 = o.code ↔ Settled k (es ++ [e]) o

theorem scope_calls : ScopeCalls compiled.module := by
  intro env store k hk es keys e he
  have keys' : ∀ x ∈ es ++ [e], x.key ≠ 0 := fun x m => by
    rcases List.mem_append.mp m with m | m
    · exact keys x m
    · rw [List.mem_singleton.mp m]; exact he
  have hl : lower (es ++ [e]) = lower es ++ [e.resolve fun _ => false] := by
    simp [lower, project, Observed.resolve]
  have hu : upper (es ++ [e]) = upper es ++ [e.resolve fun _ => true] := by
    simp [upper, project, Observed.resolve]
  refine ⟨?_, ?_, settled hk keys'⟩
  · rw [hl]
    exact (series env store k hk (lower es) (project_keys keys) _ he).mono
      fun _ _ ⟨hs, out, hv, h⟩ => ⟨hs, out, hv, h.1⟩
  · rw [hu]
    exact (series env store k hk (upper es) (project_keys keys) _ he).mono
      fun _ _ ⟨hs, out, hv, h⟩ => ⟨hs, out, hv, h.1⟩

open Demos.ATC.Rescue (Operation ready conditionsRun Change Change.Valid Change.words) in
open Demos.ATC.Rescue.Words (capability) in
/-- A proposed operation over the two compiled modules with the lower history.  The call of
`capability` of `atcRescue` replies the code of `Rescue.Operation`; the calls of `permit` fold the
lower history's `available` words, and the folded word is the code of `Capability` under every
attribution; the final call of `permit` replies the code of `Proposal` under every attribution. -/
theorem scope_joint_calls (env : HostEnv Unit) (store : Store Unit) (rs : List Change)
    (r l p : Option Nat) (valid : (Change.operation r l p).Valid) {es : List Observed}
    (keys : ∀ e ∈ es, e.key ≠ 0) {ks : List UInt64} (hks : ∀ k ∈ ks, k ≠ 0)
    (cover : ∀ e ∈ es, e.key ∈ ks) :
    Demos.ATC.Rescue.Words.Answers Demos.ATC.Rescue.Words.compiled.module env store 13
        [conditionsRun rs, (Change.operation r l p).words.1, (Change.operation r l p).words.2.1,
          (Change.operation r l p).words.2.2.1, (Change.operation r l p).words.2.2.2]
        Demos.ATC.Rescue.Words.Two.words
        (fun out => ∀ o, out.2 = o.code ↔ Operation r l p (ready rs) o) ∧
      (∀ pre k post, ks = pre ++ k :: post →
        Returned compiled.module env store 14
          [capWord pre (lower es), (outageWords k (lower es)).2.2.2.2.2.2.2.2.1]
          (One.words (capWord (pre ++ [k]) (lower es)))) ∧
      (∀ o, capWord ks (lower es) = o.code ↔ ∀ α : Nat → Bool, Capability (project α es) o) ∧
      Answers compiled.module env store 14
        [(capability (conditionsRun rs) (Change.operation r l p).words.1
            (Change.operation r l p).words.2.1 (Change.operation r l p).words.2.2.1
            (Change.operation r l p).words.2.2.2).2,
          capWord ks (lower es)] One.words
        (fun out => ∀ o, out = o.code ↔
          ∀ α : Nat → Bool, Proposal (Operation r l p (ready rs)) (Capability (project α es)) o) := by
  obtain ⟨resc, chain, cap, -⟩ := joint_calls env store rs r l p valid (lower es)
    (project_keys keys) ks hks (cover_project cover _)
  refine ⟨resc, chain, fun o => (cap o).trans ⟨fun h α => (capability_independent keys α o).mpr h,
    fun h => h _⟩, answers_of (permit_call env store _ _) (scope_joint rs r l p valid keys hks cover)⟩

end Demos.ATC.Outage.Scope
