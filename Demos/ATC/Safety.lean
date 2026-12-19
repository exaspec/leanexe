module

public import Demos.ATC.Refinement

@[expose] public section

/-! Streams of inputs are chronological. The proof records an abstract log
by the specification alone, independently of the checker's state and code. -/

namespace Demos.ATC

variable {a : Airport} {p : Plan} {h : History} {cmd : Action}

/-- Every proposal that entered the log was allowed at its point of issue. -/
def Authorized (a : Airport) (p : Plan) (h : History) : Prop :=
  ∀ newer cmd older, h = newer ++ .committed cmd :: older → Policy.Allows a p older cmd

/-- This resource property concerns outstanding authorities, including when
the runway happens to be empty. -/
def NoConflict (p : Plan) (h : History) : Prop :=
  ¬ (Policy.Outstanding p h ∧ Policy.Reserved h)

def Safe (a : Airport) (p : Plan) (h : History) : Prop :=
  Authorized a p h ∧ NoConflict p h

theorem safe_empty (a : Airport) (p : Plan) : Safe a p [] := by
  simp [Safe, Authorized, NoConflict, Policy.Outstanding, Policy.Issued]

theorem authorized_cons (prior : Authorized a p h) (e : Event)
    (guarded : ∀ cmd, e = .committed cmd → Policy.Allows a p h cmd) :
    Authorized a p (e :: h) := by
  intro newer cmd older eq
  cases newer with
  | nil =>
    obtain ⟨he, rfl⟩ := List.cons.inj eq
    exact guarded _ he
  | cons _ tail => exact prior tail cmd older (List.cons.inj eq).2

theorem observation_preserves (safe : Safe a p h) (o : Observation) :
    Safe a p (.observed o :: h) := by
  refine ⟨authorized_cons safe.1 _ (by simp), ?_⟩
  simpa [NoConflict, Policy.Outstanding, Policy.Issued, Policy.Reserved] using safe.2

theorem safety_preserved (safe : Safe a p h) (allowed : Policy.Allows a p h cmd) :
    Safe a p (.committed cmd :: h) := by
  refine ⟨authorized_cons safe.1 _ (by simpa using allowed), ?_⟩
  cases cmd <;>
    simp [Policy.Allows, NoConflict, Policy.Outstanding, Policy.Issued, Policy.Reserved]
      at allowed ⊢ <;> grind

/-- The ideal log includes every observation and exactly the authorized
actions. It uses unbounded histories and the declarative policy. -/
noncomputable def record (a : Airport) (p : Plan) (h : History) (i : Input) : History := by
  classical
  exact match i with
  | .observe o => .observed o :: h
  | .propose c => if Policy.Allows a p h c then .committed c :: h else h

theorem record_safe (safe : Safe a p h) (i : Input) : Safe a p (record a p h i) := by
  cases i with
  | observe o => exact observation_preserves safe o
  | propose c =>
    simp only [record]
    split
    · exact safety_preserved safe (by assumption)
    · exact safe

theorem replay_record (a : Airport) (p : Plan) (h : History) (i : Input) :
    replay p (record a p h i) = (step a p (replay p h) i).1 := by
  cases i with
  | observe => rfl
  | propose c =>
    simp only [record, step]
    by_cases ok : check a p (replay p h) c = .accept
    · rw [ite_eq_left ((check_iff (replay_represents _ _) _ _).mp ok), ite_eq_left ok]
      rfl
    · rw [ite_eq_right (mt (check_iff (replay_represents _ _) _ _).mpr ok), ite_eq_right ok]

def run (a : Airport) (p : Plan) (inputs : List Input) : State :=
  inputs.foldl (fun s i => (step a p s i).1) initial

noncomputable def journal (a : Airport) (p : Plan) (inputs : List Input) : History :=
  inputs.foldl (record a p) []

theorem run_from (safe : Safe a p h) (inputs : List Input) :
    Safe a p (inputs.foldl (record a p) h) ∧
    inputs.foldl (fun s i => (step a p s i).1) (replay p h) =
      replay p (inputs.foldl (record a p) h) := by
  induction inputs generalizing h with
  | nil => exact ⟨safe, rfl⟩
  | cons i tail ih =>
    simp only [List.foldl_cons, ← replay_record]
    exact ih (record_safe safe i)

/-- Every finite input stream (and thus every prefix) implements the reference
journal exactly, and no outstanding crossing coexists with a reservation. -/
theorem run_sound (a : Airport) (p : Plan) (inputs : List Input) :
    Safe a p (journal a p inputs) ∧ run a p inputs = replay p (journal a p inputs) :=
  run_from (safe_empty a p) inputs

theorem no_conflicting_authorizations (a : Airport) (p : Plan) (inputs : List Input) :
    let s := run a p inputs
    ¬ (s.issued = true ∧ s.reported = false ∧ s.reserved = true) := by
  obtain ⟨⟨_, no⟩, eq⟩ := run_sound a p inputs
  rw [eq]
  have rep := replay_represents p (journal a p inputs)
  dsimp only
  intro conflict
  exact no ⟨⟨rep.issued.mp conflict.1, fun reported => by
    have := rep.reported.mpr reported
    simp [conflict.2.1] at this⟩, rep.reserved.mp conflict.2.2⟩

theorem crossing_authorized {inputs : List Input} {c : Crossing} {cond : Bool}
    {newer older : History}
    (issued : journal a p inputs = newer ++ .committed (.cross c cond) :: older) :
    FAA.Explicit p c cond ∧ FAA.Coordinated p older ∧ FAA.DepartureCondition p older ∧
    ¬ FAA.ReadbackDue p older ∧ ¬ Policy.Issued p older ∧ ¬ Policy.Reserved older := by
  have ok := (run_sound a p inputs).1.1 newer _ older issued
  obtain ⟨_, explicit, approval, passage, rest⟩ := ok
  exact ⟨explicit, approval, .inl passage, rest⟩

/-- No amount of unrelated passage evidence can substitute for this operation
at this point, even when the aircraft is the same. -/
theorem departure_identity (d : Departure) (x : Point) (c : Crossing) (cond : Bool)
    (other : d.operation ≠ p.behind.operation ∨ x ≠ p.crossing.point)
    (absent : Event.observed (.passed p.behind p.crossing.point) ∉ h) :
    check a p (replay p (.observed (.passed d x) :: h)) (.cross c cond) ≠ .accept := by
  intro yes
  have passage := ((check_iff (replay_represents _ _) _ _).mp yes).2.2.2.1
  simp [absent] at passage
  grind

/-- A matching authorization and passage suffice in a fresh, valid episode.
A checker that refuses all proposals cannot satisfy this theorem. -/
theorem crossing_possible (valid : p.Valid a) :
    check a p (run a p [.observe (.verbalCross p), .observe (.passed p.behind p.crossing.point)])
      (.cross p.crossing false) = .accept := by
  simp [run, initial, step, update, check, checkCross, valid]

/-- A report has an actual sequence of witnesses, in time order from
right to left. An observation preceding the crossing cannot release it. -/
theorem completion_order {inputs : List Input} {newer older : History}
    (reported : journal a p inputs = newer ++ .committed .reportComplete :: older) :
    ∃ afterClear between beforeIssue,
      older = afterClear ++ .observed (.clear p.crossing) ::
        (between ++ .committed (.cross p.crossing false) :: beforeIssue) := by
  have ok := (run_sound a p inputs).1.1 newer _ older reported
  obtain ⟨_, ⟨later, earlier, rfl, fresh⟩, issued, _⟩ := ok
  simp only [List.mem_append, List.mem_cons] at issued
  rcases issued with bad | bad | good
  · have := fresh _ bad
    simp at this
  · contradiction
  · obtain ⟨middle, first, eq⟩ := List.append_of_mem good
    exact ⟨later, middle, first, by rw [eq]⟩

theorem readback_obligations {inputs : List Input}
    (due : FAA.ReadbackDue p (journal a p inputs)) :
    (run a p inputs).readbackDue = true ∧
      ∀ c cond, check a p (run a p inputs) (.cross c cond) ≠ .accept := by
  rw [(run_sound a p inputs).2]
  have rep := replay_represents p (journal a p inputs)
  exact ⟨rep.due.mpr due, fun _ _ yes => ((check_iff rep _ _).mp yes).2.2.2.2.1 due⟩

theorem gap_blocks (lost : Event.observed .gap ∈ h) :
    check a p (replay p h) cmd ≠ .accept :=
  fun yes => ((check_iff (replay_represents p h) a cmd).mp yes).1.2 lost

end Demos.ATC
