module

public import Demos.ATC.Routing
public import Demos.ATC.AuthorityProof

@[expose] public section

/-! A trip names one episode per crossing, in route order.  The query checks
the unconditional proposal for a named visit.  The host identifies the
current hold and uses fresh episode keys across trips. -/

namespace Demos.ATC.Routing

open Authority

structure Visit (ι : Type) where
  requirement : Requirement
  episode : ι
  deriving DecidableEq

structure Trip (ι : Type) where
  aircraft : Aircraft
  start : Vertex
  steps : List Step
  goal : Vertex
  visits : List (Visit ι)

variable {ι : Type} (c : Setup ι) (g : Graph) (t : Trip ι)

def Visit.request (v : Visit ι) : Request ι :=
  ⟨v.episode, .propose (.cross (c.plan v.episode).crossing false)⟩

def Visit.Matches (v : Visit ι) : Prop :=
  let p := c.plan v.episode
  p.Valid c.field ∧ p.crossing.aircraft = t.aircraft ∧
    p.assignment = v.requirement.crossing.assignment

instance (v : Visit ι) : Decidable (v.Matches c t) := by
  unfold Visit.Matches
  infer_instance

def Trip.Valid : Prop :=
  g.airport = c.field.name ∧
  Route c.field g t.start t.steps t.goal (t.visits.map Visit.requirement) ∧
  (t.visits.map Visit.episode).Nodup ∧ ∀ v ∈ t.visits, v.Matches c t

variable [DecidableEq ι]

def Trip.check : Bool :=
  decide (validate c.field g t.start t.steps t.goal = some (t.visits.map Visit.requirement)) &&
  decide (t.visits.map Visit.episode).Nodup && t.visits.all fun v => decide (v.Matches c t)

theorem Trip.check_iff : t.check c g = true ↔ t.Valid c g := by
  simp only [check, Valid, Bool.and_eq_true, decide_eq_true_eq, validate_iff,
    List.all_eq_true, and_assoc]

def Reported (h : List (Request ι)) (v : Visit ι) : Prop :=
  Event.committed .reportComplete ∈ history h v.episode

def Eligible (h : List (Request ι)) (v : Visit ι) : Prop :=
  t.Valid c g ∧ ¬ Reported h v ∧
  (∃ earlier later, t.visits = earlier ++ v :: later ∧ ∀ w ∈ earlier, Reported h w) ∧
  Allows c h (v.request c)

def mayCross (s : Book ι) (v : Visit ι) : Bool :=
  t.check c g &&
  decide (t.visits.find? (fun w => !(s.states w.episode).reported) = some v) &&
  decide (answer c s (v.request c) = .ok)

theorem reported_iff (qs : List (Request ι)) (v : Visit ι) :
    ((execute c qs).states v.episode).reported = true ↔ Reported (ledger c qs) v := by
  rw [(execute_sound c qs).1.plans]
  exact (replay_represents _ _).reported

theorem mayCross_iff (qs : List (Request ι)) (v : Visit ι) :
    mayCross c g t (execute c qs) v = true ↔ Eligible c g t (ledger c qs) v := by
  simp only [mayCross, Eligible, Bool.and_eq_true, Trip.check_iff, decide_eq_true_eq,
    List.find?_eq_some_iff_append, Bool.not_eq_true', ← Bool.not_eq_true, Bool.not_not,
    reported_iff, next_iff, and_assoc]

/-- The steps leading to this hold account for precisely the earlier
visits.  Each of those visits has its own completion report. -/
theorem eligible_step {h : List (Request ι)} {v : Visit ι}
    (ok : Eligible c g t h v) :
    v.Matches c t ∧ ∃ earlier later p w q,
      t.visits = earlier ++ v :: later ∧ t.steps = p ++ .cross w v.requirement.crossing :: q ∧
      Route c.field g t.start p v.requirement.hold (earlier.map Visit.requirement) ∧
      ⟨v.requirement.hold, w, some (c.plan v.episode).crossing.point⟩ ∈ g.segments ∧
      (v.requirement.hold, (c.plan v.episode).crossing.point.runway) ∈ g.holds ∧
      ∀ u ∈ earlier, u.episode ≠ v.episode ∧ Reported h u := by
  obtain ⟨⟨_, route, keys, all⟩, _, ⟨earlier, later, split, done⟩, _⟩ := ok
  have plan := all v (by simp [split])
  have point : (c.plan v.episode).crossing.point = v.requirement.crossing.point :=
    congrArg Assignment.point plan.2.2
  rw [split, List.map_append, List.map_cons] at route keys
  obtain ⟨p, w, q, steps, path, edge, hold, _⟩ := requirement_step_iff.mp route
  rw [point]
  refine ⟨plan, earlier, later, p, w, q, split, steps, path, edge, hold,
    fun u mem => ⟨?_, done u mem⟩⟩
  exact (List.nodup_append.mp keys).2.2 _ (List.mem_map_of_mem mem) _ (.head _)

end Demos.ATC.Routing
