module

public import Demos.ATC.FuelProof

@[expose] public section

namespace Demos.ATC.Fuel.Roster

/-- A complete roster, one agent and one review time.  The caller distinguishes a report that
the course is outstanding from absence of evidence of completion. -/
def EnrolledOnly (ss : List Supervisor) (now : UInt64) : Prop :=
  (∀ s ∈ ss, s.act = .outstanding) ∧
  ∃ s ∈ ss, s.start < now ∧ now ≤ s.ninety ∧ s.enrolled = .yes

structure Summary where
  rank : UInt64
  outstanding : Bool
  enrolled : Bool
  deriving DecidableEq, Repr

def step (now : UInt64) (a : Summary) (s : Supervisor) : Summary :=
  let out := supervisor a.rank s.start s.ninety s.enrolled.code s.act.status s.act.time now
  ⟨out.2, a.outstanding && s.act.status == 1, a.enrolled || (s.start < now && out.1 == 2)⟩

def scan (ss : List Supervisor) (now : UInt64) : Summary :=
  ss.foldl (step now) ⟨Finding.failed.code, true, false⟩

def result (ss : List Supervisor) (now : UInt64) : UInt64 :=
  let r := scan ss now
  if r.outstanding && r.enrolled then 3 else r.rank

theorem pending (s : Supervisor) (now : UInt64) :
    (s.start < now ∧ (s.provision now).code = 2) ↔ s.completion now = .enrolledOnly := by
  have eq (f : Finding) : f.code = 2 ↔ f = .pending := by cases f <;> decide
  rw [eq, provision_pending_iff, completion_enrolled]
  constructor
  · rintro ⟨lt, st, before | ⟨en, d⟩⟩
    · exact False.elim (UInt64.not_le.mpr lt before)
    · exact ⟨st, lt, d, en⟩
  · rintro ⟨st, lt, d, en⟩
    exact ⟨lt, st, Or.inr ⟨en, d⟩⟩

theorem fold (now : UInt64) (ss : List Supervisor) (valid : ∀ s ∈ ss, s.Canonical now)
    (a : Finding) (ha : a.Completion) (u v : Bool) :
    let r := ss.foldl (step now) ⟨a.code,u,v⟩
    r.rank = (ss.foldl (fun b s => b.better (s.completion now)) a).code ∧
    (r.outstanding = true ↔ u = true ∧ ∀ s ∈ ss, s.act = .outstanding) ∧
    (r.enrolled = true ↔ v = true ∨ ∃ s ∈ ss, s.completion now = .enrolledOnly) := by
  induction ss generalizing a u v with
  | nil => simp
  | cons s ss ih =>
    have e := supervisor_row s a now ha (valid s (.head _))
    unfold Supervisor.call at e
    have status (t : Act) : t.status = 1 ↔ t = .outstanding := by cases t <;> simp [Act.status]
    simp only [List.foldl_cons, step, e]
    have r := ih (fun t m => valid t (.tail _ m)) _ (better_completion' a _ ha (completion_completion s now))
      (u && s.act.status == 1) (v || (s.start < now && (s.provision now).code == 2))
    refine ⟨r.1, ?_, ?_⟩
    · rw [r.2.1]
      simp only [Bool.and_eq_true, beq_iff_eq, status, List.mem_cons, forall_eq_or_imp, and_assoc]
    · rw [r.2.2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, pending,
        List.mem_cons, exists_eq_or_imp, or_assoc]

theorem facts (ss : List Supervisor) (now : UInt64) (valid : ∀ s ∈ ss, s.Canonical now) :
    ((scan ss now).outstanding && (scan ss now).enrolled) = true ↔
    EnrolledOnly ss now := by
  have r := fold now ss valid .failed (by unfold Finding.Completion; decide) true false
  unfold scan
  rw [Bool.and_eq_true, r.2.1, r.2.2]
  simp only [true_and, Bool.false_eq_true, false_or, completion_enrolled]
  constructor
  · rintro ⟨all, s, mem, _, h⟩
    exact ⟨all, s, mem, h⟩
  · rintro ⟨all, s, mem, h⟩
    exact ⟨all, s, mem, all s mem, h⟩

theorem original (ss : List Supervisor) (now : UInt64) (h : completion ss now = .enrolledOnly) :
    EnrolledOnly ss now := by
  obtain ⟨⟨w,m,e⟩,all⟩ := (completion_enrolled_iff ss now).mp h
  refine ⟨fun s ms => ?_, w,m,((completion_enrolled w now).mp e).2⟩
  rcases all s ms with y | n
  · exact ((completion_enrolled s now).mp y).1
  · exact ((completion_failed s now).mp n).1

theorem exact_result (ss : List Supervisor) (now : UInt64) (valid : ∀ s ∈ ss, s.Canonical now) :
    (result ss now = 1 ↔ ∃ s ∈ ss, ∃ t, s.act = .done t) ∧
    (result ss now = 3 ↔ EnrolledOnly ss now) ∧
    (¬ EnrolledOnly ss now → result ss now = (completion ss now).code) := by
  have rank : (scan ss now).rank = (completion ss now).code :=
    (fold now ss valid .failed (by unfold Finding.Completion; decide) true false).1
  have flags := facts ss now valid
  have met (f : Finding) : f.code = 1 ↔ f = .met := by cases f <;> decide
  have enrolled (f : Finding) : f.code = 3 ↔ f = .enrolledOnly := by cases f <;> decide
  unfold result
  dsimp only
  split
  · rename_i h
    have e := flags.mp h
    exact ⟨iff_of_false (by decide) (by
      rintro ⟨s,m,t,done⟩
      rw [e.1 s m] at done
      contradiction), iff_of_true rfl e, fun n => False.elim (n e)⟩
  · rename_i h
    rw [rank, met, completion_met_iff, enrolled]
    exact ⟨Iff.rfl, ⟨original ss now, fun e => False.elim (h (flags.mpr e))⟩, fun _ => rfl⟩

theorem mixed :
    let a : Supervisor := ⟨1,91,.yes,.outstanding⟩
    let b : Supervisor := ⟨1,91,.unknown,.outstanding⟩
    result [a,b] 91 = 3 ∧ result [b,a] 91 = 3 ∧ result [a,b] 92 = 4 ∧
    result [a,{b with act := .unknown}] 91 = 5 ∧
    result [a,{b with enrolled := .inconsistent}] 91 = 3 ∧
    result [a,{b with act := .done 40}] 91 = 1 := by decide

end Demos.ATC.Fuel.Roster
