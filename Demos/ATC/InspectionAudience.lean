module

public import Demos.ATC.InspectionWords

@[expose] public section

namespace Demos.ATC.Inspection

theorem disposition (h : List Event) (k : Key) :
    Raised h k → Due h k ∨ Missed h k ∨ Acted h k := by
  induction h with
  | nil => rintro ⟨f, hf, _⟩; cases hf
  | cons f h ih =>
    rw [raised_cons, due_cons, missed_cons, acted_cons]
    grind

def successful (a : Airport) (h : List Event) (k r : Key) (f : Finding) : Prop :=
  assess (encodeAirport a) (findingWord f) (runWords k h) (runWords r h) = (0, 0)

theorem successful_iff (a : Airport) (h : List Event) (k r : Key) (f : Finding) :
    successful a h k r f ↔
      fits f (Evidence.of h k) (Evidence.of h r) = true ∧ Graded a f h k r = .met := by
  rw [successful, assess_spec]
  split <;> rename_i eq
  · cases g : Graded a f h k r <;> simp [eq, gradeWord]
  · simp [eq]

def carrierKey (r : Key) (id : UInt64) : Key := ⟨.notice, r.id, id⟩

def Delivered (h : List Event) (k : Key) : Prop :=
  Acted h k ∧ ¬ Missed h k ∧ ¬ Due h k ∧
    ∀ p ∈ [Point.channel, .content, .retention], Says h k p true ∧ ¬ Says h k p false

theorem both_positive (x y : Value) : x.both y = .yes ↔ x = .yes ∧ y = .yes := by
  cases x <;> cases y <;> decide

/-- A complete roster and the report's scope are external facts.  No carrier's normal access
to a particular portion is a premise of the distribution check. -/
theorem distribution (a : Airport) (h : List Event) (r : Key) (carriers : List UInt64)
    (users : UInt64 → Prop) (complete : ∀ id, users id → id ∈ carriers)
    (trigger : Event.raise r ∈ h)
    (applies : ∀ id ∈ carriers,
      noticeScope a (Evidence.of h (carrierKey r id)) (Evidence.of h r) = .yes)
    (passes : ∀ id ∈ carriers, ∀ f ∈ [Finding.dissemination, .channel, .disseminationRecord],
      successful a h (carrierKey r id) r f) :
    ∀ id, users id → Delivered h (carrierKey r id) := by
  intro id user
  let k := carrierKey r id
  have mem := complete id user
  have yes : noticeScope a (Evidence.of h k) (Evidence.of h r) = .yes := applies id mem
  have results (f : Finding) (hf : f ∈ [Finding.dissemination, .channel, .disseminationRecord]) :=
    (successful_iff a h k r f).mp (passes id mem f hf)
  obtain ⟨fit, met⟩ := results .dissemination (by simp)
  have regular : ¬ Irregular h k := by
    intro bad
    rw [irregular_grade a .dissemination h k r bad] at met
    split at met <;> cases met
  have answers : k.answers r = true :=
    ((fits_report (Evidence.of h k) (Evidence.of h r)).1.mp fit).2.1
  have raised : Raised h k := ⟨.raise r, trigger, answers⟩
  have terms := (duty_meaning a .dissemination rfl h k r regular).2.2.2.2.mp met
  have applicable : scope a .dissemination (Evidence.of h k) (Evidence.of h r) = .yes := yes
  rw [applicable] at terms
  obtain ⟨_, timely, done⟩ := terms.resolve_left nofun
  have act := ((disposition h k raised).resolve_left done).resolve_left timely
  have flag := (of_flags h k regular).2.2.2.mpr act
  have active : scope a .channel (Evidence.of h k) (Evidence.of h r) = .yes := by
    simp only [scope, yes, flag]
    rfl
  have channel := channel_judged a h k r active (results .channel (by simp)).2
  have record := (standard_meaning a .disseminationRecord rfl h k r regular).2.2.2.2.mp
    (results .disseminationRecord (by simp)).2
  have active' : scope a .disseminationRecord (Evidence.of h k) (Evidence.of h r) = .yes := active
  rw [active'] at record
  obtain ⟨content, retention⟩ := (both_positive _ _).mp (record.2.2.resolve_left nofun)
  refine ⟨act, timely, done, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact channel
  · exact (of_value h k .content regular).1.mp content
  · exact (of_value h k .retention regular).1.mp retention

end Demos.ATC.Inspection
