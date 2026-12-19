module

public import Demos.ATC.Spec
public import Demos.ATC.Program

@[expose] public section

namespace Demos.ATC

/-- The newest relevant event decides a freshness query. -/
theorem fresh_cons (e x : Event) (stop : Event → Bool) (h : History) :
    Fresh e stop (x :: h) ↔ x = e ∨ (stop x = false ∧ Fresh e stop h) := by
  constructor
  · rintro ⟨newer, older, eq, ok⟩
    cases newer with
    | nil => exact .inl (List.cons.inj eq).1
    | cons y ys =>
      obtain ⟨rfl, he⟩ := List.cons.inj eq
      exact .inr ⟨ok _ (.head _), ys, older, he, fun z hz => ok z (.tail _ hz)⟩
  · rintro (rfl | ⟨hx, newer, older, eq, ok⟩)
    · exact ⟨[], h, rfl, by simp⟩
    · exact ⟨x :: newer, older, by simp [eq], by simpa [hx] using ok⟩

@[simp] theorem fresh_nil (e : Event) (stop : Event → Bool) : ¬ Fresh e stop [] := by
  simp [Fresh]

/-- Each flag has an independent interpretation on the event history. -/
structure Represents (p : Plan) (h : History) (s : State) : Prop where
  approved : s.approved ↔ FAA.Coordinated p h
  passed : s.passed ↔ Event.observed (.passed p.behind p.crossing.point) ∈ h
  due : s.readbackDue ↔ FAA.ReadbackDue p h
  issued : s.issued ↔ Policy.Issued p h
  clear : s.clear ↔ Fresh (.observed (.clear p.crossing))
    (fun e => decide (e = .committed (.cross p.crossing false))) h
  reported : s.reported ↔ Event.committed .reportComplete ∈ h
  reserved : s.reserved ↔ Policy.Reserved h
  gap : s.gap ↔ Event.observed .gap ∈ h

theorem initial_represents (p : Plan) : Represents p [] initial := by
  constructor <;> simp [initial, FAA.Coordinated, FAA.ReadbackDue, Policy.Issued, Policy.Reserved]

theorem update_represents {p : Plan} {h : History} {s : State}
    (rep : Represents p h s) (e : Event) : Represents p (e :: h) (update p s e) := by
  rcases rep with ⟨ap, pa, due, issued, cl, reported, reserved, gap⟩
  unfold FAA.Coordinated at ap
  unfold FAA.ReadbackDue at due
  unfold Policy.Issued at issued
  unfold Policy.Reserved at reserved
  cases e <;> rename_i x <;> cases x
  all_goals
    constructor <;>
      simp [update, FAA.Coordinated, FAA.ReadbackDue, Policy.Issued, Policy.Reserved,
        fresh_cons, FAA.changesApproval, FAA.answers, ap, pa, due, issued, cl, reported,
        reserved, gap] <;> grind

theorem replay_represents (p : Plan) (h : History) : Represents p h (replay p h) := by
  induction h with
  | nil => exact initial_represents p
  | cons e _ ih => exact update_represents ih e

theorem checkCross_iff (same conditional approved passed due issued reserved : Bool) :
    checkCross same conditional approved passed due issued reserved = .accept ↔
      (same ∧ conditional = false) ∧ approved ∧ passed ∧ ¬ (due = true) ∧
        ¬ (issued = true) ∧ ¬ (reserved = true) := by
  unfold checkCross
  grind

theorem accept_ite (c : Prop) [Decidable c] (l r : Decision) :
    (if c then l else r) = .accept ↔ (c ∧ l = .accept) ∨ (¬ c ∧ r = .accept) := by
  split <;> simp_all

/-- Soundness and completeness for the stated policy, for every represented
history. Completeness is relative to this profile, including its restrictions. -/
theorem check_iff {p : Plan} {h : History} {s : State}
    (rep : Represents p h s) (a : Airport) (cmd : Action) :
    check a p s cmd = .accept ↔ Policy.Allows a p h cmd := by
  rcases rep with ⟨ap, pa, due, issued, cl, reported, reserved, gap⟩
  cases cmd <;>
    simp [check, Policy.Allows, Policy.Supported, FAA.Explicit, FAA.NotificationDue,
      Policy.Outstanding, checkCross_iff, accept_ite] <;>
    unfold Policy.Issued at * <;> grind

theorem verdict_accept (d : Decision) : d.verdict = .accept ↔ d = .accept := by
  cases d <;> decide

theorem authorize_iff (a : Airport) (p : Plan) (h : History) (cmd : Action) :
    (check a p (replay p h) cmd).verdict = .accept ↔ Policy.Allows a p h cmd :=
  (verdict_accept _).trans (check_iff (replay_represents p h) a cmd)

end Demos.ATC
