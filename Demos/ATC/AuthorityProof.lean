module

public import Demos.ATC.Authority

@[expose] public section

/-! The reference keeps the entire accepted history, newest first.  A
grant remains active until release of that owner on that strip.  A
subsequent grant cannot erase evidence of an earlier grant. -/

namespace Demos.ATC.Authority

variable {ι : Type} {c : Setup ι} {s : Book ι} {h : List (Request ι)}

def Active (c : Setup ι) (h : List (Request ι)) (r : Runway) (u : Owner ι) : Prop :=
  ∃ newer q older, h = newer ++ q :: older ∧ q.change c = .grant r u ∧
    ∀ x ∈ newer, x.change c ≠ .release r u

def Available (c : Setup ι) (h : List (Request ι)) : Change ι → Prop
  | .keep => True
  | .grant r _ => ∀ u, ¬ Active c h r u
  | .release r u => Active c h r u

theorem active_cons (q : Request ι) (r : Runway) (u : Owner ι) :
    Active c (q :: h) r u ↔
      q.change c = .grant r u ∨ (q.change c ≠ .release r u ∧ Active c h r u) := by
  constructor
  · rintro ⟨newer, g, older, eq, granted, live⟩
    cases newer with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact .inl granted
    | cons x xs =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      exact .inr ⟨live _ (.head _), xs, g, older, rest, granted,
        fun y hy => live _ (.tail _ hy)⟩
  · rintro (granted | ⟨hold, newer, g, older, eq, issued, live⟩)
    · exact ⟨[], q, h, rfl, granted, by simp⟩
    · exact ⟨q :: newer, g, older, by rw [eq, List.cons_append], issued,
        by simpa [hold] using live⟩

variable [DecidableEq ι]

def history (h : List (Request ι)) (e : ι) : History :=
  h.filterMap (fun q => q.forEpisode e)

def Allows (c : Setup ι) (h : List (Request ι)) (q : Request ι) : Prop :=
  (match q.message with
    | .propose cmd => Policy.Allows c.field (c.plan q.episode) (history h q.episode) cmd
    | _ => True) ∧ Available c h (q.change c)

structure Represents (c : Setup ι) (s : Book ι) (h : List (Request ι)) : Prop where
  plans : ∀ e, s.states e = replay (c.plan e) (history h e)
  slots : ∀ r u, s.slots r = some u ↔ Active c h r u

theorem empty_represents (c : Setup ι) : Represents c empty [] :=
  ⟨fun _ => rfl, fun r u => by simp [Active, empty]⟩

theorem enabled_iff (rep : Represents c s h) (d : Change ι) :
    d.enabled s.slots = true ↔ Available c h d := by
  cases d with
  | keep => exact iff_of_true rfl trivial
  | grant r u =>
    simp only [Change.enabled, decide_eq_true_eq, Available, ← rep.slots]
    cases s.slots r with
    | none => simp
    | some v => simp
  | release r u => simpa [Change.enabled, Available] using rep.slots r u

theorem answer_iff (rep : Represents c s h) (q : Request ι) :
    answer c s q = .ok ↔ Allows c h q := by
  have ok : answer c s q = .ok ↔
      localDecision c s q = .accept ∧ (q.change c).enabled s.slots = true := by
    unfold answer
    dsimp only
    split <;> simp_all
  rw [ok, enabled_iff rep, Allows]
  apply and_congr_left
  intro _
  unfold localDecision
  cases q.message <;> simp [rep.plans, check_iff (replay_represents _ _)]

theorem commit_represents (rep : Represents c s h) (q : Request ι)
    (ok : (q.change c).enabled s.slots = true) : Represents c (commit c s q) (q :: h) := by
  constructor
  · intro e
    simp only [commit, history, List.filterMap_cons]
    cases q.forEpisode e with
    | none => exact rep.plans e
    | some ev =>
      simp only [rep.plans, replay, history, List.foldr_cons]
  · intro r u
    rw [active_cons, ← rep.slots]
    simp only [commit]
    cases eq : q.change c with
    | keep => simp [Change.write]
    | grant t v =>
      simp only [eq, Change.enabled, decide_eq_true_eq] at ok
      by_cases same : t = r
      · subst t
        simp [Change.write, ok]
      · simp [Change.write, same]
    | release t v =>
      simp only [eq, Change.enabled, decide_eq_true_eq] at ok
      by_cases same : t = r
      · subst t
        simp [Change.write, ok]
      · simp [Change.write, same]

def Authorized (c : Setup ι) (h : List (Request ι)) : Prop :=
  ∀ newer q older, h = newer ++ q :: older → Allows c older q

theorem authorized_cons (auth : Authorized c h) {q : Request ι} (ok : Allows c h q) :
    Authorized c (q :: h) := by
  intro newer x older eq
  cases newer with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ok
  | cons _ xs => exact auth xs x older (List.cons.inj eq).2

noncomputable def record (c : Setup ι) (h : List (Request ι)) (q : Request ι) :=
  open Classical in if Allows c h q then q :: h else h

noncomputable def ledger (c : Setup ι) (qs : List (Request ι)) :=
  qs.foldl (record c) []

theorem execute_from (rep : Represents c s h) (auth : Authorized c h) (qs : List (Request ι)) :
    Represents c (qs.foldl (advance c) s) (qs.foldl (record c) h) ∧
    Authorized c (qs.foldl (record c) h) := by
  induction qs generalizing s h with
  | nil => exact ⟨rep, auth⟩
  | cons q qs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    by_cases ok : Allows c h q
    · rw [advance, ite_eq_left ((answer_iff rep q).mpr ok), record, ite_eq_left ok]
      exact ih (commit_represents rep q ((enabled_iff rep _).mpr ok.2)) (authorized_cons auth ok)
    · rw [advance, ite_eq_right (mt (answer_iff rep q).mp ok), record, ite_eq_right ok]
      exact ih rep auth

theorem execute_sound (c : Setup ι) (qs : List (Request ι)) :
    Represents c (execute c qs) (ledger c qs) ∧ Authorized c (ledger c qs) :=
  execute_from (empty_represents c) (by simp [Authorized]) qs

theorem next_iff (c : Setup ι) (qs : List (Request ι)) (q : Request ι) :
    answer c (execute c qs) q = .ok ↔ Allows c (ledger c qs) q :=
  answer_iff (execute_sound c qs).1 q

theorem exclusive (c : Setup ι) (qs : List (Request ι)) {r : Runway} {u v : Owner ι}
    (one : Active c (ledger c qs) r u) (two : Active c (ledger c qs) r v) : u = v := by
  have rep := (execute_sound c qs).1
  exact Option.some.inj (((rep.slots r u).mpr one).symm.trans ((rep.slots r v).mpr two))

/-- The requirement also holds for a repeated grant to the same owner. -/
theorem intervening_release (c : Setup ι) (qs newer between older : List (Request ι))
    (first second : Request ι) {r : Runway} {u v : Owner ι}
    (events : ledger c qs = newer ++ second :: (between ++ first :: older))
    (earlier : first.change c = .grant r u) (later : second.change c = .grant r v) :
    ∃ x ∈ between, x.change c = .release r u := by
  have free := ((execute_sound c qs).2 newer second _ events).2
  rw [later, Available] at free
  refine Decidable.byContradiction fun absent => ?_
  exact free u ⟨between, first, older, rfl, earlier, fun x mem eq => absent ⟨x, mem, eq⟩⟩

theorem local_safe (auth : Authorized c h) (e : ι) :
    Safe c.field (c.plan e) (history h e) := by
  induction h with
  | nil => exact safe_empty _ _
  | cons q h ih =>
    have prior := ih (fun a x b eq => auth (q :: a) x b (by rw [eq, List.cons_append]))
    have ok := (auth [] q h rfl).1
    by_cases same : q.episode = e
    · subst e
      cases msg : q.message with
      | observe f =>
        simpa [history, Request.forEpisode, msg, Message.event] using observation_preserves prior f
      | propose cmd =>
        rw [msg] at ok
        simpa [history, Request.forEpisode, msg, Message.event] using
          safety_preserved prior (cmd := cmd) ok
      | releaseDeparture d =>
        simpa [history, Request.forEpisode, msg, Message.event] using prior
    · simpa [history, Request.forEpisode, same] using prior

theorem outstanding_active (c : Setup ι) (e : ι)
    (due : Policy.Outstanding (c.plan e) (history h e)) :
    Active c h (c.plan e).crossing.point.runway (.crossing e) := by
  obtain ⟨issued, pending⟩ := due
  obtain ⟨⟨k, msg⟩, mem, eq⟩ := List.mem_filterMap.mp issued
  obtain ⟨newer, older, rfl⟩ := List.mem_iff_append.mp mem
  refine ⟨newer, ⟨k, msg⟩, older, rfl, ?_, ?_⟩
  · by_cases he : k = e
    · subst k
      cases msg <;> simp [Request.forEpisode, Message.event] at eq
      subst_vars
      rfl
    · simp [Request.forEpisode, he] at eq
  · rintro ⟨j, body⟩ member released
    apply pending
    refine List.mem_filterMap.mpr ⟨⟨j, body⟩, List.mem_append_left _ member, ?_⟩
    cases body with
    | observe | releaseDeparture => simp [Request.change] at released
    | propose cmd =>
      cases cmd <;> simp [Request.change] at released
      simp [Request.forEpisode, released.2, Message.event]

theorem outstanding_blocks_grant (c : Setup ι) (qs : List (Request ι)) (e : ι)
    (due : Policy.Outstanding (c.plan e) (history (ledger c qs) e))
    (q : Request ι) (u : Owner ι)
    (grant : q.change c = .grant (c.plan e).crossing.point.runway u) :
    answer c (execute c qs) q ≠ .ok := by
  intro yes
  have free := ((next_iff c qs q).mp yes).2
  rw [grant, Available] at free
  exact free _ (outstanding_active c e due)

end Demos.ATC.Authority
