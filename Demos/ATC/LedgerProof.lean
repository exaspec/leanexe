module

public import Demos.ATC.Ledger

@[expose] public section

/-! The machine against the records.  After every history, each owner and flag of `run` has its
meaning over `labels` (`run_represents`), and every reply is the specified one (`reply_exact`,
`replies_exact`).

Over the records alone: a runway has at most one holder (`exclusive`); when the roster of every
proposal stated complete covers its runway, a duty that coexists with a grant on its runway was
opened after that grant (`duty_after_grant`); a grant and a duty last until an accepted
reconciliation of their own visit (`holds_persists`, `open_persists`); a duty depends only on its
visit's own inputs in any interleaving (`open_own`, `open_interleaving`); the inputs of other
visits change nothing of a visit (`frame_records`, `frame_many`); and the specification's replies
and conditions on a runway depend only on the inputs of that runway (`spec_runway`).  A granted
reply finds no visit of its runway holding a grant or, when its roster covers the runway, with an
open duty (`granted_requires`, `granted_clear`), and a roster that lists every visit of the runway
with an input covers it (`covers_seen`).  On the machine: one input changes at most its own visit's
flags and its own runway's owner (`step_slot`,
`step_owner`, `slot_many`, `owner_many`), and the replies on a runway depend only on its inputs
(`reply_runway`, `runway_interleaving`). -/

namespace Demos.ATC.Ledger

variable {ρ κ : Type}

/-! ## Lists -/

/-- Induction that appends one element at the end. -/
@[elab_as_elim]
theorem concat_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (concat : ∀ h x, motive h → motive (h ++ [x])) (h : List α) : motive h := by
  rw [← List.reverse_reverse h]
  induction h.reverse with
  | nil => exact nil
  | cons x t ih =>
    rw [List.reverse_cons]
    exact concat _ _ ih

theorem live_snoc {α : Type} {start stop : α → Prop} {l : List α} {z : α} :
    Live start stop (l ++ [z]) ↔ start z ∨ (Live start stop l ∧ ¬ stop z) := by
  constructor
  · rintro ⟨u, x, w, eq, st, sp⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', y, rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl st
    · have eq' : l ++ [z] = (u ++ x :: w') ++ [y] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      exact .inr ⟨⟨u, x, w', rfl, st, fun y m => sp y (by simp [m])⟩, sp _ (by simp)⟩
  · rintro (st | ⟨⟨u, x, w, rfl, st, sp⟩, nz⟩)
    · exact ⟨l, z, [], rfl, st, by simp⟩
    · refine ⟨u, x, w ++ [z], by simp, st, fun y m => ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact sp y m
      · rw [List.mem_singleton] at m
        exact m ▸ nz

theorem not_live_nil {α : Type} {start stop : α → Prop} : ¬ Live start stop ([] : List α) := by
  rintro ⟨u, x, w, eq, -⟩
  simp at eq

/-- A condition that `p` sees through: its starts and stops all satisfy `p`. -/
theorem live_filter {α : Type} {start stop : α → Prop} (p : α → Bool)
    (hs : ∀ x, start x → p x = true) (ht : ∀ x, stop x → p x = true) (l : List α) :
    Live start stop l ↔ Live start stop (l.filter p) := by
  induction l using concat_induction with
  | nil => simp
  | concat l x ih =>
    rw [live_snoc, List.filter_append]
    by_cases px : p x = true
    · simp only [List.filter_cons, px, ↓reduceIte, List.filter_nil, live_snoc, ih]
    · simp only [List.filter_cons, px, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil, ← ih]
      constructor
      · rintro (st | ⟨l, -⟩)
        · exact absurd (hs x st) px
        · exact l
      · exact fun l => .inr ⟨l, fun s => px (ht x s)⟩

/-! ## Results -/

theorem worse_met {a b : Result} : worse a b = .met ↔ a = .met ∧ b = .met := by
  cases a <;> cases b <;> decide

theorem fold_gather (cs : List Result) (a : Result) :
    ∃ m, cs.foldl gather (some a) = some m ∧ (m = .met ↔ a = .met ∧ ∀ c ∈ cs, c = .met) := by
  induction cs generalizing a with
  | nil => exact ⟨a, rfl, by simp⟩
  | cons c cs ih =>
    obtain ⟨m, eq, iff⟩ := ih (worse a c)
    refine ⟨m, eq, ?_⟩
    rw [iff, worse_met]
    simp [and_assoc]

/-- The worst result is met exactly when the checks are endorsed. -/
theorem summary_met_iff (cs : List Result) : summary cs = .met ↔ Endorsed cs := by
  cases cs with
  | nil => simp [summary, Endorsed]
  | cons c cs =>
    obtain ⟨m, eq, iff⟩ := fold_gather cs c
    simp only [summary, List.foldl_cons, gather, eq, Option.getD_some, iff, Endorsed,
      ne_eq, reduceCtorEq, not_false_eq_true, List.mem_cons, forall_eq_or_imp, true_and]

/-! ## One more record -/

theorem labels_nil (bind : κ → Visit ρ) [DecidableEq ρ] [DecidableEq κ] :
    labels bind ([] : List (Input ρ κ)) = [] := rfl

theorem labels_snoc [DecidableEq ρ] [DecidableEq κ] (bind : κ → Visit ρ) (h : List (Input ρ κ))
    (x : Input ρ κ) :
    labels bind (h ++ [x]) = labels bind h ++ [⟨x, decide (Allows bind (labels bind h) x)⟩] := by
  unfold labels
  rw [List.foldl_append]
  rfl

/-- The records retain every input in order, observations and refused requests included. -/
theorem labels_inputs [DecidableEq ρ] [DecidableEq κ] (bind : κ → Visit ρ) (h : List (Input ρ κ)) :
    (labels bind h).map Record.input = h := by
  induction h using concat_induction with
  | nil => rfl
  | concat h x ih => simp [labels_snoc, ih]

theorem holds_snoc {L : List (Record ρ κ)} {y : Record ρ κ} {k : κ} :
    Holds (L ++ [y]) k ↔ Granted k y ∨ (Holds L k ∧ ¬ Released k y) := live_snoc

theorem open_snoc {L : List (Record ρ κ)} {y : Record ρ κ} {k : κ} :
    Open (L ++ [y]) k ↔ Opening k y ∨ (Open L k ∧ ¬ Released k y) := live_snoc

theorem used_snoc {L : List (Record ρ κ)} {y : Record ρ κ} {k : κ} :
    Used (L ++ [y]) k ↔ Used L k ∨ Granted k y ∨ Opening k y := by
  simp [Used]

/-- The kinds of record by input. -/
theorem granted_iff {k : κ} {x : Input ρ κ} {b : Bool} :
    Granted k ⟨x, b⟩ ↔ b = true ∧ ∃ roster complete cs, x = .propose k roster complete cs := by
  cases x <;> simp [Granted, Input.Proposes, eq_comm]

theorem released_iff {k : κ} {x : Input ρ κ} {b : Bool} :
    Released k ⟨x, b⟩ ↔ b = true ∧ ∃ cs, x = .reconcile k cs := by
  cases x <;> simp [Released, Input.Reconciles, eq_comm]

theorem opening_iff {k : κ} {x : Input ρ κ} {b : Bool} :
    Opening k ⟨x, b⟩ ↔ ∃ o, o.opens = true ∧ x = .observe k o := by
  cases x with
  | observe j o =>
    constructor
    · rintro ⟨rfl, op⟩
      exact ⟨o, op, rfl⟩
    · rintro ⟨o', op, eq⟩
      cases eq
      exact And.intro rfl op
  | propose j roster complete cs => simp [Opening, Input.Opens]
  | reconcile j cs => simp [Opening, Input.Opens]
  | notice r n => simp [Opening, Input.Opens]

section Records
variable {j k : κ} {b : Bool}

theorem granted_propose {roster : List κ} {complete : Bool} {cs : List Result} :
    Granted j (⟨.propose k roster complete cs, b⟩ : Record ρ κ) ↔ b = true ∧ k = j := Iff.rfl

theorem released_propose {roster : List κ} {complete : Bool} {cs : List Result} :
    ¬ Released j (⟨.propose k roster complete cs, b⟩ : Record ρ κ) := fun h => h.2

theorem opening_propose {roster : List κ} {complete : Bool} {cs : List Result} :
    ¬ Opening j (⟨.propose k roster complete cs, b⟩ : Record ρ κ) := id

theorem granted_reconcile {cs : List Result} :
    ¬ Granted j (⟨.reconcile k cs, b⟩ : Record ρ κ) := fun h => h.2

theorem released_reconcile {cs : List Result} :
    Released j (⟨.reconcile k cs, b⟩ : Record ρ κ) ↔ b = true ∧ k = j := Iff.rfl

theorem opening_reconcile {cs : List Result} :
    ¬ Opening j (⟨.reconcile k cs, b⟩ : Record ρ κ) := id

theorem granted_observe {o : Observation} : ¬ Granted j (⟨.observe k o, b⟩ : Record ρ κ) :=
  fun h => h.2

theorem released_observe {o : Observation} : ¬ Released j (⟨.observe k o, b⟩ : Record ρ κ) :=
  fun h => h.2

theorem opening_observe {o : Observation} :
    Opening j (⟨.observe k o, b⟩ : Record ρ κ) ↔ k = j ∧ o.opens = true := Iff.rfl

theorem granted_notice {r : ρ} {n : Notice} : ¬ Granted j (⟨.notice r n, b⟩ : Record ρ κ) :=
  fun h => h.2

theorem released_notice {r : ρ} {n : Notice} : ¬ Released j (⟨.notice r n, b⟩ : Record ρ κ) :=
  fun h => h.2

theorem opening_notice {r : ρ} {n : Notice} : ¬ Opening j (⟨.notice r n, b⟩ : Record ρ κ) := id

end Records

/-! ## The specified reply -/

variable [DecidableEq ρ] [DecidableEq κ]

theorem specReply_propose (bind : κ → Visit ρ) (L : List (Record ρ κ)) (k : κ) (roster : List κ)
    (complete : Bool) (cs : List Result) :
    specReply bind L (.propose k roster complete cs) = .granted ↔
      Allows bind L (.propose k roster complete cs) := by
  unfold specReply Allows
  by_cases u : Used L k <;> by_cases c : complete = true <;> by_cases e : Endorsed cs <;>
    by_cases a : Active bind L (bind k).runway <;>
    by_cases rc : RosterClear bind L (bind k).runway roster <;> simp [u, c, e, a, rc]

theorem specReply_reconcile (bind : κ → Visit ρ) (L : List (Record ρ κ)) (k : κ)
    (cs : List Result) :
    specReply bind L (.reconcile k cs) = .reconciled ↔ Allows bind L (.reconcile k cs) := by
  unfold specReply Allows
  by_cases o : Outstanding L k <;> by_cases e : Endorsed cs <;> simp [o, e]

/-! ## The machine's tables -/

omit [DecidableEq ρ] [DecidableEq κ] in
theorem put_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : put f a b a = b := by
  simp [put]

omit [DecidableEq ρ] [DecidableEq κ] in
theorem put_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (ne : x ≠ a) :
    put f a b x = f x := by
  simp [put, ne]

omit [DecidableEq κ] in
theorem tally_fold (bind : κ → Visit ρ) (st : State ρ κ) (r : ρ) (roster : List κ) (t : Tally) :
    (roster.foldl (fun t j => t.add r (bind j).runway (st.slot j)) t).complete = t.complete ∧
      ((roster.foldl (fun t j => t.add r (bind j).runway (st.slot j)) t).duty = true ↔
        t.duty = true ∨ ∃ j ∈ roster, (bind j).runway = r ∧ (st.slot j).opened = true) := by
  induction roster generalizing t with
  | nil => simp
  | cons j roster ih =>
    obtain ⟨c, d⟩ := ih (t.add r (bind j).runway (st.slot j))
    refine ⟨by rw [List.foldl_cons, c]; unfold Tally.add; split <;> rfl, ?_⟩
    rw [List.foldl_cons, d]
    by_cases on : (bind j).runway = r
    · simp [Tally.add, on, or_assoc]
    · simp [Tally.add, on]

omit [DecidableEq κ] in
theorem tally_complete (bind : κ → Visit ρ) (st : State ρ κ) (r : ρ) (roster : List κ)
    (complete : Bool) : (st.tally bind r roster complete).complete = complete :=
  (tally_fold bind st r roster _).1

omit [DecidableEq κ] in
theorem tally_duty (bind : κ → Visit ρ) (st : State ρ κ) (r : ρ) (roster : List κ)
    (complete : Bool) :
    (st.tally bind r roster complete).duty = true ↔
      ∃ j ∈ roster, (bind j).runway = r ∧ (st.slot j).opened = true := by
  rw [State.tally, (tally_fold bind st r roster _).2]
  simp [Tally.start]

/-! ## The representation -/

/-- Each owner and flag of the state has its meaning over the records. -/
structure Represents (bind : κ → Visit ρ) (L : List (Record ρ κ)) (st : State ρ κ) : Prop where
  owner : ∀ r k, st.owner r = some k ↔ (bind k).runway = r ∧ Holds L k
  opened : ∀ k, (st.slot k).opened = true ↔ Open L k
  used : ∀ k, (st.slot k).used = true ↔ Used L k

omit [DecidableEq ρ] [DecidableEq κ] in
theorem represents_empty (bind : κ → Visit ρ) : Represents bind [] (State.empty : State ρ κ) where
  owner r k := by simp [State.empty, Holds, not_live_nil]
  opened k := by simp [State.empty, Open, not_live_nil]
  used k := by simp [State.empty, Used]

section
variable {bind : κ → Visit ρ} {L : List (Record ρ κ)} {st : State ρ κ}

omit [DecidableEq ρ] [DecidableEq κ] in
theorem Represents.active (rep : Represents bind L st) (r : ρ) :
    (st.owner r).isSome = true ↔ Active bind L r := by
  constructor
  · intro some
    obtain ⟨k, eq⟩ := Option.isSome_iff_exists.mp some
    exact ⟨k, (rep.owner r k).mp eq⟩
  · rintro ⟨k, rk, hk⟩
    rw [(rep.owner r k).mpr ⟨rk, hk⟩]
    rfl

omit [DecidableEq ρ] [DecidableEq κ] in
theorem Represents.holds (rep : Represents bind L st) (k : κ) :
    st.owner (bind k).runway = some k ↔ Holds L k := by
  rw [rep.owner]
  simp

omit [DecidableEq ρ] in
theorem Represents.outstanding (rep : Represents bind L st) (k : κ) :
    (decide (st.owner (bind k).runway = some k) || (st.slot k).opened) = true ↔
      Outstanding L k := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, rep.holds, rep.opened, Outstanding]

omit [DecidableEq κ] in
theorem Represents.clear (rep : Represents bind L st) (r : ρ) (roster : List κ) (complete : Bool) :
    (st.tally bind r roster complete).duty = false ↔ RosterClear bind L r roster := by
  rw [← Bool.not_eq_true, tally_duty]
  simp only [RosterClear, ← rep.opened]
  constructor
  · intro none j mem on op
    exact none ⟨j, mem, on, op⟩
  · rintro all ⟨j, mem, on, op⟩
    exact all j mem on op

theorem grant_reply (rep : Represents bind L st) (k : κ) (roster : List κ) (complete : Bool)
    (cs : List Result) :
    grantReply (st.owner (bind k).runway) (st.slot k)
        (st.tally bind (bind k).runway roster complete) (summary cs) =
      specReply bind L (.propose k roster complete cs) := by
  have u := rep.used k
  have a := rep.active (bind k).runway
  have e := summary_met_iff cs
  unfold grantReply specReply
  by_cases hu : Used L k
  · simp [hu, u.mpr hu]
  have hu' : (st.slot k).used = false := Bool.eq_false_iff.mpr fun t => hu (u.mp t)
  by_cases hc : complete = true
  · subst hc
    have d := rep.clear (bind k).runway roster true
    by_cases he : Endorsed cs
    · have he' : summary cs = .met := e.mpr he
      by_cases ha : Active bind L (bind k).runway
      · simp [hu, hu', tally_complete, he, he', ha, a.mpr ha]
      have ha' : (st.owner (bind k).runway).isSome = false :=
        Bool.eq_false_iff.mpr fun t => ha (a.mp t)
      by_cases hr : RosterClear bind L (bind k).runway roster
      · simp [hu, hu', tally_complete, he, he', ha, ha', hr, d.mpr hr]
      · have hd : (st.tally bind (bind k).runway roster true).duty = true := by
          cases hdv : (st.tally bind (bind k).runway roster true).duty
          · exact absurd (d.mp hdv) hr
          · rfl
        simp [hu, hu', tally_complete, he, he', ha, ha', hr, hd]
    · have he' : summary cs ≠ .met := fun t => he (e.mp t)
      simp [hu, hu', tally_complete, he, he']
  · have hc' : complete = false := by simpa using hc
    subst hc'
    simp [hu, hu', tally_complete]

theorem release_reply (rep : Represents bind L st) (k : κ) (cs : List Result) :
    releaseReply (st.owner (bind k).runway) k (st.slot k) (summary cs) =
      specReply bind L (.reconcile k cs) := by
  have o := rep.outstanding k
  have e := summary_met_iff cs
  unfold releaseReply specReply
  by_cases ho : Outstanding L k
  · have ho' := o.mpr ho
    by_cases he : Endorsed cs
    · simp [ho, ho', he, e.mpr he]
    · have he' : summary cs ≠ .met := fun t => he (e.mp t)
      simp [ho, ho', he, he']
  · have ho' : (decide (st.owner (bind k).runway = some k) || (st.slot k).opened) = false :=
      Bool.eq_false_iff.mpr fun t => ho (o.mp t)
    simp [ho, ho']

/-- The machine's reply is the specified reply. -/
theorem step_reply (rep : Represents bind L st) (x : Input ρ κ) :
    (step bind st x).2 = specReply bind L x := by
  cases x with
  | observe k o => rfl
  | notice r n => rfl
  | propose k roster complete cs =>
    simp only [step]
    split <;> exact grant_reply rep k roster complete cs
  | reconcile k cs =>
    simp only [step]
    split <;> exact release_reply rep k cs

/-- The state after one more input represents the records with that input's decision. -/
theorem step_represents (rep : Represents bind L st) (x : Input ρ κ) :
    Represents bind (L ++ [⟨x, decide (Allows bind L x)⟩]) (step bind st x).1 := by
  cases x with
  | observe k o =>
    have ya : decide (Allows bind L (.observe k o)) = true := decide_eq_true trivial
    rw [ya]
    refine ⟨fun r j => ?_, fun j => ?_, fun j => ?_⟩
    · simp only [step, holds_snoc, granted_observe, released_observe, false_or, not_false_eq_true,
        and_true, rep.owner]
    · simp only [step, open_snoc, opening_observe, released_observe, not_false_eq_true, and_true]
      by_cases same : j = k
      · subst same
        rw [put_same]
        unfold observeSlot
        by_cases op : o.opens = true <;> simp [op, rep.opened]
      · rw [put_other _ _ same, rep.opened]
        simp [Ne.symm same]
    · simp only [step, used_snoc, granted_observe, opening_observe, false_or]
      by_cases same : j = k
      · subst same
        rw [put_same]
        unfold observeSlot
        by_cases op : o.opens = true <;> simp [op, rep.used]
      · rw [put_other _ _ same, rep.used]
        simp [Ne.symm same]
  | notice r n =>
    have ya : decide (Allows bind L (.notice r n)) = true := decide_eq_true trivial
    rw [ya]
    simp only [step]
    refine ⟨fun r' j => ?_, fun j => ?_, fun j => ?_⟩
    · simp only [holds_snoc, granted_notice, released_notice, false_or, not_false_eq_true,
        and_true, rep.owner]
    · simp only [open_snoc, opening_notice, released_notice, false_or, not_false_eq_true,
        and_true, rep.opened]
    · simp only [used_snoc, granted_notice, opening_notice, or_false, rep.used]
  | propose k roster complete cs =>
    have gr := grant_reply rep k roster complete cs
    have spec := specReply_propose bind L k roster complete cs
    by_cases yes : Allows bind L (.propose k roster complete cs)
    · have ya : decide (Allows bind L (.propose k roster complete cs)) = true := decide_eq_true yes
      have ⟨_, _, _, inactive, _⟩ := yes
      have rg := gr.trans (spec.mpr yes)
      have state : (step bind st (.propose k roster complete cs)).1 =
          ⟨put st.owner (bind k).runway (some k), put st.slot k (grantSlot (st.slot k))⟩ := by
        simp only [step, rg, ↓reduceIte]
      rw [ya, state]
      refine ⟨fun r j => ?_, fun j => ?_, fun j => ?_⟩
      · simp only [holds_snoc, granted_propose, released_propose, true_and, not_false_eq_true,
          and_true]
        by_cases rr : r = (bind k).runway
        · subst rr
          rw [put_same]
          constructor
          · intro e
            cases e
            exact ⟨rfl, .inl rfl⟩
          · rintro ⟨on, rfl | hj⟩
            · rfl
            · exact absurd ⟨j, on, hj⟩ inactive
        · rw [put_other _ _ rr, rep.owner]
          constructor
          · rintro ⟨on, hj⟩
            exact ⟨on, .inr hj⟩
          · rintro ⟨on, rfl | hj⟩
            · exact absurd on.symm rr
            · exact ⟨on, hj⟩
      · simp only [open_snoc, opening_propose, released_propose, false_or, not_false_eq_true,
          and_true]
        by_cases same : j = k
        · subst same
          rw [put_same, grantSlot, rep.opened]
        · rw [put_other _ _ same, rep.opened]
      · simp only [used_snoc, granted_propose, opening_propose, true_and, or_false]
        by_cases same : j = k
        · subst same
          rw [put_same, grantSlot]
          simp
        · rw [put_other _ _ same, rep.used]
          simp [Ne.symm same]
    · have yn : decide (Allows bind L (.propose k roster complete cs)) = false :=
        decide_eq_false yes
      have rg : grantReply (st.owner (bind k).runway) (st.slot k)
          (st.tally bind (bind k).runway roster complete) (summary cs) ≠ .granted :=
        fun e => yes (spec.mp (gr.symm.trans e))
      have state : (step bind st (.propose k roster complete cs)).1 = st := by
        simp only [step, rg, ↓reduceIte]
      rw [yn, state]
      refine ⟨fun r j => ?_, fun j => ?_, fun j => ?_⟩
      · simp only [holds_snoc, granted_propose, released_propose, Bool.false_eq_true, false_and,
          false_or, not_false_eq_true, and_true, rep.owner]
      · simp only [open_snoc, opening_propose, released_propose, false_or, not_false_eq_true,
          and_true, rep.opened]
      · simp only [used_snoc, granted_propose, opening_propose, Bool.false_eq_true, false_and,
          or_false, rep.used]
  | reconcile k cs =>
    have rr := release_reply rep k cs
    have spec := specReply_reconcile bind L k cs
    by_cases yes : Allows bind L (.reconcile k cs)
    · have ya : decide (Allows bind L (.reconcile k cs)) = true := decide_eq_true yes
      have rg := rr.trans (spec.mpr yes)
      have state : (step bind st (.reconcile k cs)).1 =
          ⟨put st.owner (bind k).runway (releaseOwner (st.owner (bind k).runway) k),
            put st.slot k (releaseSlot (st.slot k))⟩ := by
        simp only [step, rg, ↓reduceIte]
      rw [ya, state]
      refine ⟨fun r j => ?_, fun j => ?_, fun j => ?_⟩
      · simp only [holds_snoc, granted_reconcile, released_reconcile, true_and, false_or]
        by_cases rr : r = (bind k).runway
        · subst rr
          rw [put_same, releaseOwner]
          by_cases own : st.owner (bind k).runway = some k
          · simp only [own, ↓reduceIte, reduceCtorEq, false_iff, not_and, Decidable.not_not]
            intro on hj
            have := (rep.owner _ j).mpr ⟨on, hj⟩
            rw [own] at this
            exact Option.some.inj this
          · simp only [own, ↓reduceIte, rep.owner]
            constructor
            · rintro ⟨on, hj⟩
              refine ⟨on, hj, fun e => ?_⟩
              subst e
              exact own ((rep.owner _ _).mpr ⟨on, hj⟩)
            · rintro ⟨on, hj, -⟩
              exact ⟨on, hj⟩
        · rw [put_other _ _ rr, rep.owner]
          constructor
          · rintro ⟨on, hj⟩
            refine ⟨on, hj, fun e => ?_⟩
            subst e
            exact rr on.symm
          · rintro ⟨on, hj, -⟩
            exact ⟨on, hj⟩
      · simp only [open_snoc, opening_reconcile, released_reconcile, true_and, false_or]
        by_cases same : j = k
        · subst same
          rw [put_same]
          simp [releaseSlot]
        · rw [put_other _ _ same, rep.opened]
          simp [Ne.symm same]
      · simp only [used_snoc, granted_reconcile, opening_reconcile, or_false]
        by_cases same : j = k
        · subst same
          rw [put_same]
          simp [releaseSlot, rep.used]
        · rw [put_other _ _ same, rep.used]
    · have yn : decide (Allows bind L (.reconcile k cs)) = false := decide_eq_false yes
      have rg : releaseReply (st.owner (bind k).runway) k (st.slot k) (summary cs) ≠
          .reconciled := fun e => yes (spec.mp (rr.symm.trans e))
      have state : (step bind st (.reconcile k cs)).1 = st := by
        simp only [step, rg, ↓reduceIte]
      rw [yn, state]
      refine ⟨fun r j => ?_, fun j => ?_, fun j => ?_⟩
      · simp only [holds_snoc, granted_reconcile, released_reconcile, Bool.false_eq_true,
          false_and, false_or, not_false_eq_true, and_true, rep.owner]
      · simp only [open_snoc, opening_reconcile, released_reconcile, Bool.false_eq_true, false_and,
          false_or, not_false_eq_true, and_true, rep.opened]
      · simp only [used_snoc, granted_reconcile, opening_reconcile, or_false, rep.used]

end

/-- After every history, the machine's state represents the records. -/
theorem run_represents (bind : κ → Visit ρ) (h : List (Input ρ κ)) :
    Represents bind (labels bind h) (run bind h) := by
  induction h using concat_induction with
  | nil => exact represents_empty bind
  | concat h x ih =>
    rw [labels_snoc]
    have : run bind (h ++ [x]) = (step bind (run bind h) x).1 := by
      simp [run, List.foldl_append]
    rw [this]
    exact step_represents ih x

/-- The machine's reply to every input after every history is the specified reply. -/
theorem reply_exact (bind : κ → Visit ρ) (h : List (Input ρ κ)) (x : Input ρ κ) :
    reply bind h x = specReply bind (labels bind h) x :=
  step_reply (run_represents bind h) x

theorem specReplies_snoc (bind : κ → Visit ρ) (h : List (Input ρ κ)) (x : Input ρ κ) :
    specReplies bind (h ++ [x]) = specReplies bind h ++ [specReply bind (labels bind h) x] := by
  have fst : ∀ h : List (Input ρ κ),
      (h.foldl (fun (acc : List (Record ρ κ) × List Reply) x =>
        (acc.1 ++ [⟨x, decide (Allows bind acc.1 x)⟩], acc.2 ++ [specReply bind acc.1 x]))
        ([], [])).1 = labels bind h := by
    intro h
    induction h using concat_induction with
    | nil => rfl
    | concat h x ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih, labels_snoc]
  unfold specReplies
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [fst]

theorem replies_exact (bind : κ → Visit ρ) (h : List (Input ρ κ)) :
    replies bind h = specReplies bind h := by
  have gen : ∀ h : List (Input ρ κ),
      h.foldl (fun (acc : State ρ κ × List Reply) x =>
          ((step bind acc.1 x).1, acc.2 ++ [(step bind acc.1 x).2])) (State.empty, []) =
        (run bind h, specReplies bind h) := by
    intro h
    induction h using concat_induction with
    | nil => rfl
    | concat h x ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih, specReplies_snoc, step_reply (run_represents bind h) x]
      simp [run, List.foldl_append]
  rw [replies, gen h]

/-! ## Exclusion -/

/-- At most one visit holds a grant on a runway, after every history. -/
theorem exclusive (bind : κ → Visit ρ) (h : List (Input ρ κ)) {j k : κ}
    (hj : Holds (labels bind h) j) (hk : Holds (labels bind h) k)
    (same : (bind j).runway = (bind k).runway) : j = k := by
  induction h using concat_induction generalizing j k with
  | nil => exact absurd hj not_live_nil
  | concat h x ih =>
    rw [labels_snoc, holds_snoc, granted_iff, released_iff] at hj hk
    have fresh : ∀ {i : κ} {roster complete cs}, x = .propose i roster complete cs →
        Allows bind (labels bind h) x → ¬ Active bind (labels bind h) (bind i).runway := by
      rintro i roster complete cs rfl ⟨-, -, -, inactive, -⟩
      exact inactive
    rcases hj with ⟨aj, roster, complete, cs, rfl⟩ | ⟨hj, -⟩ <;>
      rcases hk with ⟨ak, roster', complete', cs', ek⟩ | ⟨hk, -⟩
    · cases ek
      rfl
    · exact absurd ⟨k, same.symm, hk⟩ (fresh rfl (of_decide_eq_true aj))
    · subst ek
      exact absurd ⟨j, same, hj⟩ (fresh rfl (of_decide_eq_true ak))
    · exact ih hj hk same

/-- Two visits of one runway never hold grants at once, from any positions or kinds. -/
theorem no_two_grants (bind : κ → Visit ρ) (h : List (Input ρ κ)) {j k : κ} (ne : j ≠ k)
    (same : (bind j).runway = (bind k).runway) :
    ¬ (Holds (labels bind h) j ∧ Holds (labels bind h) k) :=
  fun ⟨hj, hk⟩ => ne (exclusive bind h hj hk same)

/-! ## Grants -/

/-- A granted proposal had a fresh visit, a complete roster, endorsed checks, a free runway, and
no listed visit of the runway with an open duty. -/
theorem granted_requires (bind : κ → Visit ρ) (h : List (Input ρ κ)) {k : κ} {roster : List κ}
    {complete : Bool} {cs : List Result}
    (g : reply bind h (.propose k roster complete cs) = .granted) :
    ¬ Used (labels bind h) k ∧ complete = true ∧ Endorsed cs ∧
      ¬ Active bind (labels bind h) (bind k).runway ∧
      RosterClear bind (labels bind h) (bind k).runway roster := by
  rw [reply_exact] at g
  exact (specReply_propose bind _ k roster complete cs).mp g

omit [DecidableEq ρ] [DecidableEq κ] in
/-- When the roster covers its runway, no listed duty means no duty of any visit of the
runway. -/
theorem roster_clear_iff {bind : κ → Visit ρ} {L : List (Record ρ κ)} {r : ρ} {roster : List κ}
    (cover : Covers bind L r roster) :
    RosterClear bind L r roster ↔ ∀ j, (bind j).runway = r → ¬ Open L j :=
  ⟨fun clear j on o => clear j (cover j on o) on o, fun all j _ on => all j on⟩

/-- The visits of runway `r` that have an input in the history, in order of their inputs. -/
def seenOn (bind : κ → Visit ρ) (r : ρ) (h : List (Input ρ κ)) : List κ :=
  (h.filterMap Input.subject).filter fun k => decide ((bind k).runway = r)

/-- A roster that lists every visit of the runway with an input covers the runway. -/
theorem covers_seen (bind : κ → Visit ρ) (r : ρ) (h : List (Input ρ κ)) {roster : List κ}
    (sub : ∀ j ∈ seenOn bind r h, j ∈ roster) : Covers bind (labels bind h) r roster := by
  intro j on o
  apply sub
  obtain ⟨y, mem, op⟩ := live_mem o
  have input : y.input ∈ h := by
    rw [← labels_inputs bind h]
    exact List.mem_map_of_mem mem
  obtain ⟨o', -, eq⟩ := (opening_iff (b := y.accepted)).mp op
  simp only [seenOn, List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
  exact ⟨⟨y.input, input, by rw [eq]; rfl⟩, on⟩

/-- A grant on a covering roster finds no visit of its runway holding a grant or with an open
duty. -/
theorem granted_clear (bind : κ → Visit ρ) (h : List (Input ρ κ)) {k : κ} {roster : List κ}
    {complete : Bool} {cs : List Result}
    (g : reply bind h (.propose k roster complete cs) = .granted)
    (cover : Covers bind (labels bind h) (bind k).runway roster) :
    ∀ j, (bind j).runway = (bind k).runway → ¬ Outstanding (labels bind h) j := by
  obtain ⟨-, -, -, inactive, clear⟩ := granted_requires bind h g
  rintro j on (hj | oj)
  · exact inactive ⟨j, on, hj⟩
  · exact (roster_clear_iff cover).mp clear j on oj

/-! ## Prefixes of the records -/

theorem labels_append (bind : κ → Visit ρ) (g t : List (Input ρ κ)) :
    ∃ M, labels bind (g ++ t) = labels bind g ++ M := by
  induction t using concat_induction with
  | nil => exact ⟨[], by simp⟩
  | concat t x ih =>
    obtain ⟨M, eq⟩ := ih
    exact ⟨M ++ [⟨x, decide (Allows bind (labels bind (g ++ t)) x)⟩], by
      rw [← List.append_assoc, labels_snoc, eq, List.append_assoc]⟩

theorem labels_length (bind : κ → Visit ρ) (h : List (Input ρ κ)) :
    (labels bind h).length = h.length := by
  simpa using congrArg List.length (labels_inputs bind h)

/-- A record and the records before it are the decision on an input of the history after the
records of the inputs before it. -/
theorem labels_split (bind : κ → Visit ρ) {h : List (Input ρ κ)} {u w : List (Record ρ κ)}
    {y : Record ρ κ} (eq : labels bind h = u ++ y :: w) :
    ∃ g t, h = g ++ y.input :: t ∧ u = labels bind g ∧
      y.accepted = decide (Allows bind u y.input) := by
  have eh : h = u.map Record.input ++ y.input :: w.map Record.input := by
    rw [← labels_inputs bind h, eq]
    simp
  refine ⟨u.map Record.input, w.map Record.input, eh, ?_⟩
  obtain ⟨M, eqM⟩ := labels_append bind (u.map Record.input ++ [y.input]) (w.map Record.input)
  rw [labels_snoc, List.append_assoc, List.append_assoc, List.singleton_append, ← eh, eq] at eqM
  have len : u.length = (labels bind (u.map Record.input)).length := by
    rw [labels_length, List.length_map]
  obtain ⟨eu, ey⟩ := List.append_inj eqM len
  obtain ⟨ey, -⟩ := List.cons.inj ey
  refine ⟨eu, ?_⟩
  rw [ey]
  simp only
  rw [← eu]

omit [DecidableEq ρ] [DecidableEq κ] in
/-- A condition that holds after more elements but not before started in the new elements. -/
theorem live_new {α : Type} {start stop : α → Prop} {u v : List α}
    (l : Live start stop (u ++ v)) (n : ¬ Live start stop u) : ∃ z ∈ v, start z := by
  obtain ⟨a, x, b, e, st, sp⟩ := l
  rcases List.append_eq_append_iff.mp e.symm with ⟨a', rfl, e'⟩ | ⟨c', rfl, rfl⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append] at e'
      exact ⟨x, by rw [← e']; simp, st⟩
    | cons x' a'' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e'
      exact absurd ⟨a, x, a'', rfl, st, fun y m => sp y (by simp [m])⟩ n
  · exact ⟨x, by simp, st⟩

/-- Exclusion over whole histories.  When the roster of every proposal stated complete covers its
runway, a visit's open duty on the runway of a grant was closed when the grant was made and was
opened by an observation after the grant, with no release of the grant between. -/
theorem duty_after_grant (bind : κ → Visit ρ) (h : List (Input ρ κ))
    (cover : ∀ g t k roster cs, h = g ++ .propose k roster true cs :: t →
      Covers bind (labels bind g) (bind k).runway roster)
    {j k : κ} (hk : Holds (labels bind h) k) (oj : Open (labels bind h) j)
    (same : (bind j).runway = (bind k).runway) :
    ∃ u y w, labels bind h = u ++ y :: w ∧ Granted k y ∧ ¬ Open u j ∧
      (∀ z ∈ w, ¬ Released k z) ∧ ∃ z ∈ w, Opening j z := by
  obtain ⟨u, y, w, eq, gk, nr⟩ := hk
  obtain ⟨g, t, eh, eu, ea⟩ := labels_split bind eq
  obtain ⟨acc, prop⟩ := gk
  obtain ⟨roster, complete, cs, ey⟩ :
      ∃ roster complete cs, y.input = .propose k roster complete cs := by
    revert prop
    cases y.input with
    | propose j roster complete cs =>
      rintro rfl
      exact ⟨roster, complete, cs, rfl⟩
    | observe j o => exact False.elim
    | reconcile j cs => exact False.elim
    | notice r n => exact False.elim
  have allows : Allows bind u y.input := by
    rw [ea] at acc
    exact of_decide_eq_true acc
  rw [ey] at allows
  obtain ⟨fresh, stated, -, -, clear⟩ := allows
  subst stated
  have closed : ¬ Open u j := by
    by_cases jk : j = k
    · subst jk
      intro o
      obtain ⟨z, mem, op⟩ := live_mem o
      exact fresh ⟨z, mem, .inr op⟩
    · intro o
      have cov := cover g t k roster cs (by rw [eh, ey])
      rw [← eu] at cov
      exact clear j (cov j same o) same o
  refine ⟨u, y, w, eq, ⟨acc, prop⟩, closed, nr, ?_⟩
  rw [eq] at oj
  obtain ⟨z, mem, op⟩ := live_new oj closed
  rcases List.mem_cons.mp mem with rfl | mem
  · rw [opening_iff (b := z.accepted)] at op
    obtain ⟨o, -, e⟩ := op
    rw [ey] at e
    cases e
  · exact ⟨z, mem, op⟩

/-! ## Persistence -/

/-- An endorsed reconciliation of `k`. -/
def EndorsedRelease (k : κ) (x : Input ρ κ) : Prop := ∃ cs, x = .reconcile k cs ∧ Endorsed cs

/-- A grant lasts through every later input that is not an endorsed reconciliation of its own
visit: observations, notices of closure or shift, proposals, refused reconciliations, and every
input of other visits and runways. -/
theorem holds_persists (bind : κ → Visit ρ) (h t : List (Input ρ κ)) {k : κ}
    (hk : Holds (labels bind h) k) (none : ∀ x ∈ t, ¬ EndorsedRelease k x) :
    Holds (labels bind (h ++ t)) k := by
  induction t using concat_induction with
  | nil => simpa using hk
  | concat t x ih =>
    rw [← List.append_assoc, labels_snoc, holds_snoc, released_iff]
    refine .inr ⟨ih fun y m => none y (by simp [m]), ?_⟩
    rintro ⟨a, cs, rfl⟩
    exact none _ (by simp) ⟨cs, rfl, (of_decide_eq_true a).2⟩

/-- A duty lasts through every later input that is not an endorsed reconciliation of its own
visit. -/
theorem open_persists (bind : κ → Visit ρ) (h t : List (Input ρ κ)) {k : κ}
    (hk : Open (labels bind h) k) (none : ∀ x ∈ t, ¬ EndorsedRelease k x) :
    Open (labels bind (h ++ t)) k := by
  induction t using concat_induction with
  | nil => simpa using hk
  | concat t x ih =>
    rw [← List.append_assoc, labels_snoc, open_snoc, released_iff]
    refine .inr ⟨ih fun y m => none y (by simp [m]), ?_⟩
    rintro ⟨a, cs, rfl⟩
    exact none _ (by simp) ⟨cs, rfl, (of_decide_eq_true a).2⟩

/-- An opening observation opens or renews the duty of its visit after every history, whatever
the ledger decided before. -/
theorem opening_opens (bind : κ → Visit ρ) (h : List (Input ρ κ)) (k : κ) {o : Observation}
    (op : o.opens = true) : Open (labels bind (h ++ [.observe k o])) k := by
  rw [labels_snoc, open_snoc, opening_iff]
  exact .inl ⟨o, op, rfl⟩

/-- A visit's duty depends only on its own opening observations and endorsed reconciliations:
some opening observation has no later endorsed reconciliation of the visit. -/
theorem open_own (bind : κ → Visit ρ) (h : List (Input ρ κ)) (k : κ) :
    Open (labels bind h) k ↔ Live (·.Opens k) (EndorsedRelease k) h := by
  induction h using concat_induction with
  | nil => exact ⟨fun o => absurd o not_live_nil, fun o => absurd o not_live_nil⟩
  | concat h x ih =>
    rw [labels_snoc, open_snoc, live_snoc, ← ih]
    have op : Opening k ⟨x, decide (Allows bind (labels bind h) x)⟩ ↔ x.Opens k := Iff.rfl
    rw [op]
    apply or_congr_right
    apply and_congr_right
    intro o
    apply not_congr
    rw [released_iff]
    constructor
    · rintro ⟨a, cs, rfl⟩
      exact ⟨cs, rfl, (of_decide_eq_true a).2⟩
    · rintro ⟨cs, rfl, e⟩
      exact ⟨decide_eq_true ⟨.inr o, e⟩, cs, rfl⟩

/-- Every interleaving that gives a visit the same inputs gives it the same duty. -/
theorem open_interleaving (bind : κ → Visit ρ) {h₁ h₂ : List (Input ρ κ)} (k : κ)
    (same : h₁.filter (fun x => decide (x.subject = some k)) =
      h₂.filter (fun x => decide (x.subject = some k))) :
    Open (labels bind h₁) k ↔ Open (labels bind h₂) k := by
  have sees : ∀ h : List (Input ρ κ), Live (·.Opens k) (EndorsedRelease k) h ↔
      Live (·.Opens k) (EndorsedRelease k) (h.filter (fun x => decide (x.subject = some k))) :=
    live_filter _ (fun x o => by cases x <;> simp_all [Input.Opens, Input.subject])
      (fun x ⟨cs, e, _⟩ => by subst e; simp [Input.subject])
  rw [open_own, open_own, sees h₁, sees h₂, same]

/-! ## Inputs of other visits and runways -/

/-- The runway that an input concerns. -/
def Input.runway (bind : κ → Visit ρ) : Input ρ κ → ρ
  | .observe k _ | .propose k .. | .reconcile k _ => (bind k).runway
  | .notice r _ => r

/-- One input changes at most the flags of its own visit. -/
theorem step_slot (bind : κ → Visit ρ) (st : State ρ κ) {x : Input ρ κ} {k : κ}
    (other : x.subject ≠ some k) : (step bind st x).1.slot k = st.slot k := by
  cases x with
  | observe j o =>
    have ne : k ≠ j := fun e => other (by simp [Input.subject, e])
    simp [step, put_other _ _ ne]
  | notice r n => rfl
  | propose j roster complete cs =>
    have ne : k ≠ j := fun e => other (by simp [Input.subject, e])
    simp only [step]
    split <;> simp [put_other _ _ ne]
  | reconcile j cs =>
    have ne : k ≠ j := fun e => other (by simp [Input.subject, e])
    simp only [step]
    split <;> simp [put_other _ _ ne]

/-- One input changes at most the owner of its own runway. -/
theorem step_owner (bind : κ → Visit ρ) (st : State ρ κ) {x : Input ρ κ} {r : ρ}
    (other : x.runway bind ≠ r) : (step bind st x).1.owner r = st.owner r := by
  cases x with
  | observe j o => rfl
  | notice r' n => rfl
  | propose j roster complete cs =>
    have ne : r ≠ (bind j).runway := fun e => other e.symm
    simp only [step]
    split <;> simp [put_other _ _ ne]
  | reconcile j cs =>
    have ne : r ≠ (bind j).runway := fun e => other e.symm
    simp only [step]
    split <;> simp [put_other _ _ ne]

/-- The records of other visits leave a visit's grant, duty, and use unchanged. -/
theorem frame_records (bind : κ → Visit ρ) (h : List (Input ρ κ)) {x : Input ρ κ} {k : κ}
    (other : x.subject ≠ some k) :
    (Holds (labels bind (h ++ [x])) k ↔ Holds (labels bind h) k) ∧
      (Open (labels bind (h ++ [x])) k ↔ Open (labels bind h) k) ∧
      (Used (labels bind (h ++ [x])) k ↔ Used (labels bind h) k) := by
  have g : ¬ Granted k ⟨x, decide (Allows bind (labels bind h) x)⟩ := by
    rw [granted_iff]
    rintro ⟨-, _, _, _, rfl⟩
    exact other rfl
  have rl : ¬ Released k ⟨x, decide (Allows bind (labels bind h) x)⟩ := by
    rw [released_iff]
    rintro ⟨-, _, rfl⟩
    exact other rfl
  have op : ¬ Opening k ⟨x, decide (Allows bind (labels bind h) x)⟩ := by
    rw [opening_iff]
    rintro ⟨_, -, rfl⟩
    exact other rfl
  rw [labels_snoc, holds_snoc, open_snoc, used_snoc]
  simp only [g, rl, op, false_or, not_false_eq_true, and_true, or_false, iff_self, and_self]

/-- Any number of inputs of other visits leave a visit's grant, duty, and use unchanged. -/
theorem frame_many (bind : κ → Visit ρ) (h t : List (Input ρ κ)) {k : κ}
    (other : ∀ x ∈ t, x.subject ≠ some k) :
    (Holds (labels bind (h ++ t)) k ↔ Holds (labels bind h) k) ∧
      (Open (labels bind (h ++ t)) k ↔ Open (labels bind h) k) ∧
      (Used (labels bind (h ++ t)) k ↔ Used (labels bind h) k) := by
  induction t using concat_induction with
  | nil => simp
  | concat t x ih =>
    obtain ⟨a, b, c⟩ := ih fun y m => other y (by simp [m])
    obtain ⟨a', b', c'⟩ := frame_records bind (h ++ t) (k := k) (other x (by simp))
    rw [← List.append_assoc]
    exact ⟨a'.trans a, b'.trans b, c'.trans c⟩

theorem run_snoc (bind : κ → Visit ρ) (h : List (Input ρ κ)) (x : Input ρ κ) :
    run bind (h ++ [x]) = (step bind (run bind h) x).1 := by
  simp [run, List.foldl_append]

/-- Any number of inputs of other visits leave a visit's flags in the machine. -/
theorem slot_many (bind : κ → Visit ρ) (h t : List (Input ρ κ)) {k : κ}
    (other : ∀ x ∈ t, x.subject ≠ some k) : (run bind (h ++ t)).slot k = (run bind h).slot k := by
  induction t using concat_induction with
  | nil => simp
  | concat t x ih =>
    rw [← List.append_assoc, run_snoc, step_slot bind _ (other x (by simp))]
    exact ih fun y m => other y (by simp [m])

/-- Any number of inputs of other runways leave a runway's owner in the machine. -/
theorem owner_many (bind : κ → Visit ρ) (h t : List (Input ρ κ)) {r : ρ}
    (other : ∀ x ∈ t, x.runway bind ≠ r) : (run bind (h ++ t)).owner r = (run bind h).owner r := by
  induction t using concat_induction with
  | nil => simp
  | concat t x ih =>
    rw [← List.append_assoc, run_snoc, step_owner bind _ (other x (by simp))]
    exact ih fun y m => other y (by simp [m])

/-! ## Independence of runways -/

/-- Two states agree on runway `r`: its owner and the flags of every visit bound to it. -/
def Agree (bind : κ → Visit ρ) (r : ρ) (s t : State ρ κ) : Prop :=
  s.owner r = t.owner r ∧ ∀ k, (bind k).runway = r → s.slot k = t.slot k

omit [DecidableEq ρ] [DecidableEq κ] in
theorem Agree.trans {bind : κ → Visit ρ} {r : ρ} {s t u : State ρ κ} (st : Agree bind r s t)
    (tu : Agree bind r t u) : Agree bind r s u :=
  ⟨st.1.trans tu.1, fun k on => (st.2 k on).trans (tu.2 k on)⟩

/-- An input of another runway leaves runway `r` as it was. -/
theorem agree_off (bind : κ → Visit ρ) (st : State ρ κ) {x : Input ρ κ} {r : ρ}
    (off : x.runway bind ≠ r) : Agree bind r (step bind st x).1 st := by
  refine ⟨step_owner bind st off, fun k on => step_slot bind st fun e => off ?_⟩
  cases x <;> simp_all [Input.subject, Input.runway]

omit [DecidableEq κ] in
theorem tally_agree {bind : κ → Visit ρ} {r : ρ} {s t : State ρ κ} (a : Agree bind r s t)
    (roster : List κ) (complete : Bool) :
    s.tally bind r roster complete = t.tally bind r roster complete := by
  unfold State.tally
  generalize Tally.start complete = acc
  induction roster generalizing acc with
  | nil => rfl
  | cons j roster ih =>
    simp only [List.foldl_cons]
    have : acc.add r (bind j).runway (s.slot j) = acc.add r (bind j).runway (t.slot j) := by
      unfold Tally.add
      by_cases on : (bind j).runway = r
      · rw [a.2 j on]
      · simp [on]
    rw [this, ih]

/-- On agreeing states, an input of runway `r` gets the same reply and leaves agreeing states. -/
theorem agree_on (bind : κ → Visit ρ) {s t : State ρ κ} {r : ρ} (a : Agree bind r s t)
    {x : Input ρ κ} (on : x.runway bind = r) :
    (step bind s x).2 = (step bind t x).2 ∧ Agree bind r (step bind s x).1 (step bind t x).1 := by
  cases x with
  | observe k o =>
    simp only [Input.runway] at on
    refine ⟨rfl, a.1, fun j _ => ?_⟩
    simp only [step, put]
    split
    · rename_i e
      subst e
      rw [a.2 _ on]
    · exact a.2 j (by assumption)
  | notice r' n => exact ⟨rfl, a⟩
  | propose k roster complete cs =>
    simp only [Input.runway] at on
    subst on
    have o := a.1
    have sl := a.2 k rfl
    have ta := tally_agree a roster complete
    simp only [step, o, sl, ta]
    split
    · refine ⟨rfl, by simp [put], fun j on => ?_⟩
      simp only [put]
      split
      · rfl
      · exact a.2 j on
    · exact ⟨rfl, a⟩
  | reconcile k cs =>
    simp only [Input.runway] at on
    subst on
    have o := a.1
    have sl := a.2 k rfl
    simp only [step, o, sl]
    split
    · refine ⟨rfl, by simp [put], fun j on => ?_⟩
      simp only [put]
      split
      · rfl
      · exact a.2 j on
    · exact ⟨rfl, a⟩

/-- The inputs of runway `r` in a history. -/
def onRunway (bind : κ → Visit ρ) (r : ρ) (h : List (Input ρ κ)) : List (Input ρ κ) :=
  h.filter fun x => decide (x.runway bind = r)

theorem run_agree (bind : κ → Visit ρ) (r : ρ) (h : List (Input ρ κ)) :
    Agree bind r (run bind h) (run bind (onRunway bind r h)) := by
  induction h using concat_induction with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | concat h x ih =>
    have run_eq : ∀ g : List (Input ρ κ), run bind (g ++ [x]) = (step bind (run bind g) x).1 :=
      fun g => by simp [run, List.foldl_append]
    rw [run_eq, onRunway, List.filter_append]
    by_cases on : x.runway bind = r
    · simp only [List.filter_cons, on, decide_true, ↓reduceIte, List.filter_nil]
      rw [run_eq]
      exact (agree_on bind ih on).2
    · simp only [List.filter_cons, on, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.append_nil]
      exact (agree_off bind (run bind h) on).trans ih

/-- The reply to an input of runway `r` depends only on the inputs of runway `r` before it. -/
theorem reply_runway (bind : κ → Visit ρ) (h : List (Input ρ κ)) {x : Input ρ κ} {r : ρ}
    (on : x.runway bind = r) : reply bind h x = reply bind (onRunway bind r h) x :=
  (agree_on bind (run_agree bind r h) on).1

/-- The specified reply and the grants, duties, and uses of the visits of runway `r` depend only
on the inputs of runway `r`, in every interleaving with other runways. -/
theorem spec_runway (bind : κ → Visit ρ) (h : List (Input ρ κ)) (r : ρ) :
    (∀ x : Input ρ κ, x.runway bind = r →
      specReply bind (labels bind h) x = specReply bind (labels bind (onRunway bind r h)) x) ∧
    (Active bind (labels bind h) r ↔ Active bind (labels bind (onRunway bind r h)) r) ∧
    ∀ k, (bind k).runway = r →
      (Holds (labels bind h) k ↔ Holds (labels bind (onRunway bind r h)) k) ∧
      (Open (labels bind h) k ↔ Open (labels bind (onRunway bind r h)) k) ∧
      (Used (labels bind h) k ↔ Used (labels bind (onRunway bind r h)) k) := by
  have a := run_agree bind r h
  have rep := run_represents bind h
  have rep' := run_represents bind (onRunway bind r h)
  refine ⟨fun x on => ?_, ?_, fun k on => ?_⟩
  · rw [← reply_exact, ← reply_exact]
    exact reply_runway bind h on
  · rw [← rep.active, ← rep'.active, a.1]
  · refine ⟨?_, ?_, ?_⟩
    · rw [← rep.holds, ← rep'.holds, on, a.1]
    · rw [← rep.opened, ← rep'.opened, a.2 k on]
    · rw [← rep.used, ← rep'.used, a.2 k on]

/-- Two histories with the same inputs of runway `r` give the same replies to its inputs. -/
theorem runway_interleaving (bind : κ → Visit ρ) {h₁ h₂ : List (Input ρ κ)} {r : ρ}
    (same : onRunway bind r h₁ = onRunway bind r h₂) {x : Input ρ κ} (on : x.runway bind = r) :
    reply bind h₁ x = reply bind h₂ x := by
  rw [reply_runway bind h₁ on, reply_runway bind h₂ on, same]

/-! ## Records of refusals, observations, and notices -/

/-- A refused proposal changes no visit's grant, duty, or use. -/
theorem refused_records (bind : κ → Visit ρ) (h : List (Input ρ κ)) {k : κ} {roster : List κ}
    {complete : Bool} {cs : List Result}
    (no : specReply bind (labels bind h) (.propose k roster complete cs) ≠ .granted) (j : κ) :
    (Holds (labels bind (h ++ [.propose k roster complete cs])) j ↔ Holds (labels bind h) j) ∧
      (Open (labels bind (h ++ [.propose k roster complete cs])) j ↔ Open (labels bind h) j) ∧
      (Used (labels bind (h ++ [.propose k roster complete cs])) j ↔ Used (labels bind h) j) := by
  have yn : decide (Allows bind (labels bind h) (.propose k roster complete cs)) = false :=
    decide_eq_false fun yes => no ((specReply_propose bind _ k roster complete cs).mpr yes)
  rw [labels_snoc, yn, holds_snoc, open_snoc, used_snoc]
  simp only [granted_propose, released_propose, opening_propose, Bool.false_eq_true, false_and,
    false_or, not_false_eq_true, and_true, or_false, iff_self, and_self]

/-- No observation creates, renews, or ends a grant, on any runway. -/
theorem observe_holds (bind : κ → Visit ρ) (h : List (Input ρ κ)) (k : κ) (o : Observation)
    (j : κ) : Holds (labels bind (h ++ [.observe k o])) j ↔ Holds (labels bind h) j := by
  rw [labels_snoc, holds_snoc]
  simp only [granted_observe, released_observe, false_or, not_false_eq_true, and_true]

theorem observe_active (bind : κ → Visit ρ) (h : List (Input ρ κ)) (k : κ) (o : Observation)
    (r : ρ) :
    Active bind (labels bind (h ++ [.observe k o])) r ↔ Active bind (labels bind h) r := by
  simp only [Active, observe_holds]

/-- A notice of closure, reopening, or shift changes no visit's grant, duty, or use. -/
theorem notice_records (bind : κ → Visit ρ) (h : List (Input ρ κ)) (r : ρ) (n : Notice) (j : κ) :
    (Holds (labels bind (h ++ [.notice r n])) j ↔ Holds (labels bind h) j) ∧
      (Open (labels bind (h ++ [.notice r n])) j ↔ Open (labels bind h) j) ∧
      (Used (labels bind (h ++ [.notice r n])) j ↔ Used (labels bind h) j) := by
  rw [labels_snoc, holds_snoc, open_snoc, used_snoc]
  simp only [granted_notice, released_notice, opening_notice, false_or, not_false_eq_true,
    and_true, or_false, iff_self, and_self]

/-! ## Refusals and observations -/

/-- A refused proposal leaves every table unchanged. -/
theorem refused_unchanged (bind : κ → Visit ρ) (st : State ρ κ) {k : κ} {roster : List κ}
    {complete : Bool} {cs : List Result}
    (no : (step bind st (.propose k roster complete cs)).2 ≠ .granted) :
    (step bind st (.propose k roster complete cs)).1 = st := by
  by_cases rg : grantReply (st.owner (bind k).runway) (st.slot k)
      (st.tally bind (bind k).runway roster complete) (summary cs) = .granted
  · exact absurd (by simp only [step, rg, ↓reduceIte]) no
  · simp only [step, rg, ↓reduceIte]

/-- A reconciliation that is not accepted, with no open item or with unendorsed checks, leaves
every table unchanged. -/
theorem unreconciled_unchanged (bind : κ → Visit ρ) (st : State ρ κ) {k : κ} {cs : List Result}
    (no : (step bind st (.reconcile k cs)).2 ≠ .reconciled) :
    (step bind st (.reconcile k cs)).1 = st := by
  by_cases rg : releaseReply (st.owner (bind k).runway) k (st.slot k)
      (summary cs) = .reconciled
  · exact absurd (by simp only [step, rg, ↓reduceIte]) no
  · simp only [step, rg, ↓reduceIte]

/-- No observation or notice creates, changes, or ends a grant. -/
theorem observation_owner (bind : κ → Visit ρ) (st : State ρ κ) {x : Input ρ κ}
    (obs : (∃ k o, x = .observe k o) ∨ ∃ r n, x = .notice r n) :
    (step bind st x).1.owner = st.owner := by
  rcases obs with ⟨k, o, rfl⟩ | ⟨r, n, rfl⟩ <;> rfl

/-- A reconciliation of `k` changes no other visit's grant or duty, even with endorsed checks:
the owner of its runway becomes free only when it was `k`. -/
theorem reconcile_owner (bind : κ → Visit ρ) (st : State ρ κ) (k : κ) (cs : List Result)
    (r : ρ) :
    (step bind st (.reconcile k cs)).1.owner r = st.owner r ∨
      (st.owner r = some k ∧ (step bind st (.reconcile k cs)).1.owner r = none) := by
  simp only [step]
  split
  · simp only [put, releaseOwner]
    by_cases rr : r = (bind k).runway
    · subst rr
      by_cases own : st.owner (bind k).runway = some k <;> simp [own]
    · simp [rr]
  · exact .inl rfl

end Demos.ATC.Ledger
