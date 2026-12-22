module

public import Demos.ATC.Shift

@[expose] public section

namespace Demos.ATC.Shift

open Ledger Ledger.Words Wasm LeanExe.Pipeline
open Composite (Seen)

variable {α : Type}

theorem grant_iff (p : Policy α) (events : List (Event α)) (k : UInt64)
    (ext : List UInt64) (complete : Bool) (inv : Inventory) :
    let s := run p events
    (step p s (.propose k ext complete inv)).2 = 2 ↔
      ¬ Used (records s) k ∧ complete = true ∧ Meets p s.seen .grant k inv ∧
      ¬ Active p.bind (records s) (p.bind k).runway ∧
      ∀ j, (p.bind j).runway = (p.bind k).runway → ¬ Open (records s) j := by
  obtain ⟨recs, tabs⟩ := consistent p events
  dsimp only [step, applyRequest]
  rw [recs, tabs, (call_step (storage_run p.bind _) _).1, step_reply (run_represents p.bind _),
    ← requirements_iff]
  have g := build_grant_iff p.bind (enumerations_complete p.bind).1
    ((run p events).history p.bind) k ext complete (requirements p (run p events).seen .grant k inv)
  exact ⟨fun h => g.mp (code_inj (b := Reply.granted) h), fun h => by rw [g.mpr h]; rfl⟩

theorem release_iff (p : Policy α) (events : List (Event α)) (k : UInt64) (inv : Inventory) :
    let s := run p events
    (step p s (.reconcile k inv)).2 = 3 ↔
      Outstanding (records s) k ∧ Meets p s.seen .release k inv := by
  obtain ⟨recs, tabs⟩ := consistent p events
  dsimp only [step, applyRequest, Request.input]
  rw [recs, tabs, (call_step (storage_run p.bind _) _).1, step_reply (run_represents p.bind _),
    ← requirements_iff, ← show (Reply.reconciled).code = 3 from rfl]
  exact (Iff.intro code_inj (congrArg Reply.code)).trans (specReply_reconcile _ _ _ _)

theorem calls (env : HostEnv Unit) (store : Store Unit) (p : Policy α) (events : List (Event α)) :
    let s := run p events
    Steps compiled.module env store p.bind Storage.empty [] (s.history p.bind) ∧
    records s = labels p.bind (s.history p.bind) ∧
    s.tables = Storage.run p.bind (s.history p.bind) :=
  ⟨series env store p.bind _, consistent p events⟩

/-- Any coexisting duty on a reserved runway opened after the reservation.
This includes a new observation following a refused proposal. -/
theorem exclusion (p : Policy α) (events : List (Event α)) :
    let h := records (run p events)
    (∀ j k, Holds h j → Holds h k → (p.bind j).runway = (p.bind k).runway → j = k) ∧
    ∀ j k, Holds h k → Open h j → (p.bind j).runway = (p.bind k).runway →
      ∃ u y w, h = u ++ y :: w ∧ Granted k y ∧ ¬ Open u j ∧
        (∀ z ∈ w, ¬ Released k z) ∧ ∃ z ∈ w, Opening j z := by
  rw [(consistent p events).1]
  exact ⟨fun _ _ hj hk same => exclusive p.bind _ hj hk same,
    fun _ _ hk oj same => build_duty_after_grant p.bind
      (enumerations_complete p.bind).1 _ hk oj same⟩

theorem one_entry (p : Policy α) (s : State α) (x : Event α) :
    ∃ e, (step p s x).1.seen = s.seen ++ [e] := by
  cases x <;> exact ⟨_, rfl⟩

theorem history_prefix (p : Policy α) (events more : List (Event α)) :
    ∃ rest, (run p (events ++ more)).seen = (run p events).seen ++ rest ∧
      rest.length = more.length := by
  induction more using Ledger.concat_induction with
  | nil => exact ⟨[], by simp⟩
  | concat es x ih =>
    obtain ⟨rest, h, len⟩ := ih
    obtain ⟨e, he⟩ := one_entry p (run p (events ++ es)) x
    exact ⟨rest ++ [e], by rw [← List.append_assoc, run_snoc, he, h, List.append_assoc], by simp [len]⟩

/-- Every local monitor takes exactly its own events, in order, including
during a continuation after an interruption. -/
theorem continuation (p : Policy α) (events more : List (Event α)) :
    ∃ rest, (run p (events ++ more)).seen = (run p events).seen ++ rest ∧
    rest.length = more.length ∧
    (∀ r : Rule α, r.check.state (run p (events ++ more)).seen =
        (rest.filterMap r.check.project).foldl r.check.step (r.check.state (run p events).seen)) ∧
    (∀ k, period (run p (events ++ more)).seen k =
        period (run p events).seen k + (rest.filter (changes k)).length) := by
  obtain ⟨rest, h, len⟩ := history_prefix p events more
  exact ⟨rest, h, len, fun _ => by simp [h, Monitor.state, List.filterMap_append, List.foldl_append],
    fun _ => by simp [period, h, List.filter_append]⟩

theorem release_accepted (p : Policy α) (es : List (Event α)) (k : UInt64) (inv : Inventory) :
    let code := (step p (run p es) (.reconcile k inv)).2
    Composite.accepted code = true ↔ code = 3 := by
  dsimp only [step, applyRequest, Request.input]
  rw [(consistent p es).2, (call_step (storage_run p.bind _) _).1,
    step_reply (run_represents p.bind _), Composite.accepted_iff]
  have ⟨a, b⟩ := Composite.reconcile_reply p.bind (labels p.bind ((run p es).history p.bind)) k
    (requirements p (run p es).seen .release k inv)
  simp only [a, b, false_or]
  exact ⟨fun h => by rw [h]; rfl, fun h => code_inj (b := Reply.reconciled) h⟩

/-- Only a successful reconciliation addressed to this visit can remove a
grant or close a ledger duty. -/
theorem preserve (p : Policy α) (es : List (Event α)) (k : UInt64) (x : Event α)
    (keep : ∀ inv, x = .reconcile k inv → (step p (run p es) x).2 ≠ 3) :
    let before := records (run p es)
    let after := records (run p (es ++ [x]))
    (Holds before k → Holds after k) ∧ (Open before k → Open after k) := by
  rw [run_snoc]
  have retain (rs : List (Record Pair UInt64)) (y : Record Pair UInt64) (no : ¬ Released k y) :
      (Holds rs k → Holds (rs ++ [y]) k) ∧ (Open rs k → Open (rs ++ [y]) k) :=
    ⟨fun h => holds_snoc.mpr (.inr ⟨h, no⟩), fun h => open_snoc.mpr (.inr ⟨h, no⟩)⟩
  cases x with
  | evidence e =>
    simp [step, records, List.filterMap_append, List.filterMap_cons, Seen.record?]
  | _ =>
    simp only [records, step, applyRequest, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, Seen.record?, Request.input]
    apply retain
    first
    | exact released_observe
    | exact released_propose
    | exact released_notice
    | rename_i j inv
      rintro ⟨ok, same⟩
      change j = k at same
      subst j
      exact keep inv rfl ((release_accepted p es k inv).mp ok)

/-- A reported opening requires a new period for this visit even if the
preceding proposal failed. -/
theorem opening (p : Policy α) (es : List (Event α)) (k : UInt64) (o : Ledger.Observation)
    (h : o.opens = true) :
    let s := run p (es ++ [.observe k o])
    Open (records s) k ∧ period s.seen k = period (run p es).seen k + 1 := by
  rw [run_snoc]
  simp [records, step, applyRequest, Request.input, List.filterMap_append,
    Seen.record?, open_snoc, Opening, Input.Opens, h, period, List.filter_append, changes]

theorem expired (p : Policy α) (es more : List (Event α)) (k : UInt64) (op : Composite.Operation)
    (inv : Inventory) (o : Composite.Obligation UInt64 Nat) (mem : o ∈ inv.obligations.keys)
    (old : o.period < period (run p es).seen o.visit) :
    ¬ Meets p (run p (es ++ more)).seen op k inv := by
  obtain ⟨_, _, _, _, grow⟩ := continuation p es more
  intro ok
  have eq := (ok.2.1 o mem).2.2
  rw [grow] at eq
  omega

end Demos.ATC.Shift
