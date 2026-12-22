module

public import Demos.ATC.ScopedSources

@[expose] public section

/-! The ledger and the local monitors read one history.  Each request checks a
policy's local requirements and a separate inventory of named reports.  A local
monitor can read ledger decisions as well as evidence.  The caller supplies the
visit bindings, applicable rules, designated sources, changes of conditions, and
the completeness of the traffic record. -/

namespace Demos.ATC.Shift

open Ledger Ledger.Words
open Composite (Operation HostState Seen)
open Sources (SourceInventory SourcesMet)

abbrev Report := Sources.Report UInt64 Nat Nat
abbrev Inventory := SourceInventory UInt64 Nat Nat

inductive Refresh where
  | unchanged
  | visit (key : UInt64)
  | all

inductive Evidence (α : Type) where
  | localEvent (payload : α) (refresh : Refresh)
  | report (r : Report)

abbrev State (α : Type) := HostState (Evidence α)
abbrev Entry (α : Type) := Seen (Evidence α) Pair UInt64

inductive Event (α : Type) where
  | evidence (e : Evidence α)
  | observe (key : UInt64) (what : Ledger.Observation)
  | notice (strip : Pair) (what : Notice)
  | propose (key : UInt64) (roster : List UInt64) (complete : Bool) (inv : Inventory)
  | reconcile (key : UInt64) (inv : Inventory)

variable {α : Type}

structure Rule (α : Type) where
  ε : Type
  σ : Type
  check : Monitor (Entry α) ε σ
  spec : List ε → Result
  meaning : check.Meaning spec

structure Policy (α : Type) where
  bind : UInt64 → Visit Pair
  rules : Operation → UInt64 → List (Rule α)
  members : Operation → UInt64 → List UInt64

def report? : Entry α → Option Report
  | .evidence (.report r) => some r
  | _ => none

def changes (k : UInt64) : Entry α → Bool
  | .evidence (.localEvent _ .all) => true
  | .evidence (.localEvent _ (.visit j)) => k == j
  | .record ⟨.observe j o, _⟩ => k == j && o.opens
  | .record ⟨.propose j .., ok⟩ => k == j && ok
  | _ => false

def period (h : List (Entry α)) (k : UInt64) : Nat := (h.filter (changes k)).length

def requirements (p : Policy α) (h : List (Entry α)) (op : Operation) (k : UInt64)
    (inv : Inventory) : List Result :=
  (p.rules op k).map (fun r => r.check.eval h) ++
    Sources.sourceChecks (inv.checked op k (p.members op k) (period h)) (h.filterMap report?)

def Meets (p : Policy α) (h : List (Entry α)) (op : Operation) (k : UInt64)
    (inv : Inventory) : Prop :=
  (∀ r ∈ p.rules op k, r.spec (h.filterMap r.check.project) = .met) ∧
    Composite.InScope op k (p.members op k) (period h) inv.obligations ∧
    SourcesMet inv (h.filterMap report?)

def applyRequest (p : Policy α) (s : State α) (q : Request Pair UInt64) : State α × UInt64 :=
  let input := q.input p.bind (recorded p.bind) (s.history p.bind)
  let out := s.tables.call p.bind input
  (⟨s.seen ++ [.record ⟨input, Composite.accepted out.2⟩], s.requests ++ [q], out.1⟩, out.2)

def step (p : Policy α) (s : State α) : Event α → State α × UInt64
  | .evidence e => ({ s with seen := s.seen ++ [.evidence e] }, 1)
  | .observe k o => applyRequest p s (.observe k o)
  | .notice r n => applyRequest p s (.notice r n)
  | .propose k ext complete inv =>
    applyRequest p s (.propose k ext complete (requirements p s.seen .grant k inv))
  | .reconcile k inv =>
    applyRequest p s (.reconcile k (requirements p s.seen .release k inv))

def run (p : Policy α) (events : List (Event α)) : State α :=
  events.foldl (fun s x => (step p s x).1) HostState.start

def records (s : State α) : List (Record Pair UInt64) := s.seen.filterMap Seen.record?

theorem run_snoc (p : Policy α) (events : List (Event α)) (x : Event α) :
    run p (events ++ [x]) = (step p (run p events) x).1 := by
  simp [run, List.foldl_append]

theorem requirements_iff (p : Policy α) (h : List (Entry α)) (op : Operation)
    (k : UInt64) (inv : Inventory) :
    Endorsed (requirements p h op k inv) ↔ Meets p h op k inv := by
  have combine (xs ys : List Result) (ne : ys ≠ []) :
      Endorsed (xs ++ ys) ↔ (∀ x ∈ xs, x = .met) ∧ Endorsed ys := by
    simp [Endorsed, ne]
    grind
  have nonempty (i : Inventory) (rs : List Report) : Sources.sourceChecks i rs ≠ [] := by
    rw [Sources.checks_values]
    cases i with
    | mk entries certified =>
      cases entries <;> simp [List.flatMap_cons]
  unfold requirements Meets
  rw [combine _ _ (nonempty _ _), Sources.endorsed_iff, Sources.scoped_iff]
  apply and_congr_left'
  simp only [List.forall_mem_map]
  exact forall_congr' fun r => forall_congr' fun _ => by rw [Composite.eval_meaning r.meaning]

def Consistent (p : Policy α) (s : State α) : Prop :=
  records s = labels p.bind (s.history p.bind) ∧
    s.tables = Storage.run p.bind (s.history p.bind)

theorem request_consistent (p : Policy α) (s : State α) (q : Request Pair UInt64)
    (ok : Consistent p s) : Consistent p (applyRequest p s q).1 :=
  Composite.record_step p.bind q ok.1 ok.2 rfl

theorem consistent (p : Policy α) (events : List (Event α)) : Consistent p (run p events) := by
  induction events using Ledger.concat_induction with
  | nil => exact ⟨rfl, rfl⟩
  | concat es e ih =>
    rw [run_snoc]
    cases e with
    | evidence x =>
      refine ⟨?_, ih.2⟩
      simp only [step, records, List.filterMap_append, List.filterMap_cons, Seen.record?,
        List.filterMap_nil, List.append_nil]
      exact ih.1
    | _ => exact request_consistent p _ _ ih

end Demos.ATC.Shift
