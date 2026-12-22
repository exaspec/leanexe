module

public import Demos.ATC.ShiftProof
public import Demos.ATC.ReopeningExport

@[expose] public section

/-! A physical runway has one closure history across both directions.  The caller selects every
change for this runway in observation order, including proposals that the reviewer withholds.
Service, positive evidence of a usable direction, and recovery remain separate requirements. -/

namespace Demos.ATC.Shift.Runway

open Ledger Wasm

variable {α : Type} (select : α → Option Reopening.Proposal)

def project : Entry α → Option Reopening.Proposal
  | .evidence (.localEvent payload _) => select payload
  | _ => none

def update (s : UInt64 × UInt64) (p : Reopening.Proposal) : UInt64 × UInt64 :=
  let r := Reopening.apply s.1 s.2 p
  (r.closed, r.version)

def answer (s : UInt64 × UInt64) : Result := if s.1 = 1 then .failed else .met

def monitor : Monitor (Entry α) Reopening.Proposal (UInt64 × UInt64) :=
  ⟨project select, (0, 0), update, answer⟩

def review (ps : List Reopening.Proposal) : Result := answer (Reopening.annotate ps).2

theorem meaning : (monitor select).Meaning review := by
  refine ⟨fun ps s => s = (Reopening.annotate ps).2, rfl, ?_, ?_⟩
  · rintro ps s p rfl
    change update (Reopening.annotate ps).2 p = (Reopening.annotate (ps ++ [p])).2
    simp only [Reopening.annotate, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  · rintro ps s rfl
    rfl

def rule : Rule α :=
  ⟨Reopening.Proposal, UInt64 × UInt64, monitor select, review, meaning select⟩

theorem review_iff {h : List Reopening.Entry} (ann : Reopening.Annotated h) :
    review (h.map Prod.fst) = .met ↔ ¬ Reopening.Closed h := by
  obtain ⟨ok, same, rep⟩ := Reopening.annotate_spec (h.map Prod.fst)
  have eq := Reopening.annotated_unique ok ann same
  have closed := rep.2.1
  rw [eq] at closed
  simp [review, answer, closed]

def proposals (s : State α) := s.seen.filterMap (project select)

theorem grant (p : Policy α) (k : UInt64) (included : rule select ∈ p.rules .grant k)
    (es : List (Event α)) (ext : List UInt64) (complete : Bool) (inv : Inventory)
    (allowed : (step p (run p es) (.propose k ext complete inv)).2 = 2)
    {env : HostEnv Unit} {store : Store Unit} {h : List Reopening.Entry} {c v : UInt64}
    (trace : Reopening.Traced Reopening.compiled.module env store
      (proposals select (run p es)) h c v) :
    c = 0 ∧ ¬ Reopening.Closed h ∧
      ¬ Active p.bind (records (run p es)) (p.bind k).runway ∧
      ∀ j, (p.bind j).runway = (p.bind k).runway → ¬ Open (records (run p es)) j := by
  obtain ⟨-, -, met, free⟩ := (grant_iff p es k ext complete inv).mp allowed
  obtain ⟨ann, same, rep⟩ := Reopening.traced_sound trace
  have clear : ¬ Reopening.Closed h := (review_iff ann).mp (by rw [same]; exact met.1 _ included)
  rcases Reopening.closed_cases rep.1 with zero | one
  · exact ⟨zero, clear, free⟩
  exact absurd (rep.2.1.mp one) clear

theorem later_opening {h before after : List Reopening.Entry} {e : Reopening.Entry}
    (ann : Reopening.Annotated h) (clear : ¬ Reopening.Closed h)
    (split : h = before ++ e :: after) (closing : e.1.kind = .closing) :
    ∃ between x suffix, after = between ++ x :: suffix ∧ Reopening.Reopened x ∧
      Reopening.Later (before ++ e :: between) x.1.version ∧ x.1.findings.Endorsed := by
  apply Classical.byContradiction
  intro no
  apply clear
  refine ⟨before, e, after, split, closing, ?_⟩
  intro x mem opened
  obtain ⟨u, v, decomposition⟩ := List.append_of_mem mem
  have l := ann (before ++ e :: u) x v (by rw [split, decomposition]; simp)
  rw [Reopening.Legal, opened.1] at l
  exact no ⟨u, x, v, decomposition, opened, (l.mp opened.2).2⟩

theorem grant_history (p : Policy α) (k : UInt64) (included : rule select ∈ p.rules .grant k)
    (es : List (Event α)) (ext : List UInt64) (complete : Bool) (inv : Inventory)
    (allowed : (step p (run p es) (.propose k ext complete inv)).2 = 2)
    (env : HostEnv Unit) (store : Store Unit) :
    ∃ h v, Reopening.Traced Reopening.compiled.module env store
        (proposals select (run p es)) h 0 v ∧
      ∀ before e after, h = before ++ e :: after → e.1.kind = .closing →
        ∃ between x suffix, after = between ++ x :: suffix ∧ Reopening.Reopened x ∧
          Reopening.Later (before ++ e :: between) x.1.version ∧ x.1.findings.Endorsed := by
  obtain ⟨h, c, v, t⟩ :=
    (Reopening.series env store (proposals select (run p es))).1
  obtain ⟨zero, clear, -⟩ := grant select p k included es ext complete inv allowed t
  refine ⟨h, v, zero ▸ t, ?_⟩
  intro before e after split closing
  exact later_opening (Reopening.traced_sound t).1 clear split closing

theorem unchanged (p : Policy α) (es : List (Event α)) (x : α) (refresh : Refresh) :
    let t := run p (es ++ [.evidence (.localEvent x refresh)])
    records t = records (run p es) ∧ t.tables = (run p es).tables := by
  rw [run_snoc]
  simp [step, records, List.filterMap_append, Composite.Seen.record?]

end Demos.ATC.Shift.Runway
