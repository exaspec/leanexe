module

public import Demos.ATC.Composite

@[expose] public section

/-! The host supplies a certified list of obligations and the mandatory sources for each.
Each report contributes to its obligation's aggregate and to the finding for its source.
A silent source contributes no report.  A missing required finding has value `.unknown`.

Each obligation names a visit, an operation, a rule, and an evidence period.  A report
remains effective for its key.  The host determines when a period ends and which obligation
a report answers.  Independent facts need distinct keys. -/

namespace Demos.ATC.Sources

open Demos.ATC.Ledger Demos.ATC.Ledger.Words
open Demos.ATC.Composite (Obligation Inventory Reported resolve checksFor Seen HostState accepted)

/-- A report of a source: the source, the obligation key that the host attributes it to, and its
result. -/
structure Report (κ ν σ : Type) where
  source : σ
  key : Obligation κ ν
  result : Result
  deriving DecidableEq, Repr

/-- An applicable obligation with its designated mandatory sources, in order. -/
structure Entry (κ ν σ : Type) where
  key : Obligation κ ν
  mandatory : List σ
  deriving DecidableEq, Repr

/-- The obligations that the applicable policy requires for one request, each with its designated
mandatory sources, and whether the host certifies the inventory complete. -/
structure SourceInventory (κ ν σ : Type) where
  entries : List (Entry κ ν σ)
  certified : Bool
  deriving DecidableEq, Repr

variable {κ ν σ : Type}

/-! ## The specification -/

/-- The key and result of every report, of every source. -/
def pooled (rs : List (Report κ ν σ)) : List (Obligation κ ν × Result) :=
  rs.map fun r => (r.key, r.result)

/-- The reports of the source `s`. -/
def fromSource [DecidableEq σ] (s : σ) (rs : List (Report κ ν σ)) : List (Report κ ν σ) :=
  rs.filter fun r => decide (r.source = s)

/-- The aggregate finding `v` of the obligation `o`: the `Reported` meaning over the reports of
every source with exactly the key `o`. -/
def Aggregate (rs : List (Report κ ν σ)) (o : Obligation κ ν) (v : Result) : Prop :=
  Reported (pooled rs) o v

/-- The finding `v` of the source `s` for the obligation `o`: the `Reported` meaning over the
reports of `s` with exactly the key `o`. -/
def Single [DecidableEq σ] (rs : List (Report κ ν σ)) (o : Obligation κ ν) (s : σ)
    (v : Result) : Prop :=
  Reported (pooled (fromSource s rs)) o v

/-- The request is endorsed: a certified, nonempty inventory, and for each obligation a met
aggregate and a met finding of each designated mandatory source. -/
def SourcesMet [DecidableEq σ] (inv : SourceInventory κ ν σ) (rs : List (Report κ ν σ)) : Prop :=
  inv.certified = true ∧ inv.entries ≠ [] ∧
    ∀ e ∈ inv.entries, Aggregate rs e.key .met ∧ ∀ s ∈ e.mandatory, Single rs e.key s .met

/-! ## The checker -/

/-- The role of a finding: the aggregate of an obligation, or one source's finding. -/
inductive Role (σ : Type) where
  | aggregate
  | source (s : σ)
  deriving DecidableEq, Repr

/-- The key of a finding: the obligation's visit, operation, and period, with the role beside its
rule. -/
def _root_.Demos.ATC.Composite.Obligation.tagged (o : Obligation κ ν) (role : Role σ) :
    Obligation κ (ν × Role σ) :=
  ⟨o.visit, o.operation, (o.rule, role), o.period⟩

/-- The finding keys of an inventory: for each obligation in order, its aggregate key and then the
key of each designated mandatory source in order, with the inventory's certification. -/
def SourceInventory.encode (inv : SourceInventory κ ν σ) : Inventory κ (ν × Role σ) :=
  ⟨inv.entries.flatMap fun e =>
      e.key.tagged .aggregate :: e.mandatory.map fun s => e.key.tagged (.source s),
    inv.certified⟩

/-- The observations of the reports: each report is an observation of its obligation's aggregate
key and one of its source's key. -/
def observations (rs : List (Report κ ν σ)) : List (Obligation κ (ν × Role σ) × Result) :=
  rs.flatMap fun r =>
    [(r.key.tagged .aggregate, r.result), (r.key.tagged (.source r.source), r.result)]

/-- The checks of a request: for each obligation, the aggregate and then each designated mandatory
source's finding, followed by unknown when the inventory is uncertified or empty. -/
def sourceChecks [DecidableEq κ] [DecidableEq ν] [DecidableEq σ] (inv : SourceInventory κ ν σ)
    (rs : List (Report κ ν σ)) : List Result :=
  checksFor inv.encode (observations rs)

/-! ## The host -/

/-- A console step: a source's report, or a ledger action, whose proposal or reconciliation carries
the inventory that the applicable policy supplies. -/
inductive Console (ν σ : Type) where
  | report (r : Report UInt64 ν σ)
  | observe (k : UInt64) (o : Ledger.Observation)
  | notice (r : Pair) (n : Ledger.Notice)
  | propose (k : UInt64) (external : List UInt64) (complete : Bool)
      (inv : SourceInventory UInt64 ν σ)
  | reconcile (k : UInt64) (inv : SourceInventory UInt64 ν σ)

/-- The report of a console step. -/
def Console.report? {ν σ : Type} : Console ν σ → Option (Report UInt64 ν σ)
  | .report r => some r
  | _ => none

/-- The reports among the events, in order. -/
def reportsOf {ρ : Type} (L : List (Seen (Report κ ν σ) ρ κ)) : List (Report κ ν σ) :=
  L.filterMap fun
    | .evidence r => some r
    | .record _ => none

variable [DecidableEq ν] [DecidableEq σ]

/-- The request of a ledger action under the reports `rs`. -/
def Console.request (rs : List (Report UInt64 ν σ)) : Console ν σ → Option (Request Pair UInt64)
  | .report _ => none
  | .observe k o => some (.observe k o)
  | .notice r n => some (.notice r n)
  | .propose k ext complete inv => some (.propose k ext complete (sourceChecks inv rs))
  | .reconcile k inv => some (.reconcile k (sourceChecks inv rs))

/-- One console step of the host. -/
def step (bind : UInt64 → Visit Pair) (C : HostState (Report UInt64 ν σ)) (x : Console ν σ) :
    HostState (Report UInt64 ν σ) :=
  match x, x.request (reportsOf C.seen) with
  | .report r, _ => { C with seen := C.seen ++ [.evidence r] }
  | _, none => C
  | _, some q =>
    let input := q.input bind (recorded bind) (C.history bind)
    let out := C.tables.call bind input
    ⟨C.seen ++ [.record ⟨input, accepted out.2⟩], C.requests ++ [q], out.1⟩

def run (bind : UInt64 → Visit Pair) (steps : List (Console ν σ)) : HostState (Report UInt64 ν σ) :=
  steps.foldl (step bind) HostState.start

end Demos.ATC.Sources
