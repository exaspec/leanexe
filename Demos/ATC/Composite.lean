module

public import Demos.ATC.CompositeSpec
public import Demos.ATC.LedgerExport

@[expose] public section

/-! The composite host: the monitors' judgments, the check list of each request, and the calls of
the compiled ledger.

For each console step the host does the following (`HostState.step`).  An evidence item joins the
actual events.  A ledger action becomes a request; a proposal or a reconciliation takes as checks
the value of each key of its inventory under the judgments of every monitor over the actual events
so far (`checksFor`, `resolve`, `judgments`), followed by unknown for an uncertified or empty
inventory.  The request becomes a ledger input whose roster lists every key recorded for the runway
followed by the request's external keys (`recorded`), the host makes the calls of `Storage.call` on
its tables, and the input joins the actual events with the decision that the reply gives
(`accepted`). -/

namespace Demos.ATC.Composite

open Demos.ATC.Ledger Demos.ATC.Ledger.Words

variable {α κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/-- The value of a key: unknown with no judgment, the judgment when all its judgments agree, and
inconsistent otherwise. -/
def resolve (js : List (Obligation κ ν × Result)) (o : Obligation κ ν) : Result :=
  match js.filterMap (fun j => if j.1 = o then some j.2 else none) with
  | [] => .unknown
  | r :: rs => if rs.all (· == r) then r else .inconsistent

/-- The checks of a request: the value of each key of the inventory, followed by unknown when the
inventory is uncertified or empty. -/
def checksFor (inv : Inventory κ ν) (js : List (Obligation κ ν × Result)) : List Result :=
  inv.keys.map (resolve js) ++ if inv.certified && !inv.keys.isEmpty then [] else [.unknown]

/-- The judgments of the family's monitors after the actual events `L`. -/
def judgments {ρ : Type} (is : List (Instance α ρ κ ν)) (L : List (Seen α ρ κ)) :
    List (Obligation κ ν × Result) :=
  is.map fun i => (i.key, i.monitor.eval L)

/-- A console step: an evidence item, or a ledger action, whose proposal or reconciliation carries
the inventory that the applicable policy supplies. -/
inductive Console (α ν : Type) where
  | evidence (a : α)
  | observe (k : UInt64) (o : Ledger.Observation)
  | notice (r : Pair) (n : Ledger.Notice)
  | propose (k : UInt64) (external : List UInt64) (complete : Bool) (inv : Inventory UInt64 ν)
  | reconcile (k : UInt64) (inv : Inventory UInt64 ν)

/-- The request of a ledger action under the judgments `js`. -/
def Console.request (js : List (Obligation UInt64 ν × Result)) :
    Console α ν → Option (Request Pair UInt64)
  | .evidence _ => none
  | .observe k o => some (.observe k o)
  | .notice r n => some (.notice r n)
  | .propose k ext complete inv => some (.propose k ext complete (checksFor inv js))
  | .reconcile k inv => some (.reconcile k (checksFor inv js))

/-- A reply code accepts the input: recorded, granted, or reconciled. -/
def accepted (code : UInt64) : Bool := code == 1 || code == 2 || code == 3

/-- The host's state: the actual events, the requests, and the word tables. -/
structure HostState (α : Type) where
  seen : List (Seen α Pair UInt64)
  requests : List (Request Pair UInt64)
  tables : Storage

def HostState.start : HostState α := ⟨[], [], Storage.empty⟩

/-- The ledger history of the requests so far, with the roster of every recorded key. -/
def HostState.history (bind : UInt64 → Visit Pair) (C : HostState α) : List (Input Pair UInt64) :=
  build bind (recorded bind) C.requests

def HostState.step (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (C : HostState α) (x : Console α ν) : HostState α :=
  match x, x.request (judgments is C.seen) with
  | .evidence a, _ => { C with seen := C.seen ++ [.evidence a] }
  | _, none => C
  | _, some q =>
    let input := q.input bind (recorded bind) (C.history bind)
    let out := C.tables.call bind input
    ⟨C.seen ++ [.record ⟨input, accepted out.2⟩], C.requests ++ [q], out.1⟩

def HostState.run (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (steps : List (Console α ν)) : HostState α :=
  steps.foldl (HostState.step bind is) HostState.start

end Demos.ATC.Composite
