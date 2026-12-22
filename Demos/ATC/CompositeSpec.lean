module

public import Demos.ATC.LedgerHost

@[expose] public section

/-! The evidence of a ledger request, stated over obligation keys and the actual events.

For each attempted grant or reconciliation, the applicable policy supplies an immutable list of
obligation keys, and the host states whether that list is certified complete (`Inventory`).  A key
names the visit, the operation, the rule, and the period of validity (`Obligation`), so a result
counts only for its exact key: a result of another visit, another operation, another rule, or an
earlier period answers another key.  The policy's keys for a request name the request's operation,
the visits whose requirements apply to it, and their current periods.  The host refreshes the period
of a visit's keys at every material change, and the period of its release keys at every opening and
accepted grant.  The certification of the rule set is separate from the completeness of the traffic
roster.

Monitors produce the judgments.  Each monitor answers one key, reads the actual events through a
projection that the host supplies, and has a meaning: a local invariant of its projected history
and state, which its first state satisfies and each step keeps, and from which its observer's
result is a function of the projected history alone (`Monitor.Meaning`, `Instance`).  The actual
events are the ledger's records, each with its decision, and the host's evidence items (`Seen`),
so a refused proposal followed by an observation is a different history from a grant.  One event
can reach several monitors.  The host fixes the family for the run and builds each member for its
key: the projection selects the events that bear on the key's rule for its visit at its period, and
the meaning states that rule.  Every member judges at every request, a monitor without evidence
giving the result of its first state, so a key has no judgment exactly when no member answers it.

A request's checks are endorsed exactly when the inventory is certified and nonempty and every key
of it has at least one judgment and only met judgments (`AllMet`).  The value of a key is the
judgment when all its judgments agree, unknown when there is none, and inconsistent when two
disagree (`Reported`).  Repeated equal judgments are harmless, and judgments of other keys do not
count. -/

namespace Demos.ATC.Composite

open Demos.ATC.Ledger

inductive Operation where
  | grant | release
  deriving DecidableEq, Repr

/-- An obligation key: the visit, the operation, the applicable rule, and the period of validity. -/
structure Obligation (κ ν : Type) where
  visit : κ
  operation : Operation
  rule : ν
  period : Nat
  deriving DecidableEq, Repr

/-- The keys that the applicable policy requires for one request, and whether the host certifies
the list complete. -/
structure Inventory (κ ν : Type) where
  keys : List (Obligation κ ν)
  certified : Bool
  deriving DecidableEq, Repr

variable {α ε σ ρ κ ν : Type}

/-- The checks of a request are endorsed: a certified, nonempty inventory, each key with at least
one judgment, and every judgment of each key met. -/
def AllMet (inv : Inventory κ ν) (js : List (Obligation κ ν × Result)) : Prop :=
  inv.certified = true ∧ inv.keys ≠ [] ∧
    ∀ o ∈ inv.keys, (∃ r, (o, r) ∈ js) ∧ ∀ r, (o, r) ∈ js → r = .met

/-- The value `v` of the key `o` under the judgments `js`: unknown with no judgment, the common
value of agreeing judgments, and inconsistent when two judgments disagree. -/
def Reported (js : List (Obligation κ ν × Result)) (o : Obligation κ ν) (v : Result) : Prop :=
  ((∀ r, (o, r) ∉ js) ∧ v = .unknown) ∨
    ((∃ r, (o, r) ∈ js) ∧ ∀ r, (o, r) ∈ js → r = v) ∨
    ((∃ r₁ r₂, (o, r₁) ∈ js ∧ (o, r₂) ∈ js ∧ r₁ ≠ r₂) ∧ v = .inconsistent)

/-- An actual event: a ledger record with its decision, or an evidence item of the host. -/
inductive Seen (α ρ κ : Type) where
  | record (r : Record ρ κ)
  | evidence (a : α)

def Seen.record? : Seen α ρ κ → Option (Record ρ κ)
  | .record r => some r
  | .evidence _ => none

/-- A monitor's meaning: a local invariant of its projected history and its state, which the first
state satisfies and every step keeps, and under which the observer gives `spec` of the projected
history. -/
def _root_.Demos.ATC.Ledger.Monitor.Meaning (m : Monitor α ε σ) (spec : List ε → Result) : Prop :=
  ∃ inv : List ε → σ → Prop, inv [] m.start ∧
    (∀ h s e, inv h s → inv (h ++ [e]) (m.step s e)) ∧ ∀ h s, inv h s → m.result s = spec h

/-- One monitor of the family: the key that it answers, its monitor over the actual events, the
meaning of its result, and the proof of that meaning. -/
structure Instance (α ρ κ ν : Type) where
  key : Obligation κ ν
  ε : Type
  σ : Type
  monitor : Monitor (Seen α ρ κ) ε σ
  spec : List ε → Result
  meaning : monitor.Meaning spec

/-- The judgments that the family's meanings give after the actual events `L`. -/
def specJudgments (is : List (Instance α ρ κ ν)) (L : List (Seen α ρ κ)) :
    List (Obligation κ ν × Result) :=
  is.map fun i => (i.key, i.spec (L.filterMap i.monitor.project))

end Demos.ATC.Composite
