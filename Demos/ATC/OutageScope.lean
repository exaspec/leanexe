module

public import Demos.ATC.OutageProof

@[expose] public section

/-! The host records each observed movement under every change key recorded before it.  All keys
are positive.  Each copy of a movement has the same time, status, and identifier.  Distinct
uncertain movements have distinct identifiers.  The host supplies these facts.

An attribution assigns carrier status to every uncertain movement.  The two histories preserve
all times and other observations.  In the lower history uncertain movements contribute clock
observations.  In the upper history they count as carrier operations.  The host starts both
records of each change from three zero words and passes each result's state words to the
next call on that record.

The proof permits every attribution.  The caller must establish independence to interpret
both extremes as possible.  If exactly one of two movements must be a carrier operation,
for example, neither extreme is possible and the result may be unknown even when all permitted
attributions agree. -/

namespace Demos.ATC.Outage.Scope

open Demos.ATC.Outage Demos.ATC.Outage.Words
open Demos.ATC.Rescue (Outcome)

/-- An observed movement. -/
inductive Movement where
  | carrier
  | noncarrier
  | uncertain (id : Nat)
  deriving DecidableEq, Repr

/-- An entry of the host's stream: an act of a change's record, or an observed movement. -/
inductive Entry where
  | act (a : Act)
  | movement (m : Movement)
  deriving DecidableEq, Repr

/-- An entry under the key of the change that it concerns, at its exact time. -/
structure Observed where
  key : UInt64
  entry : Entry
  time : UInt64
  deriving DecidableEq, Repr

/-- The act that an entry stands for under the attribution `α`. -/
def Entry.resolve (α : Nat → Bool) : Entry → Act
  | .act a => a
  | .movement .carrier => .operation
  | .movement .noncarrier => .clock
  | .movement (.uncertain m) => if α m then .operation else .clock

/-- The event that an entry stands for under the attribution `α`. -/
def Observed.resolve (α : Nat → Bool) (e : Observed) : Event := ⟨e.key, e.entry.resolve α, e.time⟩

/-- The outage stream that the host's stream stands for under the attribution `α`. -/
def project (α : Nat → Bool) (es : List Observed) : List Event :=
  es.map fun e => ⟨e.key, e.entry.resolve α, e.time⟩

/-- Every uncertain movement taken as a movement that is not an air carrier operation. -/
def lower (es : List Observed) : List Event := project (fun _ => false) es

/-- Every uncertain movement taken as an air carrier operation. -/
def upper (es : List Observed) : List Event := project (fun _ => true) es

abbrev Seven := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- The findings that the host reports for a change from the words `l` and `u` that the outage
checker returns on the lower and the upper history, in the order carriers, content, closure,
inspector, operations, available, and closed: the operations finding when the two agree and 4
otherwise, and the other six of the lower history. -/
def assess (l u : Ten) : Seven :=
  (l.2.2.2.1, l.2.2.2.2.1, l.2.2.2.2.2.1, l.2.2.2.2.2.2.1,
    if l.2.2.2.2.2.2.2.1 == u.2.2.2.2.2.2.2.1 then l.2.2.2.2.2.2.2.1 else 4,
    l.2.2.2.2.2.2.2.2.1, l.2.2.2.2.2.2.2.2.2)

/-- The findings that the host reports for the change `k` after the stream. -/
def scope (k : UInt64) (es : List Observed) : Seven :=
  assess (outageWords k (lower es)) (outageWords k (upper es))

/-- The operations finding of the change `k` over every attribution: the outcome of every
attribution, unknown included, or unknown when two attributions give different outcomes. -/
def Settled (k : UInt64) (es : List Observed) (o : Outcome) : Prop :=
  (∀ α : Nat → Bool, Operations (recordOf k (project α es)) o) ∨
    (o = .unknown ∧ ∃ (α β : Nat → Bool) (o₁ o₂ : Outcome), o₁ ≠ o₂ ∧
      Operations (recordOf k (project α es)) o₁ ∧ Operations (recordOf k (project β es)) o₂)

end Demos.ATC.Outage.Scope
