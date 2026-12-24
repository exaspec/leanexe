module

public import Demos.ATC.Rescue

@[expose] public section

/-! This research model covers changes in aircraft rescue and firefighting capability under
14 CFR 139.319(g)(3) and 139.339(c)(8).  It uses FAA Part 139 CertAlert 26-06 §4 as guidance
on complete loss of capability.  The separate Rescue model covers notice to the regional manager
and each carrier when a required vehicle lacks an immediate replacement.

The host assigns each material change a fresh positive key.  Its record consists of the events
with that key in stream order.  The first event states whether the airport can no longer provide
the required Index and whether all operational capability is gone.  Capability below Index A alone
leaves the second question open.  The host supplies the facts for each change, including any
transition from partial reduction to zero.

The project uses one boundary for four notice duties.  The host supplies the boundary as
`Act.due`, identifies the applicable notices and qualified sources, and verifies the carrier list,
content, channel, and order.  At a loss of required capability, `Carriers` checks notice to every
carrier using the airport and `Content` checks for a matching NOTAM.  At zero, `Closure` also
requires a NOTAM closing the airport to air carrier operations and `Inspector` requires notice to
the assigned Airport Certification and Safety Inspector.  The host establishes that the latter
accompanied the particular closing NOTAM.  A closing notice with inaccurate content can satisfy
`Closure` and fail `Content`.  A late correction can establish `Closed`, which records issuance
without tracking cancellation or expiry.  Restoration preserves the notice duties.

The host attributes each carrier operation to every applicable change.  Each record describes
one attribution of carrier status.  An uncertain movement admits two readings, a carrier operation
and a clock observation.  The host records restoration for every affected change, including
evidence resolving uncertainty about current capability.  `Operations` retains a violation before
restoration.  `Available` tests current capability.

The joint proposal requires coverage under 139.319(a) through (d) and availability for every
change.  The 48-hour replacement provision gives no exemption.  A second change on the same key,
a missing initial change on a nonempty record, decreasing times, or contradictory initial facts
make all findings for that key inconsistent and prevent a favorable proposal for the rest of the
stream. -/

namespace Demos.ATC.Outage

open Demos.ATC.Rescue (Outcome kinds Ordered)

/-- An event of the evidence of one change.

* `change unable zero`: the change itself, unable to provide the required Index, and no
  operational capability.
* `carriers listed matching channel`: a notice to the air carriers: to every carrier of a complete
  list, matching the change, by the appropriate channel.
* `notam matching closes`: a NOTAM, its content matching the change, and closing the airport to
  air carrier operations.
* `inspector accompanies`: a notice to the assigned inspector, accompanying the closure notice.
* `due`: the boundary at which immediate action is due.
* `operation`: an observed air carrier operation.
* `restored`: a return to available capability, or evidence that capability is available.
* `clock`: an observation of the time. -/
inductive Act where
  | change (unable zero : Option Bool)
  | carriers (listed matching channel : Option Bool)
  | notam (matching closes : Option Bool)
  | inspector (accompanies : Option Bool)
  | due
  | operation
  | restored
  | clock
  deriving DecidableEq, Repr

/-- An event of the stream: the key of the change that the host attributes it to, the act, and
its exact time. -/
structure Event where
  key : UInt64
  act : Act
  time : UInt64
  deriving DecidableEq, Repr

/-- The record of the change `k`: its events, in order. -/
def recordOf (k : UInt64) (es : List Event) : List (Act × UInt64) :=
  (es.filter fun e => e.key == k).map fun e => (e.act, e.time)

def Act.isChange : Act → Bool
  | .change .. => true
  | _ => false

/-- The facts that the change states; a record without its change states none, so nothing is
required. -/
def facts : List (Act × UInt64) → Option Bool × Option Bool
  | (.change u z, _) :: _ => (u, z)
  | _ => (some false, some false)

/-- The record begins with its change and holds no other. -/
def Begins : List (Act × UInt64) → Prop
  | (.change .., _) :: rest => ∀ x ∈ rest, x.1.isChange = false
  | _ => False

/-- The change states zero capability while stating the airport able. -/
def Contradicts (rs : List (Act × UInt64)) : Prop :=
  (facts rs).2 = some true ∧ (facts rs).1 = some false

def Broken (rs : List (Act × UInt64)) : Prop :=
  rs ≠ [] ∧ ¬(Begins rs ∧ Ordered rs ∧ ¬Contradicts rs)

/-- The events before the boundary. -/
def beforeDue (rs : List (Act × UInt64)) : List (Act × UInt64) :=
  rs.takeWhile (·.1 != .due)

def Passed (rs : List (Act × UInt64)) : Prop := Act.due ∈ kinds rs

/-- An event before the boundary satisfies `p`. -/
def Early (rs : List (Act × UInt64)) (p : Act → Bool) : Prop := ∃ x ∈ beforeDue rs, p x.1 = true

/-- An event of the record satisfies `p`. -/
def Ever (rs : List (Act × UInt64)) (p : Act → Bool) : Prop := ∃ x ∈ rs, p x.1 = true

/-! ## What each event can do -/

def carrierDone : Act → Bool
  | .carriers (some true) (some true) (some true) => true
  | _ => false

def carrierMay : Act → Bool
  | .carriers a b c => a != some false && b != some false && c != some false
  | _ => false

def contentDone : Act → Bool
  | .notam (some true) _ => true
  | _ => false

def contentMay : Act → Bool
  | .notam a _ => a != some false
  | _ => false

def closureDone : Act → Bool
  | .notam _ (some true) => true
  | _ => false

def closureMay : Act → Bool
  | .notam _ c => c != some false
  | _ => false

def inspectorDone : Act → Bool
  | .inspector (some true) => true
  | _ => false

def inspectorMay : Act → Bool
  | .inspector a => a != some false
  | _ => false

def closingUnknown : Act → Bool
  | .notam _ none => true
  | _ => false

/-! ## Findings -/

/-- The notice duties apply when the airport is unable or at zero. -/
def notify (f : Option Bool × Option Bool) : Option Bool :=
  if f.1 = some true ∨ f.2 = some true then some true
  else if f.1 = some false ∧ f.2 = some false then some false else none

/-- An immediate duty that `applies`, met by an event before the boundary (`done`), that an event
before the boundary may meet (`may`), with the boundary `passed` or not. -/
def Duty (applies : Option Bool) (done may passed : Prop) : Outcome → Prop
  | .met => done ∨ applies = some false
  | .failed => ¬done ∧ applies = some true ∧ passed ∧ ¬may
  | .unknown => ¬done ∧ applies ≠ some false ∧ passed ∧ (applies = none ∨ may)
  | .pending => ¬done ∧ applies ≠ some false ∧ ¬passed
  | .inconsistent => False

/-- A finding of a record: inconsistent for a contradictory record, and `F` otherwise. -/
def Finding (rs : List (Act × UInt64)) (F : Outcome → Prop) : Outcome → Prop
  | .inconsistent => Broken rs
  | .met => ¬Broken rs ∧ F .met
  | .failed => ¬Broken rs ∧ F .failed
  | .pending => ¬Broken rs ∧ F .pending
  | .unknown => ¬Broken rs ∧ F .unknown

def Carriers (rs : List (Act × UInt64)) : Outcome → Prop :=
  Finding rs (Duty (notify (facts rs)) (Early rs carrierDone) (Early rs carrierMay) (Passed rs))

def Content (rs : List (Act × UInt64)) : Outcome → Prop :=
  Finding rs (Duty (notify (facts rs)) (Early rs contentDone) (Early rs contentMay) (Passed rs))

def Closure (rs : List (Act × UInt64)) : Outcome → Prop :=
  Finding rs (Duty (facts rs).2 (Early rs closureDone) (Early rs closureMay) (Passed rs))

/-- The inspector notice accompanies the closure notice, so it is met only with a closing NOTAM
before the boundary. -/
def Inspector (rs : List (Act × UInt64)) : Outcome → Prop :=
  Finding rs (Duty (facts rs).2 (Early rs inspectorDone ∧ Early rs closureDone)
    (Early rs inspectorMay ∧ Early rs closureMay) (Passed rs))

/-- An air carrier operation observed before any return to available capability. -/
def Operated (rs : List (Act × UInt64)) : Prop :=
  ∃ u x w, rs = u ++ x :: w ∧ x.1 = .operation ∧ Act.restored ∉ kinds u

def OperationsF (rs : List (Act × UInt64)) : Outcome → Prop
  | .failed => (facts rs).2 = some true ∧ Operated rs
  | .unknown => (facts rs).2 = none ∧ Operated rs
  | .met => (facts rs).2 = some false ∨ (¬Operated rs ∧ Act.restored ∈ kinds rs)
  | .pending => (facts rs).2 ≠ some false ∧ ¬Operated rs ∧ Act.restored ∉ kinds rs
  | .inconsistent => False

/-- No observed air carrier operation during zero capability. -/
def Operations (rs : List (Act × UInt64)) : Outcome → Prop := Finding rs (OperationsF rs)

def AvailableF (rs : List (Act × UInt64)) : Outcome → Prop
  | .met => (facts rs).2 = some false ∨ Act.restored ∈ kinds rs
  | .failed => (facts rs).2 = some true ∧ Act.restored ∉ kinds rs
  | .unknown => (facts rs).2 = none ∧ Act.restored ∉ kinds rs
  | _ => False

/-- The capability now: met when not at zero, failed at zero until a return to available
capability. -/
def Available (rs : List (Act × UInt64)) : Outcome → Prop := Finding rs (AvailableF rs)

def ClosedF (rs : List (Act × UInt64)) : Outcome → Prop
  | .met => Ever rs closureDone
  | .unknown => ¬Ever rs closureDone ∧ Ever rs closingUnknown
  | .pending => ¬Ever rs closureDone ∧ ¬Ever rs closingUnknown
  | _ => False

/-- A NOTAM of the change closing the airport, issued at any time. -/
def Closed (rs : List (Act × UInt64)) : Outcome → Prop := Finding rs (ClosedF rs)

/-- The capability now over a stream: met when the capability of every change of the stream is
available, failed when that of some change is failed, inconsistent when none is failed and some
is inconsistent, and unknown when none is failed or inconsistent and some is unknown. -/
def Capability (es : List Event) : Outcome → Prop
  | .met => ∀ e ∈ es, Available (recordOf e.key es) .met
  | .failed => ∃ e ∈ es, Available (recordOf e.key es) .failed
  | .inconsistent => (∀ e ∈ es, ¬Available (recordOf e.key es) .failed) ∧
      ∃ e ∈ es, Available (recordOf e.key es) .inconsistent
  | .unknown => (∀ e ∈ es, ¬Available (recordOf e.key es) .failed ∧
      ¬Available (recordOf e.key es) .inconsistent) ∧ ∃ e ∈ es, Available (recordOf e.key es) .unknown
  | .pending => False

/-- A proposed air carrier operation under the coverage `coverage` of (a) through (d) and the
capability `available` now: met when both are met, failed when either is failed, inconsistent
when neither is failed and either is inconsistent, and unknown otherwise. -/
def Proposal (coverage available : Outcome → Prop) : Outcome → Prop
  | .met => coverage .met ∧ available .met
  | .failed => coverage .failed ∨ available .failed
  | .inconsistent => ¬coverage .failed ∧ ¬available .failed ∧
      (coverage .inconsistent ∨ available .inconsistent)
  | .unknown => ¬(coverage .met ∧ available .met) ∧ ¬coverage .failed ∧ ¬available .failed ∧
      ¬coverage .inconsistent ∧ ¬available .inconsistent
  | .pending => False

/-! ## Decision procedures -/

instance (rs : List (Act × UInt64)) : Decidable (Begins rs) :=
  match rs with
  | (.change .., _) :: _ => inferInstanceAs (Decidable (∀ x ∈ _, _))
  | (.carriers .., _) :: _ | (.notam .., _) :: _ | (.inspector .., _) :: _ | (.due, _) :: _
  | (.operation, _) :: _ | (.restored, _) :: _ | (.clock, _) :: _ => isFalse id
  | [] => isFalse id

instance (rs : List (Act × UInt64)) : Decidable (Broken rs) :=
  inferInstanceAs (Decidable (_ ∧ ¬(_ ∧ List.Pairwise _ _ ∧ ¬(_ ∧ _))))

instance (rs : List (Act × UInt64)) (p : Act → Bool) : Decidable (Early rs p) :=
  inferInstanceAs (Decidable (∃ x ∈ _, _))

instance (rs : List (Act × UInt64)) (p : Act → Bool) : Decidable (Ever rs p) :=
  inferInstanceAs (Decidable (∃ x ∈ _, _))

instance (rs : List (Act × UInt64)) : Decidable (Passed rs) :=
  inferInstanceAs (Decidable (_ ∈ _))

instance (a : Option Bool) (done may passed : Prop) [Decidable done] [Decidable may]
    [Decidable passed] : (o : Outcome) → Decidable (Duty a done may passed o)
  | .met => inferInstanceAs (Decidable (_ ∨ _))
  | .failed => inferInstanceAs (Decidable (_ ∧ _))
  | .unknown => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => inferInstanceAs (Decidable (_ ∧ _))
  | .inconsistent => isFalse id

instance (rs : List (Act × UInt64)) (F : Outcome → Prop) [∀ o, Decidable (F o)] :
    (o : Outcome) → Decidable (Finding rs F o)
  | .inconsistent => inferInstanceAs (Decidable (Broken rs))
  | .met => inferInstanceAs (Decidable (_ ∧ _))
  | .failed => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => inferInstanceAs (Decidable (_ ∧ _))
  | .unknown => inferInstanceAs (Decidable (_ ∧ _))

theorem operated_iff {rs : List (Act × UInt64)} :
    Operated rs ↔ ∃ s ∈ Demos.ATC.Issued.splits rs, s.2.1.1 = .operation ∧
      Act.restored ∉ kinds s.1 := by
  constructor
  · rintro ⟨u, x, w, eq, op, nr⟩
    exact ⟨(u, x, w), Demos.ATC.Issued.mem_splits.mpr eq, op, nr⟩
  · rintro ⟨⟨u, x, w⟩, m, op, nr⟩
    exact ⟨u, x, w, Demos.ATC.Issued.mem_splits.mp m, op, nr⟩

instance (rs : List (Act × UInt64)) : Decidable (Operated rs) :=
  decidable_of_iff _ operated_iff.symm

instance (rs : List (Act × UInt64)) : (o : Outcome) → Decidable (OperationsF rs o)
  | .failed => inferInstanceAs (Decidable (_ ∧ _))
  | .unknown => inferInstanceAs (Decidable (_ ∧ _))
  | .met => inferInstanceAs (Decidable (_ ∨ _))
  | .pending => inferInstanceAs (Decidable (_ ∧ _))
  | .inconsistent => isFalse id

instance (rs : List (Act × UInt64)) : (o : Outcome) → Decidable (AvailableF rs o)
  | .met => inferInstanceAs (Decidable (_ ∨ _))
  | .failed => inferInstanceAs (Decidable (_ ∧ _))
  | .unknown => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => isFalse id
  | .inconsistent => isFalse id

instance (rs : List (Act × UInt64)) : (o : Outcome) → Decidable (ClosedF rs o)
  | .met => inferInstanceAs (Decidable (Ever _ _))
  | .unknown => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => inferInstanceAs (Decidable (_ ∧ _))
  | .failed => isFalse id
  | .inconsistent => isFalse id

instance (rs : List (Act × UInt64)) (o : Outcome) : Decidable (Carriers rs o) :=
  inferInstanceAs (Decidable (Finding _ _ o))

instance (rs : List (Act × UInt64)) (o : Outcome) : Decidable (Content rs o) :=
  inferInstanceAs (Decidable (Finding _ _ o))

instance (rs : List (Act × UInt64)) (o : Outcome) : Decidable (Closure rs o) :=
  inferInstanceAs (Decidable (Finding _ _ o))

instance (rs : List (Act × UInt64)) (o : Outcome) : Decidable (Inspector rs o) :=
  inferInstanceAs (Decidable (Finding _ _ o))

instance (rs : List (Act × UInt64)) (o : Outcome) : Decidable (Operations rs o) :=
  inferInstanceAs (Decidable (Finding _ _ o))

instance (rs : List (Act × UInt64)) (o : Outcome) : Decidable (Available rs o) :=
  inferInstanceAs (Decidable (Finding _ _ o))

instance (rs : List (Act × UInt64)) (o : Outcome) : Decidable (Closed rs o) :=
  inferInstanceAs (Decidable (Finding _ _ o))

instance (es : List Event) : (o : Outcome) → Decidable (Capability es o)
  | .met => inferInstanceAs (Decidable (∀ e ∈ es, _))
  | .failed => inferInstanceAs (Decidable (∃ e ∈ es, _))
  | .inconsistent => inferInstanceAs (Decidable (_ ∧ _))
  | .unknown => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => isFalse id

instance (c a : Outcome → Prop) [∀ o, Decidable (c o)] [∀ o, Decidable (a o)] :
    (o : Outcome) → Decidable (Proposal c a o)
  | .met => inferInstanceAs (Decidable (_ ∧ _))
  | .failed => inferInstanceAs (Decidable (_ ∨ _))
  | .inconsistent => inferInstanceAs (Decidable (_ ∧ _))
  | .unknown => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => isFalse id

end Demos.ATC.Outage
