module

public import Demos.ATC.IssuedSpec

@[expose] public section

/-! Aircraft rescue and firefighting coverage under 14 CFR 139.319(a) through (d), (g)(3), and
(h)(1) and (2), for the certificate holder at present.  The model reviews coverage and response
evidence for research.  It issues no instruction, gives no operational advice, and is separate
from the models of movement authority.  Paragraphs 139.315 and 139.317 (the Index and the
equipment), 139.325, 139.339 (except as the notices below rely on it), 139.319(e) through (g)(2)
and (i) through (m), staffing, and the numerical period of air carrier operations under 139.5 lie
outside it.

Three records have separate inputs.

* The operational record of the airport (`Change`) holds the evidence of the conditions of (d)
  and queries for air carrier operations and emergencies.  Each condition's evidence in force is
  the latest recorded for it, unknown when none is (`status`).  An operation, during a period of
  air carrier operations that a separate check establishes, gives the Index required by (a) and
  (b) from the external tables, approved exceptions included, the Index group of the longest air
  carrier aircraft being operated, each from 1 to 5 (A to E) or unknown, and the Index provided,
  from 1 to 5, 0 for capability below Index A, or unknown.  It meets (a) through (d) when the
  provided Index is at least the required one, or when the operation is exclusively by aircraft
  shorter than the required group, the provided Index is at least that of the group of the longest
  aircraft operated, and every condition of (d) is established (`Covered`).  Each operation is
  judged on its own evidence, so an earlier reduction permits nothing later, and a longer aircraft
  raises the level at once.  An emergency gives
  whether it fell in a period of air carrier operations and whether the response had the required
  equipment and sufficient trained personnel (`Responded`, (h)(1)(i)).  The response times of
  (h)(2) do not apply to it, and outside a period of air carrier operations it is met, since
  (h)(1)(i) requires nothing there.  Unknown values make an outcome unknown unless every value that
  they may take gives the same outcome (`Over`).  The record's items carry no times: a later item
  about a condition records a change of that condition, such as a recall system repaired, so the
  operational record has no inconsistent outcome.
* Each loss of a required vehicle that prevents its performance under (g)(3) has a record of its
  own (`Lapse`), with exact times in seconds from a common epoch.  The response duty is met when
  the capability is restored, by replacement with at least equal capabilities, or when no
  replacement is immediately available and both the Regional Airports Division Manager and each
  air carrier using the airport are notified, before the boundary of immediate replacement or
  notice (`Response`).  The boundary is the earlier of the host's event that the time for
  immediate replacement or notice has passed and the close of the 48 hours, so no duty stays open
  past the window.  A record without that event asserts that the time has not passed, and the
  window only caps it.  Restoration within 48 hours counts at 48 hours exactly (`Restoration`).
  When the window closes without restoration, and the Administrator has not authorized otherwise,
  every later air carrier operation before restoration must be compatible with the Index of the
  remaining operative equipment (`Restriction`).  The window grants no authority: the response
  duty runs from the loss, (a) applies to every operation, and the restriction is a finding of its
  own.  Contradictory availability evidence anywhere in the record makes the response
  inconsistent, whatever its other evidence, and a record that does not begin with its only loss
  or whose times decrease makes all three findings inconsistent.
* A demonstration that the Administrator requested under (h)(1)(ii) has a record of alarms,
  arrivals at the prescribed point, beginnings of agent application, and clock observations, with
  vehicle identities (`Drill`).  From the alarm, at least one required vehicle reaches the point
  from its assigned post and begins application within 3 minutes, and every other within 4,
  both inclusive (`Demo`).  An alarm starts a new demonstration.  A vehicle's arrival does not
  carry over an alarm, and an application with no arrival of the same vehicle since the alarm makes
  the record inconsistent.

The host establishes, as explicit evidence: the applicability of each query, made for every air
carrier operation; the Index values from the external tables; the group of the longest aircraft of
the operation queried; the provided
Index, staffing, and equipment; the content of the Airport Certification Manual and the notices
of (d), as they apply to the reduction that the operation uses; each loss and its restoration; the
immediate availability of a replacement; the notices of (g)(3) in accordance with 139.339, the
notice to air carriers naming each carrier using the airport only when the host's list of them is
complete; the boundary of immediate replacement or notice; authorizations; the compatibility of
operations with the remaining equipment; the prescribed point, of the kind that (h)(2)(i) names;
the identities of the required vehicles; the completeness of the roster; and the actual times of
events.  Each record is complete up to its last event, so the absence of an event means it did
not occur, and its events are in the order of occurrence.  When the host's reports about a
condition of (d) conflict, it records the condition as unknown.

The host keeps the records apart.  Each loss has its own record, and a restoration in it is one
that restores that loss's capability: one replacement is not credited to two losses, and the
compatibility of an operation accounts for every loss in force.  Every air carrier operation goes
to every record of a loss in force.  The evidence of a replacement's availability goes into the
record before the boundary of immediate replacement or notice, since the response reads only the
events before the boundary.  The demonstration record holds one demonstration from each alarm, and
the host reads its verdict once the record covers 4 minutes after the alarm and before the next
alarm.  When the next alarm comes sooner, the host reads the verdict before sending it, and a
pending verdict then stands for an interrupted demonstration, which the host reports as
unknown.  A listed vehicle's key is the vehicle word of its own arrivals and applications.  When the
host cannot establish an event's time, its order, or completeness, it evaluates each possible
record separately and reports an outcome as unknown when they differ.  That evaluation lies
outside the proofs.  Unknown or contradictory evidence never establishes compliance. -/

namespace Demos.ATC.Rescue

inductive Outcome where
  | met | failed | pending | unknown | inconsistent
  deriving DecidableEq, Repr

/-- The outcome of a criterion over the cases that unknown evidence may take: met when every case
satisfies it, failed when none does, and unknown otherwise. -/
def Over {α : Type} (cases : List α) (P : α → Prop) : Outcome → Prop
  | .met => ∀ x ∈ cases, P x
  | .failed => ∀ x ∈ cases, ¬P x
  | .unknown => (∃ x ∈ cases, P x) ∧ ∃ x ∈ cases, ¬P x
  | .pending | .inconsistent => False

/-- Some split `u ++ x :: w` of `l` satisfies `P`. -/
def SomeSplit {α : Type} (l : List α) (P : List α → α → List α → Prop) : Prop :=
  ∃ u x w, l = u ++ x :: w ∧ P u x w

/-- The kinds of the events of a timed record. -/
def kinds {α : Type} (rs : List (α × UInt64)) : List α := rs.map (·.1)

/-- Each event's time is at least the time of every event before it. -/
def Ordered {α : Type} (rs : List (α × UInt64)) : Prop :=
  rs.Pairwise fun x y => x.2.toNat ≤ y.2.toNat

/-! ## Index provision, (a) through (d), and emergencies, (h)(1)(i) -/

inductive Evidence where
  | established | absent | unknown
  deriving DecidableEq, Repr

/-- The conditions of (d): the Airport Certification Manual includes the procedures for the
reduction and the persons with authority to implement it; it includes a system and procedures to
recall the full capability; the reduction is notified to air carriers by the appropriate directory
or NOTAM; and local air carriers are notified directly. -/
inductive Condition where
  | procedures | recall | published | informed
  deriving DecidableEq, Repr

/-- An item of the operational record. -/
inductive Change where
  | condition (c : Condition) (e : Evidence)
  | operation (required longest provided : Option Nat)
  | emergency (during equipment personnel : Option Bool)
  deriving DecidableEq, Repr

/-- The evidence in force for a condition after a record: the latest recorded, unknown when none
is. -/
def status (c : Condition) (rs : List Change) : Evidence :=
  ((rs.filterMap fun
    | .condition c' e => if c' = c then some e else none
    | _ => none).getLast?).getD .unknown

def conditions : List Condition := [.procedures, .recall, .published, .informed]

/-- The conditions of (d) after a record: true when all are established, false when one is
absent, and unknown otherwise. -/
def ready (rs : List Change) : Option Bool :=
  if conditions.all (fun c => status c rs == .established) then some true
  else if conditions.any (fun c => status c rs == .absent) then some false else none

/-- (a) through (d) for one operation: the provided Index `p` is at least the required Index `r`,
or the Index group `l` of the longest aircraft operated is below `r`, `p` is at least `l`, and the
conditions of (d) hold. -/
def Covered (r l p : Nat) (d : Bool) : Prop :=
  r ≤ p ∨ (l < r ∧ l ≤ p ∧ d = true)

/-- (h)(1)(i) for one emergency: outside a period of air carrier operations nothing is required,
and within one the response had the required equipment and sufficient trained personnel. -/
def Responded (during equipment personnel : Bool) : Prop :=
  during = false ∨ (equipment = true ∧ personnel = true)

/-- The values of an Index, every Index from 1 to 5 when unknown. -/
def indices : Option Nat → List Nat
  | none => [1, 2, 3, 4, 5]
  | some n => [n]

/-- The values of a provided Index, 0 standing for capability below Index A, every value when
unknown. -/
def provisions : Option Nat → List Nat
  | none => [0, 1, 2, 3, 4, 5]
  | some n => [n]

def truths : Option Bool → List Bool
  | none => [false, true]
  | some b => [b]

def Operation (r l p : Option Nat) (d : Option Bool) : Outcome → Prop :=
  Over ((indices r).flatMap fun r => (indices l).flatMap fun l =>
      (provisions p).flatMap fun p => (truths d).map fun d => (r, l, p, d))
    fun x => Covered x.1 x.2.1 x.2.2.1 x.2.2.2

def Emergency (during equipment personnel : Option Bool) : Outcome → Prop :=
  Over ((truths during).flatMap fun a => (truths equipment).flatMap fun b =>
      (truths personnel).map fun c => (a, b, c))
    fun x => Responded x.1 x.2.1 x.2.2

/-- The outcome of the conditions of (d) after a record. -/
def Ready (rs : List Change) : Outcome → Prop :=
  Over (truths (ready rs)) (· = true)

/-! ## Loss of a required vehicle, (g)(3) -/

/-- An event of the record of one loss.

* `lost`: a required vehicle became inoperative to the extent that it cannot perform as required.
* `restored`: the capability was restored, by repair or by replacement with equipment of at least
  equal capabilities.
* `available`, `unavailable`: replacement equipment was, or was not, immediately available.
* `regional`: the Regional Airports Division Manager was notified.
* `carriers each`: the air carriers using the airport were notified in accordance with 139.339,
  every one of them when `each`, and the host could not establish that every one was when not.
* `due`: the host's boundary that the time for immediate replacement or notice has passed.
* `authorized`: the Administrator authorized otherwise.
* `operation c`: an air carrier operation, compatible with the Index of the remaining operative
  equipment when `c` is true, incompatible when false, and of unknown compatibility when `none`.
* `clock`: an observation of the time. -/
inductive Lapse where
  | lost | restored | available | unavailable | regional | carriers (each : Bool) | due
  | authorized | operation (compatible : Option Bool) | clock
  deriving DecidableEq, Repr

/-- The 48 hours of (g)(3), in seconds. -/
def window : Nat := 172800

/-- The record begins with the loss and holds no other. -/
def Begins : List (Lapse × UInt64) → Prop
  | (x, _) :: rest => x = .lost ∧ .lost ∉ kinds rest
  | [] => False

/-- A record of a loss is broken when it is not empty and does not begin with its only loss, or
its times decrease. -/
def Broken (rs : List (Lapse × UInt64)) : Prop :=
  rs ≠ [] ∧ ¬(Begins rs ∧ Ordered rs)

/-- The record holds both availability and unavailability of a replacement. -/
def Contradicted (rs : List (Lapse × UInt64)) : Prop :=
  .available ∈ kinds rs ∧ .unavailable ∈ kinds rs

/-- The time of the loss. -/
def start (rs : List (Lapse × UInt64)) : UInt64 := (rs.head?.map (·.2)).getD 0

/-- A time more than 48 hours after the loss. -/
def Late (t0 t : UInt64) : Prop := t0.toNat + window < t.toNat

/-- The events before the boundary of immediate replacement or notice: before the first `due`
event and the first event more than 48 hours after the loss. -/
def beforeDue (rs : List (Lapse × UInt64)) : List (Lapse × UInt64) :=
  rs.takeWhile fun x => x.1 != .due && !decide ((start rs).toNat + window < x.2.toNat)

/-- The boundary has passed: a `due` event, or an event more than 48 hours after the loss. -/
def Passed (rs : List (Lapse × UInt64)) : Prop :=
  .due ∈ kinds rs ∨ ∃ x ∈ rs, Late (start rs) x.2

/-- The duty is answered: restored, or no replacement immediately available with both notices,
to each carrier. -/
def Answered (u : List (Lapse × UInt64)) : Prop :=
  .restored ∈ kinds u ∨
    (.unavailable ∈ kinds u ∧ .regional ∈ kinds u ∧ .carriers true ∈ kinds u)

/-- The duty may be answered: restored, or availability not shown, with the notice to the
Regional Airports Division Manager and a notice to carriers. -/
def MayAnswer (u : List (Lapse × UInt64)) : Prop :=
  .restored ∈ kinds u ∨
    (.available ∉ kinds u ∧ .regional ∈ kinds u ∧
      (.carriers true ∈ kinds u ∨ .carriers false ∈ kinds u))

/-- The response duty of (g)(3). -/
def Response (rs : List (Lapse × UInt64)) : Outcome → Prop
  | .inconsistent => Broken rs ∨ Contradicted rs
  | .met => ¬Broken rs ∧ ¬Contradicted rs ∧ Answered (beforeDue rs)
  | .failed => ¬Broken rs ∧ ¬Contradicted rs ∧ Passed rs ∧ ¬MayAnswer (beforeDue rs)
  | .unknown => ¬Broken rs ∧ ¬Contradicted rs ∧ Passed rs ∧ MayAnswer (beforeDue rs) ∧
      ¬Answered (beforeDue rs)
  | .pending => ¬Broken rs ∧ ¬Contradicted rs ∧ ¬Passed rs ∧ ¬Answered (beforeDue rs)

/-- A restoration at most 48 hours after the loss. -/
def RestoredIn (rs : List (Lapse × UInt64)) : Prop :=
  ∃ x ∈ rs, x.1 = .restored ∧ ¬Late (start rs) x.2

/-- An event more than 48 hours after the loss with no restoration before it: the window closed
without restoration. -/
def Closed (rs : List (Lapse × UInt64)) : Prop :=
  SomeSplit rs fun u x _ => .restored ∉ kinds u ∧ Late (start rs) x.2

/-- Restoration within 48 hours. -/
def Restoration (rs : List (Lapse × UInt64)) : Outcome → Prop
  | .inconsistent => Broken rs
  | .met => ¬Broken rs ∧ RestoredIn rs
  | .failed => ¬Broken rs ∧ Closed rs
  | .pending => ¬Broken rs ∧ ¬RestoredIn rs ∧ ¬Closed rs
  | .unknown => False

/-- An air carrier operation of compatibility `c` while the restriction applies: after the
window, with no restoration and no authorization before it. -/
def Violated (rs : List (Lapse × UInt64)) (c : Option Bool) : Prop :=
  SomeSplit rs fun u x _ => x.1 = .operation c ∧ Late (start rs) x.2 ∧
    .restored ∉ kinds u ∧ .authorized ∉ kinds u

/-- The restriction of (g)(3), separate from (a) through (c). -/
def Restriction (rs : List (Lapse × UInt64)) : Outcome → Prop
  | .inconsistent => Broken rs
  | .failed => ¬Broken rs ∧ Violated rs (some false)
  | .unknown => ¬Broken rs ∧ ¬Violated rs (some false) ∧ Violated rs none
  | .met => ¬Broken rs ∧ ¬Violated rs (some false) ∧ ¬Violated rs none ∧
      (.restored ∈ kinds rs ∨ .authorized ∈ kinds rs)
  | .pending => ¬Broken rs ∧ ¬Violated rs (some false) ∧ ¬Violated rs none ∧
      .restored ∉ kinds rs ∧ .authorized ∉ kinds rs

/-! ## Demonstrations, (h)(1)(ii) and (h)(2) -/

/-- An event of the record of demonstrations: an alarm, which starts a demonstration; a vehicle's
arrival at the prescribed point from its assigned post; the beginning of its application of
extinguishing agent; and an observation of the time.  A vehicle `none` is one that the caller
could not identify. -/
inductive Drill (ν : Type) where
  | alarm
  | arrive (v : Option ν)
  | apply (v : Option ν)
  | clock
  deriving DecidableEq, Repr

variable {ν : Type}

/-- The demonstration in progress: `prev` is the event before the last alarm, if any, `a` the
alarm's time, and `seg` the events after it. -/
def Current (rs : List (Drill ν × UInt64)) (prev : List (Drill ν × UInt64)) (a : UInt64)
    (seg : List (Drill ν × UInt64)) : Prop :=
  ∃ u, rs = u ++ (.alarm, a) :: seg ∧ .alarm ∉ kinds seg ∧ prev = u.getLast?.toList

/-- An arrival or application whose vehicle the caller could not identify, at most `d` seconds
after the alarm at `a`. -/
def Unidentified (seg : List (Drill ν × UInt64)) (a : UInt64) (d : Nat) : Prop :=
  ∃ x ∈ seg, (x.1 = .arrive none ∨ x.1 = .apply none) ∧ x.2.toNat ≤ a.toNat + d

/-- An application by `k` with no arrival of `k` before it. -/
def Unmatched (seg : List (Drill ν × UInt64)) (k : ν) : Prop :=
  SomeSplit seg fun u x _ => x.1 = .apply (some k) ∧ .arrive (some k) ∉ kinds u

/-- The first application by `k` after its first arrival has a time that satisfies `P`. -/
def Applies (seg : List (Drill ν × UInt64)) (k : ν) (P : UInt64 → Prop) : Prop :=
  SomeSplit seg fun u x rest => x.1 = .arrive (some k) ∧ .arrive (some k) ∉ kinds u ∧
    SomeSplit rest fun u' y _ => y.1 = .apply (some k) ∧ .apply (some k) ∉ kinds u' ∧ P y.2

/-- `k` reached the point and began application within `d` seconds of the alarm at `a`.  Its
arrival comes before its application, so its arrival time is at most the application time in an
ordered record. -/
def Within (seg : List (Drill ν × UInt64)) (a : UInt64) (k : ν) (d : Nat) : Prop :=
  Applies seg k fun t => t.toNat ≤ a.toNat + d

/-- The record extends more than `d` seconds past the alarm at `a`. -/
def Covers (seg : List (Drill ν × UInt64)) (a : UInt64) (d : Nat) : Prop :=
  ∃ x ∈ seg, a.toNat + d < x.2.toNat

/-- Known to miss `d`: not within `d`, the record extends past it, and no arrival or application
of an unidentified vehicle within `d` could be that of `k`. -/
def Missed (seg : List (Drill ν × UInt64)) (a : UInt64) (k : ν) (d : Nat) : Prop :=
  ¬Within seg a k d ∧ Covers seg a d ∧ ¬Unidentified seg a d

/-- An arrival or application of a listed or unidentified vehicle with no alarm before it. -/
def Stray (rs : List (Drill ν × UInt64)) (roster : List ν) : Prop :=
  ∃ x ∈ rs, x.1 = .arrive none ∨ x.1 = .apply none ∨
    ∃ k ∈ roster, x.1 = .arrive (some k) ∨ x.1 = .apply (some k)

/-- Contradictory evidence of the demonstration in progress: an arrival or application before any
alarm, decreasing times from the event before the alarm on, or an application of a listed
vehicle before its arrival. -/
def Conflict (rs : List (Drill ν × UInt64)) (roster : List ν) : Prop :=
  (.alarm ∉ kinds rs ∧ Stray rs roster) ∨
    ∃ prev a seg, Current rs prev a seg ∧
      (¬Ordered (prev ++ (.alarm, a) :: seg) ∨ ∃ k ∈ roster, Unmatched seg k)

/-- (h)(2) failed: a listed vehicle known to miss 4 minutes, or, with a complete roster, every
listed vehicle known to miss 3 minutes. -/
def Fails (rs : List (Drill ν × UInt64)) (roster : List ν) (complete : Bool) : Prop :=
  ∃ prev a seg, Current rs prev a seg ∧
    ((∃ k ∈ roster, Missed seg a k 240) ∨
      (complete = true ∧ ∀ k ∈ roster, Missed seg a k 180))

/-- (h)(2) met: a complete roster, one listed vehicle within 3 minutes, and every listed vehicle
within 4. -/
def Meets (rs : List (Drill ν × UInt64)) (roster : List ν) (complete : Bool) : Prop :=
  ∃ prev a seg, Current rs prev a seg ∧ complete = true ∧
    (∃ k ∈ roster, Within seg a k 180) ∧ ∀ k ∈ roster, Within seg a k 240

/-- The record extends more than 4 minutes past the alarm of the demonstration in progress. -/
def Elapsed (rs : List (Drill ν × UInt64)) : Prop :=
  ∃ prev a seg, Current rs prev a seg ∧ Covers seg a 240

/-- The outcome of the demonstration in progress for the roster of required vehicles that the
caller states, complete or not.  An empty roster gives unknown. -/
def Demo (rs : List (Drill ν × UInt64)) (roster : List ν) (complete : Bool) : Outcome → Prop
  | .unknown => roster = [] ∨
      (roster ≠ [] ∧ ¬Conflict rs roster ∧ ¬Fails rs roster complete ∧
        ¬Meets rs roster complete ∧ Elapsed rs)
  | .inconsistent => roster ≠ [] ∧ Conflict rs roster
  | .failed => roster ≠ [] ∧ ¬Conflict rs roster ∧ Fails rs roster complete
  | .met => roster ≠ [] ∧ ¬Conflict rs roster ∧ Meets rs roster complete
  | .pending => roster ≠ [] ∧ ¬Conflict rs roster ∧ ¬Fails rs roster complete ∧
      ¬Meets rs roster complete ∧ ¬Elapsed rs

/-! ## Decision procedures

These instances decide the criteria through the splits of each record, independently of the
checker, so that the kernel can evaluate them on test records. -/

theorem someSplit_iff {α : Type} {l : List α} {P : List α → α → List α → Prop} :
    SomeSplit l P ↔ ∃ s ∈ Issued.splits l, P s.1 s.2.1 s.2.2 := by
  constructor
  · rintro ⟨u, x, w, eq, h⟩
    exact ⟨(u, x, w), Issued.mem_splits.mpr eq, h⟩
  · rintro ⟨⟨u, x, w⟩, m, h⟩
    exact ⟨u, x, w, Issued.mem_splits.mp m, h⟩

instance {α : Type} (l : List α) (P : List α → α → List α → Prop)
    [∀ u x w, Decidable (P u x w)] : Decidable (SomeSplit l P) :=
  decidable_of_iff _ someSplit_iff.symm

instance {α : Type} (cases : List α) (P : α → Prop) [DecidablePred P] :
    (o : Outcome) → Decidable (Over cases P o)
  | .met => inferInstanceAs (Decidable (∀ x ∈ cases, P x))
  | .failed => inferInstanceAs (Decidable (∀ x ∈ cases, ¬P x))
  | .unknown => inferInstanceAs (Decidable ((∃ x ∈ cases, P x) ∧ ∃ x ∈ cases, ¬P x))
  | .pending => inferInstanceAs (Decidable False)
  | .inconsistent => inferInstanceAs (Decidable False)

instance {α : Type} (rs : List (α × UInt64)) : Decidable (Ordered rs) :=
  inferInstanceAs (Decidable (List.Pairwise _ rs))

instance (r l p : Nat) (d : Bool) : Decidable (Covered r l p d) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (a b c : Bool) : Decidable (Responded a b c) := inferInstanceAs (Decidable (_ ∨ _))

instance (r l p : Option Nat) (d : Option Bool) (o : Outcome) : Decidable (Operation r l p d o) :=
  inferInstanceAs (Decidable (Over _ _ o))

instance (a b c : Option Bool) (o : Outcome) : Decidable (Emergency a b c o) :=
  inferInstanceAs (Decidable (Over _ _ o))

instance (rs : List Change) (o : Outcome) : Decidable (Ready rs o) :=
  inferInstanceAs (Decidable (Over _ _ o))

instance (rs : List (Lapse × UInt64)) : Decidable (Begins rs) :=
  match rs with
  | (_, _) :: _ => inferInstanceAs (Decidable (_ ∧ _))
  | [] => inferInstanceAs (Decidable False)

instance (rs : List (Lapse × UInt64)) : Decidable (Broken rs) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (rs : List (Lapse × UInt64)) : Decidable (Contradicted rs) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (t0 t : UInt64) : Decidable (Late t0 t) := inferInstanceAs (Decidable (_ < _))

instance (u : List (Lapse × UInt64)) : Decidable (Answered u) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (u : List (Lapse × UInt64)) : Decidable (MayAnswer u) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (rs : List (Lapse × UInt64)) : Decidable (Passed rs) :=
  inferInstanceAs (Decidable (_ ∨ ∃ x ∈ rs, _))

instance (rs : List (Lapse × UInt64)) : (o : Outcome) → Decidable (Response rs o)
  | .inconsistent => inferInstanceAs (Decidable (_ ∨ _))
  | .met => inferInstanceAs (Decidable (_ ∧ _))
  | .failed => inferInstanceAs (Decidable (_ ∧ _))
  | .unknown => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => inferInstanceAs (Decidable (_ ∧ _))

instance (rs : List (Lapse × UInt64)) : Decidable (RestoredIn rs) :=
  inferInstanceAs (Decidable (∃ x ∈ rs, _))

instance (rs : List (Lapse × UInt64)) : Decidable (Closed rs) :=
  inferInstanceAs (Decidable (SomeSplit _ _))

instance (rs : List (Lapse × UInt64)) : (o : Outcome) → Decidable (Restoration rs o)
  | .inconsistent => inferInstanceAs (Decidable (Broken rs))
  | .met => inferInstanceAs (Decidable (_ ∧ _))
  | .failed => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => inferInstanceAs (Decidable (_ ∧ _))
  | .unknown => inferInstanceAs (Decidable False)

instance (rs : List (Lapse × UInt64)) (c : Option Bool) : Decidable (Violated rs c) :=
  inferInstanceAs (Decidable (SomeSplit _ _))

instance (rs : List (Lapse × UInt64)) : (o : Outcome) → Decidable (Restriction rs o)
  | .inconsistent => inferInstanceAs (Decidable (Broken rs))
  | .failed => inferInstanceAs (Decidable (_ ∧ _))
  | .unknown => inferInstanceAs (Decidable (_ ∧ _))
  | .met => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => inferInstanceAs (Decidable (_ ∧ _))

theorem current_iff {rs prev : List (Drill ν × UInt64)} {a : UInt64}
    {seg : List (Drill ν × UInt64)} :
    Current rs prev a seg ↔ ∃ s ∈ Issued.splits rs, s.2.1 = (.alarm, a) ∧ s.2.2 = seg ∧
      .alarm ∉ kinds seg ∧ prev = s.1.getLast?.toList := by
  constructor
  · rintro ⟨u, eq, na, rfl⟩
    exact ⟨(u, (.alarm, a), seg), Issued.mem_splits.mpr eq, rfl, rfl, na, rfl⟩
  · rintro ⟨⟨u, x, w⟩, m, rfl, rfl, na, rfl⟩
    exact ⟨u, Issued.mem_splits.mp m, na, rfl⟩

/-- Every demonstration in progress is one of the splits of the record at an alarm. -/
theorem exists_current_iff {rs : List (Drill ν × UInt64)}
    {P : List (Drill ν × UInt64) → UInt64 → List (Drill ν × UInt64) → Prop} :
    (∃ prev a seg, Current rs prev a seg ∧ P prev a seg) ↔
      ∃ s ∈ Issued.splits rs, s.2.1.1 = .alarm ∧ .alarm ∉ kinds s.2.2 ∧
        P s.1.getLast?.toList s.2.1.2 s.2.2 := by
  constructor
  · rintro ⟨prev, a, seg, ⟨u, eq, na, rfl⟩, h⟩
    exact ⟨(u, (.alarm, a), seg), Issued.mem_splits.mpr eq, rfl, na, h⟩
  · rintro ⟨⟨u, ⟨x, a⟩, w⟩, m, rfl, na, h⟩
    exact ⟨_, a, w, ⟨u, Issued.mem_splits.mp m, na, rfl⟩, h⟩

variable [DecidableEq ν]

instance (seg : List (Drill ν × UInt64)) (a : UInt64) (d : Nat) :
    Decidable (Unidentified seg a d) :=
  inferInstanceAs (Decidable (∃ x ∈ seg, _))

instance (seg : List (Drill ν × UInt64)) (k : ν) : Decidable (Unmatched seg k) :=
  inferInstanceAs (Decidable (SomeSplit _ _))

instance (seg : List (Drill ν × UInt64)) (k : ν) (P : UInt64 → Prop) [DecidablePred P] :
    Decidable (Applies seg k P) :=
  have _inner : ∀ rest : List (Drill ν × UInt64), Decidable (SomeSplit rest fun u' y _ =>
      y.1 = .apply (some k) ∧ .apply (some k) ∉ kinds u' ∧ P y.2) :=
    fun _ => inferInstance
  inferInstanceAs (Decidable (SomeSplit _ _))

instance (seg : List (Drill ν × UInt64)) (a : UInt64) (k : ν) (d : Nat) :
    Decidable (Within seg a k d) :=
  inferInstanceAs (Decidable (Applies _ _ _))

instance (seg : List (Drill ν × UInt64)) (a : UInt64) (d : Nat) : Decidable (Covers seg a d) :=
  inferInstanceAs (Decidable (∃ x ∈ seg, _))

instance (seg : List (Drill ν × UInt64)) (a : UInt64) (k : ν) (d : Nat) :
    Decidable (Missed seg a k d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (rs : List (Drill ν × UInt64)) (roster : List ν) : Decidable (Stray rs roster) :=
  inferInstanceAs (Decidable (∃ x ∈ rs, _))

instance (rs : List (Drill ν × UInt64)) (roster : List ν) : Decidable (Conflict rs roster) :=
  have : Decidable (∃ prev a seg, Current rs prev a seg ∧
      (¬Ordered (prev ++ (.alarm, a) :: seg) ∨ ∃ k ∈ roster, Unmatched seg k)) :=
    decidable_of_iff _ exists_current_iff.symm
  inferInstanceAs (Decidable (_ ∨ _))

instance (rs : List (Drill ν × UInt64)) (roster : List ν) (complete : Bool) :
    Decidable (Fails rs roster complete) :=
  decidable_of_iff _ exists_current_iff.symm

instance (rs : List (Drill ν × UInt64)) (roster : List ν) (complete : Bool) :
    Decidable (Meets rs roster complete) :=
  decidable_of_iff _ exists_current_iff.symm

instance (rs : List (Drill ν × UInt64)) : Decidable (Elapsed rs) :=
  decidable_of_iff _ exists_current_iff.symm

instance (rs : List (Drill ν × UInt64)) (roster : List ν) (complete : Bool) :
    (o : Outcome) → Decidable (Demo rs roster complete o)
  | .unknown => inferInstanceAs (Decidable (_ ∨ _))
  | .inconsistent => inferInstanceAs (Decidable (_ ∧ _))
  | .failed => inferInstanceAs (Decidable (_ ∧ _))
  | .met => inferInstanceAs (Decidable (_ ∧ _))
  | .pending => inferInstanceAs (Decidable (_ ∧ _))

end Demos.ATC.Rescue
