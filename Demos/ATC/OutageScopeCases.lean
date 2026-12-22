module

public import Demos.ATC.OutageScopeProof

@[expose] public section

/-! The examples compare the two runs with the specification under each attribution.  Key 1
represents a partial reduction and key 2 a complete loss.  A movement during both changes
appears under both keys with the same identifier.  Times are in seconds. -/

namespace Demos.ATC.Outage.Scope.Cases

open Demos.ATC.Outage Demos.ATC.Outage.Words Demos.ATC.Outage.Scope
open Demos.ATC.Rescue (Outcome Outcome.code)

def yes : Option Bool := some true
def no : Option Bool := some false
def unk : Option Bool := none

def act (k : UInt64) (a : Act) (t : UInt64) : Observed := ⟨k, .act a, t⟩
def mv (k : UInt64) (m : Movement) (t : UInt64) : Observed := ⟨k, .movement m, t⟩

/-- Every attribution of the identifiers `ids`: each subset taken as air carrier operations. -/
def attributions : List Nat → List (Nat → Bool)
  | [] => [fun _ => false]
  | m :: ms => (attributions ms).flatMap fun α => [α, fun n => n == m || α n]

/-- The identifiers of the stream's uncertain movements, each once. -/
def idsOf (es : List Observed) : List Nat :=
  es.foldl (fun ms e => match e.entry with
    | .movement (.uncertain m) => if ms.contains m then ms else ms ++ [m]
    | _ => ms) []

def outcomes : List Outcome := [.met, .failed, .pending, .unknown, .inconsistent]

/-- The operations outcomes of the change `k` under each attribution of the stream. -/
def opsOf (k : UInt64) (es : List Observed) : List (List Outcome) :=
  (attributions (idsOf es)).map fun α =>
    outcomes.filter (decide <| Operations (recordOf k (project α es)) ·)

/-- The six other findings of the change `k` under the attribution `α`. -/
def sixOf (k : UInt64) (es : List Observed) (α : Nat → Bool) : List (List Outcome) :=
  let rs := recordOf k (project α es)
  [outcomes.filter (decide <| Carriers rs ·), outcomes.filter (decide <| Content rs ·),
    outcomes.filter (decide <| Closure rs ·), outcomes.filter (decide <| Inspector rs ·),
    outcomes.filter (decide <| Available rs ·), outcomes.filter (decide <| Closed rs ·)]

/-- The reported words of six findings and an operations finding. -/
def tuple (six : List Outcome) (ops : Outcome) : Seven :=
  match six with
  | [a, b, c, d, e, f] => (a.code, b.code, c.code, d.code, ops.code, e.code, f.code)
  | _ => (0, 0, 0, 0, 0, 0, 0)

/-- The host reports the six findings `six` and the operations finding `ops` for the change `k`
after the stream; the attributions give the operations outcomes `os`, one each, and the six
findings `six` each. -/
def Reports (k : UInt64) (es : List Observed) (six : List Outcome) (ops : Outcome)
    (os : List Outcome) : Prop :=
  scope k es = tuple six ops ∧ opsOf k es = os.map ([·]) ∧
    ∀ α ∈ attributions (idsOf es), sixOf k es α = six.map ([·])

instance (k : UInt64) (es : List Observed) (six : List Outcome) (ops : Outcome)
    (os : List Outcome) : Decidable (Reports k es six ops os) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The operations words of the lower and the upper history alone. -/
def sides (k : UInt64) (es : List Observed) : UInt64 × UInt64 :=
  ((outageWords k (lower es)).2.2.2.2.2.2.2.1, (outageWords k (upper es)).2.2.2.2.2.2.2.1)

/-- Zero capability with every immediate duty met. -/
def zero : List Observed :=
  [act 2 (.change yes yes) 1000, act 2 (.carriers yes yes yes) 1010, act 2 (.notam yes yes) 1020,
    act 2 (.inspector yes) 1030, act 2 .due 1300]

def met6 : List Outcome := [.met, .met, .met, .met, .failed, .met]

/-! ## One uncertain movement at zero -/

/-- An uncertain movement during zero capability: one attribution gives pending and the other
failed, so the host reports unknown.  A host that read the lower history alone would report
pending (3), and one that recorded the movement as an operation would report failed (2). -/
theorem uncertain_at_zero :
    Reports 2 (zero ++ [mv 2 (.uncertain 1) 3600]) met6 .unknown [.pending, .failed] ∧
      sides 2 (zero ++ [mv 2 (.uncertain 1) 3600]) = (3, 2) := by
  decide +kernel

/-- Without an uncertain movement, or with a movement known not to be an air carrier operation,
the operations finding at zero is pending, and the host reports pending (3), not met (1).  A
confirmed air carrier operation fails it. -/
theorem pending_not_met :
    Reports 2 zero met6 .pending [.pending] ∧
      Reports 2 (zero ++ [mv 2 .noncarrier 3600]) met6 .pending [.pending] ∧
      ¬Operations (recordOf 2 (lower (zero ++ [mv 2 .noncarrier 3600]))) .met ∧
      Reports 2 (zero ++ [mv 2 .carrier 3600]) met6 .failed [.failed] := by
  decide +kernel

/-- Two uncertain movements: the attribution that takes neither as an air carrier operation gives
pending, and the three others failed. -/
theorem two_movements :
    Reports 2 (zero ++ [mv 2 (.uncertain 1) 3600, mv 2 (.uncertain 2) 3700]) met6 .unknown
      [.pending, .failed, .failed, .failed] ∧
      sides 2 (zero ++ [mv 2 (.uncertain 1) 3600, mv 2 (.uncertain 2) 3700]) = (3, 2) := by
  decide +kernel

/-! ## Definitive findings -/

/-- A confirmed operation at zero fails the finding, and a later uncertain movement cannot change
it: every attribution gives failed.  The reading that any uncertain movement makes the finding
unknown gives 4. -/
theorem prior_failure :
    Reports 2 (zero ++ [mv 2 .carrier 3600, mv 2 (.uncertain 1) 3700]) met6 .failed
      [.failed, .failed] ∧
      sides 2 (zero ++ [mv 2 .carrier 3600, mv 2 (.uncertain 1) 3700]) = (2, 2) := by
  decide +kernel

/-- An uncertain movement after the return to available capability is no finding under any
attribution, and neither is a confirmed operation after it.  The reading that any uncertain
movement makes the finding unknown gives 4. -/
theorem after_restoration :
    Reports 2 (zero ++ [act 2 .restored 7200, mv 2 (.uncertain 1) 7300]) [.met, .met, .met, .met,
      .met, .met] .met [.met, .met] ∧
      sides 2 (zero ++ [act 2 .restored 7200, mv 2 (.uncertain 1) 7300]) = (1, 1) ∧
      Reports 2 (zero ++ [act 2 .restored 7200, mv 2 .carrier 7300, mv 2 (.uncertain 1) 7400])
        [.met, .met, .met, .met, .met, .met] .met [.met, .met] ∧
      sides 2 (zero ++ [act 2 .restored 7200, mv 2 .carrier 7300, mv 2 (.uncertain 1) 7400]) =
        (1, 1) := by
  decide +kernel

/-- A later decreasing time makes every attribution's record contradictory, so the host reports
inconsistent for the new assessment, while the assessment issued before it, unknown, stays in the
trace. -/
theorem later_contradiction :
    let es := zero ++ [mv 2 (.uncertain 1) 3600]
    Reports 2 es met6 .unknown [.pending, .failed] ∧ sides 2 es = (3, 2) ∧
      Reports 2 (es ++ [act 2 .clock 3500]) [.inconsistent, .inconsistent, .inconsistent,
        .inconsistent, .inconsistent, .inconsistent] .inconsistent
        [.inconsistent, .inconsistent] ∧ sides 2 (es ++ [act 2 .clock 3500]) = (5, 5) := by
  decide +kernel

/-- An unknown zero fact, with the notices missed: an uncertain movement gives pending or unknown,
so the host reports unknown from a disagreement, which only the lower-history reading misses; a
confirmed operation gives unknown under every attribution, a common unknown. -/
theorem zero_unknown :
    let pre := [act 2 (.change yes unk) 1000, act 2 .due 1300]
    Reports 2 (pre ++ [mv 2 (.uncertain 1) 1400]) [.failed, .failed, .unknown, .unknown, .unknown,
      .pending] .unknown [.pending, .unknown] ∧
      sides 2 (pre ++ [mv 2 (.uncertain 1) 1400]) = (3, 4) ∧
      Reports 2 (pre ++ [mv 2 .carrier 1400, mv 2 (.uncertain 1) 1500]) [.failed, .failed,
        .unknown, .unknown, .unknown, .pending] .unknown [.unknown, .unknown] ∧
      sides 2 (pre ++ [mv 2 .carrier 1400, mv 2 (.uncertain 1) 1500]) = (4, 4) := by
  decide +kernel

/-! ## Other changes -/

/-- A movement observed while the partial reduction and the zero change are recorded appears
under both keys with one identifier: the partial reduction's finding is met under every
attribution, and the zero change's is unknown.  Events of the partial reduction interleave with
those of the zero change and do not affect it. -/
theorem interleaved :
    let es := [act 1 (.change yes no) 100, act 1 (.carriers yes yes yes) 200,
      act 1 (.notam yes no) 300] ++ zero ++
      [act 1 .due 1400, mv 1 (.uncertain 1) 3600, mv 2 (.uncertain 1) 3600]
    Reports 1 es [.met, .met, .met, .met, .met, .pending] .met [.met, .met] ∧ sides 1 es = (1, 1) ∧
      Reports 2 es met6 .unknown [.pending, .failed] ∧ sides 2 es = (3, 2) := by
  decide +kernel

/-- Definitive findings of the zero change with the partial reduction's events in between: a
confirmed operation before the uncertain movement gives failed under every attribution, and a
return to capability before it gives met.  The reading that any uncertain movement makes the
finding unknown gives 4 for both. -/
theorem interleaved_definitive :
    let base := [act 1 (.change yes no) 100] ++ zero ++ [act 1 (.carriers yes yes yes) 1350]
    let failedFirst := base ++ [mv 1 .carrier 3600, mv 2 .carrier 3600, act 1 (.notam yes no) 3650,
      mv 1 (.uncertain 1) 3700, mv 2 (.uncertain 1) 3700]
    let restoredFirst := base ++ [act 2 .restored 7200, act 1 (.notam yes no) 7250,
      mv 1 (.uncertain 1) 7300, mv 2 (.uncertain 1) 7300]
    Reports 2 failedFirst met6 .failed [.failed, .failed] ∧ sides 2 failedFirst = (2, 2) ∧
      Reports 2 restoredFirst [.met, .met, .met, .met, .met, .met] .met [.met, .met] ∧
      sides 2 restoredFirst = (1, 1) := by
  decide +kernel

/-! ## The capability now and a proposed operation -/

open Demos.ATC.Rescue (Operation ready conditionsRun Change)
open Demos.ATC.Rescue.Words (capability)

def coverage (pre : List Change) (r l p : Option Nat) : UInt64 :=
  let w := (Change.operation r l p).words
  (capability (conditionsRun pre) w.1 w.2.1 w.2.2.1 w.2.2.2).2

/-- The permit word of a proposed operation with the lower history's capability word over the keys
`ks`, and the outcome `o` of `Proposal` under every attribution. -/
def Proposes (pre : List Change) (r l p : Option Nat) (ks : List UInt64) (es : List Observed)
    (o : Outcome) : Prop :=
  permit (coverage pre r l p) (capWord ks (lower es)) = o.code ∧
    ∀ α ∈ attributions (idsOf es), Proposal (Operation r l p (ready pre)) (Capability (project α es)) o

instance (pre : List Change) (r l p : Option Nat) (ks : List UInt64) (es : List Observed)
    (o : Outcome) : Decidable (Proposes pre r l p ks es o) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The capability now and the joint decision do not depend on the uncertain movement: at zero the
proposal fails under every attribution, and after the return to available capability it is
permitted under every attribution, while the operations finding is unknown: met if the movement
was not an air carrier operation and failed if it was. -/
theorem capability_unchanged :
    let es := zero ++ [mv 2 (.uncertain 1) 3600]
    Proposes [] (some 1) (some 1) (some 1) [2] es .failed ∧
      Proposes [] (some 1) (some 1) (some 1) [2] (es ++ [act 2 .restored 7200]) .met ∧
      Reports 2 (es ++ [act 2 .restored 7200]) [.met, .met, .met, .met, .met, .met] .unknown
        [.met, .failed] ∧ sides 2 (es ++ [act 2 .restored 7200]) = (1, 2) := by
  decide +kernel

end Demos.ATC.Outage.Scope.Cases
