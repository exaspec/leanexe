module

public import Demos.ATC.TowerProof

@[expose] public section

/-! Kernel tests of a part-time tower.  Each test decides the specification's predicate and the
checker's answer with the kernel.  Ground control issues crossings of runway 4L at taxiway H;
the tower position handles runway 13.  The tests cover a closure with open movements, traffic
reported and observed without tower service, restorations, reconciliations that fail and
succeed, invalidation of a recovered authority by a changed configuration, lost and restored
communications, contradictory evidence, an unreconciled sighting, control transfers, the grant
ledger, and a second closure with a reopened obligation. -/

namespace Demos.ATC.Tower.Cases

open Issued (Visit)

def airport : Id .airport := ⟨1⟩
def runway4L : Runway := ⟨airport, ⟨4⟩⟩
def runway13 : Runway := ⟨airport, ⟨13⟩⟩
def pointH : Point := ⟨runway4L, ⟨8⟩⟩
def pointB : Point := ⟨runway13, ⟨2⟩⟩

def ground : Position := ⟨1⟩
def tower : Position := ⟨2⟩

/-- A crossing of 4L at H that ground control issues and the aircraft enters. -/
def crossing : Visit Nat := ⟨1, ⟨pointH, ⟨101⟩, ground⟩⟩
/-- A crossing of 4L that ground control issues and then cancels. -/
def cancelled : Visit Nat := ⟨2, ⟨pointH, ⟨102⟩, ground⟩⟩
/-- An aircraft seen entering 4L while the tower is closed; the tower position is to take
responsibility for it. -/
def sighted : Visit Nat := ⟨3, ⟨pointH, ⟨103⟩, tower⟩⟩
/-- A pilot who reports on the CTAF for runway 13 while the tower is closed. -/
def announced : Visit Nat := ⟨4, ⟨pointB, ⟨104⟩, tower⟩⟩
/-- A departure from runway 13 that the tower proposes. -/
def departure : Visit Nat := ⟨5, ⟨pointB, ⟨105⟩, tower⟩⟩
/-- A second departure from runway 13. -/
def second : Visit Nat := ⟨6, ⟨pointB, ⟨106⟩, tower⟩⟩

abbrev History := List (Event Nat)

/-- The answer of the specification and of the checker. -/
abbrev Authority (h : History) (st : Status) : Prop := Holds h st ∧ (run h).authority = st

abbrev Duty (h : History) (v : Visit Nat) (b : Bool) : Prop :=
  (Obligated h v ↔ b = true) ∧ ((run h).slots v).duty.unresolved = b

abbrev Relevance (h : History) (v : Visit Nat) (b : Bool) : Prop :=
  (Relevant h v ↔ b = true) ∧ ((run h).slots v).relevant = b

abbrev Conflict (h : History) (v : Visit Nat) (b : Bool) : Prop :=
  (Conflicted h v ↔ b = true) ∧ ((run h).slots v).conflicted = b

abbrev Granted (h : History) (v : Visit Nat) (b : Bool) : Prop :=
  (Grant h v ↔ b = true) ∧ (run h).grant v = b

abbrev Ledger (h : History) (r : Runway) (b : Bool) : Prop :=
  (¬ Held h r ↔ b = true) ∧ (run h).unheld r = b

abbrev Free (h : History) (r : Runway) (b : Bool) : Prop :=
  (¬ Occupied h r ↔ b = true) ∧ (run h).free r = b

/-- Position evidence and responsibilities of the issuing positions for a list of movements. -/
def evidenceOf (m : List (Visit Nat)) : History :=
  m.map Event.located ++ m.map fun v => Event.responsible v v.movement.issuer

/-! A closure with open movements, and a restoration. -/

def opened : History := [.service .restored, .reconcile []]

theorem first_period :
    Authority [.service .restored] .pending ∧ Authority opened .recovered ∧
      Granted opened departure true := by
  decide +kernel

/-- Ground control issues the crossing, which the aircraft enters, and starts the second
crossing, which it then cancels.  The tower closes with both duties open. -/
def busy : History :=
  opened ++
  [.move ⟨crossing, .issued⟩, .move ⟨crossing, .entered⟩,
   .move ⟨cancelled, .issued⟩, .move ⟨cancelled, .cancel⟩, .move ⟨cancelled, .acknowledge⟩]

def closed : History := busy ++ [.service .closed]

/-- While the tower is closed, a pilot reports on the CTAF, another aircraft is seen entering
4L, and the crossing aircraft is seen leaving 4L.  Service is restored, and the crossing's
pilot renews contact. -/
def restored : History :=
  closed ++
  [.note announced .ctaf, .move ⟨sighted, .entered⟩, .move ⟨crossing, .clear⟩,
   .service .restored, .note crossing .contact]

/-- The closure, the observations without tower service, the restoration, and renewed contact
release nothing and recover no authority; the reported pilot is relevant without a duty. -/
theorem restoration :
    Authority closed .closed ∧ Duty closed crossing true ∧ Duty closed cancelled true ∧
      Authority restored .pending ∧ Duty restored crossing true ∧
      Duty restored cancelled true ∧ Duty restored sighted true ∧
      Duty restored announced false ∧ Relevance restored announced true ∧
      Granted restored departure false := by
  decide +kernel

def all : List (Visit Nat) := [crossing, cancelled, sighted, announced]

/-- Fresh position evidence, the issuing positions' responsibilities, and a complete list
recover the authority.  Grants on 13 resume, 4L stays excluded while its duties are open, and
the reported pilot stays relevant to every later reconciliation. -/
def requalified : History := restored ++ evidenceOf all ++ [.reconcile all]

theorem reconciliation :
    Authority requalified .recovered ∧ Granted requalified departure true ∧
      Granted requalified ⟨7, ⟨pointH, ⟨107⟩, ground⟩⟩ false ∧
      Relevance requalified announced true := by
  decide +kernel

/-- Position evidence and responsibilities of an earlier period do not count after a new one
starts: with the evidence of the recovered period and a closure and restoration after it, a
reconciliation fails, also with new responsibilities alone or new position evidence alone.  A
condition change invalidates both in the same way, and an observation or a report invalidates
the position evidence of its movement. -/
theorem earlier_evidence :
    Authority (requalified ++ [.service .closed, .service .restored, .reconcile all]) .pending ∧
      Authority (requalified ++ [.service .closed, .service .restored] ++
        (all.map fun v => .responsible v v.movement.issuer) ++ [.reconcile all]) .pending ∧
      Authority (requalified ++ [.service .closed, .service .restored] ++ all.map Event.located ++
        [.reconcile all]) .pending ∧
      Authority (requalified ++ [.condition 7] ++ all.map Event.located ++ [.reconcile all])
        .pending ∧
      Authority (requalified ++ [.move ⟨crossing, .clear⟩, .reconcile all]) .pending ∧
      Authority (requalified ++ [.note announced .ctaf, .reconcile all]) .pending := by
  decide +kernel

/-! Question 1: recovered authority requires current evidence. -/

/-- A changed configuration after the recovery withholds the authority.  A reconciliation on
the old evidence fails; fresh evidence and a reconciliation recover it. -/
theorem changed_configuration :
    Authority (requalified ++ [.condition 7]) .pending ∧
      Granted (requalified ++ [.condition 7]) departure false ∧
      Authority (requalified ++ [.condition 7, .reconcile all]) .pending ∧
      Authority (requalified ++ [.condition 7] ++ evidenceOf all ++ [.reconcile all])
        .recovered := by
  decide +kernel

/-- Lost and restored communications are condition changes.  Renewed radio contact after the
restoration gives no responsibility; fresh evidence and a reconciliation recover the
authority. -/
theorem restored_communications :
    Authority (requalified ++ [.condition 8, .condition 9, .note crossing .contact,
      .note announced .contact, .reconcile all]) .pending ∧
    Authority (requalified ++ [.condition 8, .condition 9, .note crossing .contact] ++
      evidenceOf all ++ [.reconcile all]) .recovered := by
  decide +kernel

/-- A sighting of a movement unknown to the reconciliation withholds the authority until a
reconciliation lists it; so does a report about a listed movement.  A tower instruction
for a new movement and the observations of that movement do not. -/
theorem unreconciled_sighting :
    Authority (requalified ++ [.note second .witness]) .pending ∧
      Authority (requalified ++ [.move ⟨second, .entered⟩]) .pending ∧
      Authority (requalified ++ [.located second]) .pending ∧
      Authority (requalified ++ [.responsible second tower]) .pending ∧
      Authority (requalified ++ [.note announced .ctaf]) .pending ∧
      Granted (requalified ++ [.note announced .ctaf]) departure false ∧
      Authority (requalified ++ [.move ⟨second, .issued⟩, .move ⟨second, .entered⟩])
        .recovered ∧
      Authority (requalified ++ [.note second .witness] ++ evidenceOf (all ++ [second]) ++
        [.reconcile (all ++ [second])]) .recovered := by
  decide +kernel

/-! Question 2: the grant ledger. -/

/-- A proposed grant that passes, recorded in the ledger, excludes a competing proposed grant on
the same physical runway although no duty is open there; its release ends the exclusion.  The
recording follows the host's input condition. -/
def granting : History :=
  requalified ++ [.request departure, .grant departure, .request second]

theorem ledger :
    GrantsRecorded granting ∧ Ledger granting runway13 false ∧
      Granted granting second false ∧ Holds granting .recovered ∧
      ¬ Occupied granting runway13 ∧
      (run granting).replies = [⟨.recovered, true, true⟩, ⟨.recovered, true, false⟩] ∧
      Granted (granting ++ [.release departure]) second true ∧
      Relevance granting departure true ∧
      Authority (granting ++ [.condition 7] ++ evidenceOf all ++ [.reconcile all]) .pending ∧
      Authority (granting ++ [.condition 7] ++ evidenceOf (all ++ [departure]) ++
        [.reconcile (all ++ [departure])]) .recovered ∧
      Ledger (granting ++ [.service .closed, .service .restored] ++
        evidenceOf (all ++ [departure]) ++ [.reconcile (all ++ [departure])]) runway13 false := by
  decide +kernel

/-- A proposed grant changes no status and opens no duty; an observed instruction opens a duty
and records no grant; a reported movement opens no duty. -/
theorem three_kinds :
    Authority (requalified ++ [.request second]) .recovered ∧
      Duty (requalified ++ [.request second]) second false ∧
      Duty (requalified ++ [.move ⟨second, .issued⟩]) second true ∧
      Ledger (requalified ++ [.move ⟨second, .issued⟩]) runway13 true ∧
      Duty (requalified ++ [.note second .ctaf]) second false := by
  decide +kernel

/-! Question 3: no movement is forgotten. -/

/-- A movement that an earlier reconciliation listed stays relevant: after a changed
configuration or a second closure, a reconciliation that omits the CTAF pilot fails. -/
theorem reported_stays :
    Authority (requalified ++ [.condition 7] ++ evidenceOf [crossing, cancelled, sighted] ++
      [.reconcile [crossing, cancelled, sighted]]) .pending ∧
    Authority (requalified ++ [.service .closed, .service .restored] ++
      evidenceOf [crossing, cancelled, sighted] ++ [.reconcile [crossing, cancelled, sighted]])
      .pending := by
  decide +kernel

/-- The earlier filter counted mentions only from the latest closure or loss. -/
def Ends : Event Nat → Prop
  | .service .closed => True
  | .service .lost => True
  | _ => False

instance (e : Event Nat) : Decidable (Ends e) := by
  cases e with
  | service s => cases s <;> unfold Ends <;> infer_instance
  | _ => unfold Ends; infer_instance

def OldMentioned (h : History) (v : Visit Nat) : Prop :=
  ∃ b e a, h = b ++ e :: a ∧ Names v e ∧ ∀ y ∈ a, ¬ Ends y

instance (h : History) (v : Visit Nat) : Decidable (OldMentioned h v) :=
  decidable_of_iff _ exists_split_iff.symm

/-- A pilot reports on the CTAF while the tower is closed, then service is lost after a short
restoration.  The earlier filter no longer counts the pilot, so a reconciliation that omits
the pilot would have recovered the authority; here the pilot stays relevant and that
reconciliation fails. -/
def twoEnds : History :=
  [.service .restored, .reconcile [], .service .closed, .note announced .ctaf,
   .service .restored, .service .lost, .service .restored, .reconcile []]

theorem earlier_filter :
    ¬ OldMentioned (twoEnds.dropLast) announced ∧ ¬ Obligated twoEnds.dropLast announced ∧
      Relevance twoEnds.dropLast announced true ∧ Authority twoEnds .pending ∧
      Authority (twoEnds ++ evidenceOf [announced] ++ [.reconcile [announced]]) .recovered := by
  decide +kernel

/-- A duty and the relevance of a movement survive any number of losses, closures, scans,
clear observations, and restorations. -/
theorem many_transitions :
    Duty (requalified ++ [.service .lost, .scan, .move ⟨sighted, .clear⟩, .service .restored,
      .service .closed, .scan, .service .restored, .service .lost, .service .restored])
      sighted true ∧
    Relevance (requalified ++ [.service .lost, .note second .ctaf, .service .restored,
      .service .closed, .scan, .service .restored]) second true := by
  decide +kernel

/-- Reconciling previously seen movements loses no new sighting, and a scan determines no
position. -/
theorem sighting_survives :
    Authority (requalified ++ [.condition 7, .scan, .reconcile all]) .pending ∧
    Relevance (requalified ++ [.note second .witness, .scan] ++ evidenceOf all ++
      [.reconcile all]) second true ∧
    Authority (requalified ++ [.note second .witness, .scan] ++ evidenceOf all ++
      [.reconcile all]) .pending := by
  decide +kernel

/-! Question 4: contradictions persist until resolved. -/

def contradicted : History := requalified ++ [.contradiction sighted]

/-- Contradictory evidence leaves the authority unknown.  A new period, a scan, another
declaration of service, a resolution alone, and evidence before the resolution do not settle
it; a resolution followed by fresh evidence on the record does. -/
theorem conflict :
    Authority contradicted .unknown ∧ Conflict contradicted sighted true ∧
      Conflict (contradicted ++ [.service .closed, .service .restored, .scan,
        .service .restored]) sighted true ∧
      Authority (contradicted ++ [.service .closed, .service .restored, .scan,
        .service .restored] ++ evidenceOf all ++ [.reconcile all]) .unknown ∧
      Conflict (contradicted ++ [.resolved sighted]) sighted true ∧
      Conflict (contradicted ++ [.located sighted, .responsible sighted tower,
        .resolved sighted]) sighted true ∧
      Conflict (contradicted ++ [.resolved sighted, .located sighted,
        .responsible sighted tower]) sighted false ∧
      Authority (contradicted ++ [.resolved sighted] ++ evidenceOf all ++ [.reconcile all])
        .recovered := by
  decide +kernel

/-! Question 5: the issuing position and control transfers. -/

/-- Ground control issued the crossing.  The tower acting for it without a control-transfer
decision contradicts the record; an effective transfer lets the tower take responsibility and
leaves the duty open; an uncertain decision withholds the authority until a later decision. -/
theorem control_transfer :
    Conflict (requalified ++ [.responsible crossing tower]) crossing true ∧
      Authority (requalified ++ [.responsible crossing tower]) .unknown ∧
      Authority (requalified ++ [.transfer crossing tower .effective, .located crossing,
        .responsible crossing tower, .reconcile all]) .recovered ∧
      Duty (requalified ++ [.transfer crossing tower .effective]) crossing true ∧
      Authority (requalified ++ [.transfer crossing tower .uncertain] ++ evidenceOf all ++
        [.reconcile all]) .unknown ∧
      Duty (requalified ++ [.transfer crossing tower .uncertain]) crossing true ∧
      Authority (requalified ++ [.transfer crossing tower .uncertain,
        .transfer crossing tower .declined] ++ evidenceOf all ++ [.reconcile all]) .recovered := by
  decide +kernel

/-- Behaviours that the other cases do not isolate: renewed contact gives no responsibility; an
effective transfer without the receiving position's responsibility recovers nothing; a duty with
no occupancy excludes its runway; a completion report while no tower operates releases nothing;
a loss of service gives the lost status and keeps duties; an uncertain decision alone makes the
status unknown. -/
theorem isolated :
    Authority [.service .restored, .note announced .contact, .located announced,
      .reconcile [announced]] .pending ∧
    Authority (requalified ++ [.transfer crossing tower .effective, .located crossing,
      .reconcile all]) .pending ∧
    Free [.service .restored, .move ⟨cancelled, .issued⟩, .located cancelled,
      .responsible cancelled ground, .reconcile [cancelled]] runway4L false ∧
    Authority [.service .restored, .move ⟨cancelled, .issued⟩, .located cancelled,
      .responsible cancelled ground, .reconcile [cancelled]] .recovered ∧
    Duty (opened ++ [.move ⟨crossing, .issued⟩, .move ⟨crossing, .entered⟩, .service .closed,
      .move ⟨crossing, .clear⟩, .move ⟨crossing, .completionReport⟩]) crossing true ∧
    Authority (requalified ++ [.service .lost]) .lost ∧
    Duty (requalified ++ [.service .lost]) crossing true ∧
    Authority (requalified ++ [.transfer announced ground .uncertain]) .unknown := by
  decide +kernel

/-! Resumption after a second closure. -/

/-- The crossing is released in the requalified period and issued again, which reopens its
duty.  The tower closes a second time and reopens; a reconciliation with fresh evidence of every
relevant movement recovers the authority, the reopened duty keeps 4L excluded, and 13 accepts
grants. -/
def reopened : History :=
  requalified ++
  [.move ⟨crossing, .clear⟩, .move ⟨crossing, .completionReport⟩,
   .move ⟨crossing, .issued⟩, .service .closed, .service .restored] ++
  evidenceOf all ++ [.reconcile all]

theorem second_closure :
    Duty (requalified ++ [.move ⟨crossing, .clear⟩, .move ⟨crossing, .completionReport⟩])
      crossing false ∧
    Duty reopened crossing true ∧ Authority reopened .recovered ∧
      Granted reopened departure true ∧ Granted reopened ⟨7, ⟨pointH, ⟨107⟩, ground⟩⟩ false := by
  decide +kernel

end Demos.ATC.Tower.Cases
