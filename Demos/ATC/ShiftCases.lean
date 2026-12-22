module

public import Demos.ATC.ShiftAuthority
public import Demos.ATC.ShiftRunway
public import Demos.ATC.ReopeningCases
public import Demos.ATC.ServiceProof

@[expose] public section

/-! Runway A at airport 1.  The arriving flight is 21, the departing flight 22,
the tug 23, and the inspector 25.  Ground and Local report separately.
The tower tracks the tug's crossing obligation.  The flight and work releases
depend on the two positions' findings for those movements. -/

namespace Demos.ATC.Shift.Cases

open Ledger Ledger.Words
open Issued (Binding)
open Composite (Operation Obligation)

inductive Signal where
  | command (c : Ordinary)
  | protection (areas : List UInt64)
  | closed (value : Bool)
  | runway (p : Reopening.Proposal)

def binding (k : UInt64) : Binding :=
  ⟨k, (bindE k).runway.1, (bindE k).runway.2, 1, k, if k == 23 || k == 25 then 1 else 2⟩

def tug (f : Issued.Fact) : Option Ordinary := some ⟨.move (binding 23) f, rfl⟩

def other : Entry Signal → Option Ordinary
  | .evidence (.localEvent (.command c) _) => some c
  | .record ⟨.observe 23 .issued, _⟩ => tug .issued
  | .record ⟨.observe 23 .entered, _⟩ => tug .entered
  | .record ⟨.observe 23 .clear, _⟩ => tug .clear
  | .record ⟨.observe 23 .report, _⟩ => tug .completionReport
  | _ => none

def assign : Assignment Signal := ⟨binding, fun _ => rfl, other⟩

def latest {ε : Type} (proj : Entry Signal → Option ε) (answer : Option ε → Result) :
    Monitor (Entry Signal) ε (Option ε) :=
  ⟨proj, none, fun _ x => some x, answer⟩

def lastRule {ε : Type} (proj : Entry Signal → Option ε) (answer : Option ε → Result) :
    Rule Signal :=
  ⟨ε, Option ε, latest proj answer, fun h => answer h.getLast?,
    funProof⟩
where
  funProof : (latest proj answer).Meaning (fun h => answer h.getLast?) :=
    ⟨fun h s => s = h.getLast?, rfl, fun h s ev _ => by simp [latest],
      fun h s eq => by rw [eq]; rfl⟩

def statusChange : Signal → Option Reopening.Proposal
  | .runway p => some p
  | _ => none

def configuration : Rule Signal :=
  lastRule (fun | .evidence (.localEvent (.closed c) _) => some c | _ => none)
    (fun | none => .unknown | some true => .failed | some false => .met)

def sectors : Entry Signal → Option (List UInt64)
  | .evidence (.localEvent (.protection areas) _) => some areas
  | _ => none

def response : Rule Signal :=
  lastRule sectors (fun
    | none => .unknown
    | some areas => if Service.checkAreas [4] areas = 1 then .met else .failed)

theorem response_iff (h : List (Entry Signal)) :
    response.check.eval h = .met ↔
      ∃ areas, (h.filterMap sectors).getLast? = some areas ∧ Service.DisjointAreas areas [4] := by
  rw [Composite.eval_meaning response.meaning]
  change (match (h.filterMap sectors).getLast? with
    | none => Result.unknown
    | some areas => if Service.checkAreas [4] areas = 1 then Result.met else Result.failed) = _ ↔ _
  cases eq : (h.filterMap sectors).getLast? <;> simp [Service.areas_exact]

def policy : Policy Signal :=
  ⟨bindE, fun op k => positionRule assign.read (binding k) op ::
    match op with | .grant => [configuration, Runway.rule statusChange, response] | .release => [],
    fun _ _ => []⟩

theorem controls : assign.Controls policy :=
  ⟨fun _ => rfl, fun _ _ => List.mem_cons_self⟩

def command (c : Tower.Command) (refresh : Refresh := .unchanged)
    (ok : Reserve.ordinary c = true := by rfl) : Event Signal :=
  .evidence (.localEvent (.command ⟨c, ok⟩) refresh)

def protect (areas : List UInt64) : Event Signal := .evidence (.localEvent (.protection areas) .all)

def proposal (kind : Reopening.Kind) (v : UInt64)
    (checks : Reopening.Findings Reopening.Finding := Reopening.Cases.met) : Event Signal :=
  .evidence (.localEvent (.runway (Reopening.Cases.change kind v checks)) .unchanged)

def close (c : Bool) : Event Signal := .evidence (.localEvent (.closed c) .all)

def key (k : UInt64) (op : Operation) (n : Nat) : Obligation UInt64 Nat := ⟨k, op, 1, n⟩

def reports (k : UInt64) (op : Operation) (n : Nat) : List (Event Signal) :=
  [1, 2].map fun s => .evidence (.report ⟨s, key k op n, .met⟩)

def ask (k : UInt64) (n : Nat) : Event Signal :=
  .propose k [] true ⟨[⟨key k .grant n, [1, 2]⟩], true⟩

def finish (k : UInt64) (n : Nat) : Event Signal :=
  .reconcile k ⟨[⟨key k .release n, [1, 2]⟩], true⟩

def reply (es : List (Event Signal)) (x : Event Signal) : UInt64 := (step policy (run policy es) x).2

def opened : List (Event Signal) :=
  [command (.service .restored) .all, command (.reconcile []), proposal .active 1,
    close false, protect []]

def arrival := opened ++ reports 21 .grant 3 ++ [ask 21 3, .observe 21 .issued, .observe 21 .occupied]
def beforeTug := arrival ++ reports 23 .grant 3
def afterArrival := beforeTug ++ [ask 23 3, .observe 21 .clear] ++ reports 21 .release 6 ++ [finish 21 6]

theorem between_flights :
    reply (opened ++ reports 21 .grant 3) (ask 21 3) = 2 ∧
    reply beforeTug (ask 23 3) ≠ 2 ∧
    reply afterArrival (ask 23 3) = 2 := by
  decide +kernel

def interrupted := afterArrival ++ [ask 23 3, .observe 23 .issued, .observe 23 .entered,
  .observe 23 .clear, command (.service .lost) .all, .observe 23 .report]

def incomplete := interrupted ++ [command (.service .restored) .all,
  command (.located (binding 23)), command (.responsible (binding 23) 1), command (.reconcile [])]

def recovered := incomplete ++ [command (.reconcile [binding 23])] ++ reports 23 .release 8
def accounted := recovered ++ [.observe 23 .clear, .observe 23 .report]

def omitted := incomplete ++ reports 23 .release 8 ++ [.observe 23 .clear, .observe 23 .report]

theorem interruption :
    (run policy interrupted).tables.owner runwayA = (1, 23) ∧
    (run policy incomplete).tables.slot 23 = 3 ∧
    reply omitted (finish 23 8) ≠ 3 ∧
    reply recovered (finish 23 8) ≠ 3 ∧
    reply accounted (finish 23 8) = 3 := by
  decide +kernel

def crew := accounted ++ [finish 23 8] ++ reports 25 .grant 5
def inspection := crew ++ [ask 25 5, .observe 25 .issued, .observe 25 .occupied,
  .notice runwayA .shift, proposal .closing 2, close true, .notice runwayA .closure]
def vacant := inspection ++ [.observe 25 .clear, .observe 25 .report] ++ reports 25 .release 9 ++ [finish 25 9]
def blocked := vacant ++ reports 22 .grant 6
def claimed (attempt : Event Signal) :=
  blocked ++ [ask 22 6, attempt, close false, .notice runwayA .reopening]
def reopened := claimed (proposal .reopening 3)
def available := reopened ++ reports 22 .grant 7

def reassess (attempt : Event Signal) :=
  reply (claimed attempt ++ reports 22 .grant 7) (ask 22 7)

theorem unsupported :
    reassess (proposal .active 3) ≠ 2 ∧
    reassess (proposal .reopening 2) ≠ 2 ∧
    reassess (proposal .reopening 3 { Reopening.Cases.met with authority := .failed }) ≠ 2 ∧
    reassess (proposal .reopening 3 { Reopening.Cases.met with factors := .unknown }) ≠ 2 ∧
    reassess (proposal .reopening 3) = 2 := by
  decide +kernel

theorem closure :
    reply crew (ask 25 5) = 2 ∧
    (run policy inspection).tables.owner runwayA = (1, 25) ∧
    (run policy inspection).tables.slot 25 = 3 ∧
    (run policy vacant).tables.owner runwayA = (0, 0) ∧
    reply blocked (ask 22 6) ≠ 2 ∧
    reply reopened (ask 22 6) ≠ 2 ∧
    reply available (ask 22 7) = 2 := by
  decide +kernel

def responding := available ++ [protect [4]] ++ reports 22 .grant 8
def restored := responding ++ [ask 22 8, protect []] ++ reports 22 .grant 9
def late := restored ++ [ask 22 9, .observe 25 .entered, .observe 25 .clear, .observe 25 .report]
def finalReports := late ++ reports 25 .release 13

theorem response_and_late_entry :
    reply responding (ask 22 8) ≠ 2 ∧
    reply restored (ask 22 9) = 2 ∧
    (run policy late).tables.slot 25 = 3 ∧
    reply late (finish 25 9) ≠ 3 ∧
    reply finalReports (finish 25 13) = 3 ∧
    (run policy (finalReports ++ [finish 25 13])).tables.owner runwayA = (1, 22) := by
  decide +kernel

def unconfirmed := opened ++ (reports 21 .grant 3).take 1

def conflict := opened ++ reports 21 .grant 3 ++
  [.evidence (.report ⟨3, key 21 .grant 3, .failed⟩)]

theorem reports_required :
    reply unconfirmed (ask 21 3) ≠ 2 ∧
    reply conflict (ask 21 3) ≠ 2 ∧
    reply (opened ++ reports 21 .grant 3) (ask 21 3) = 2 := by
  decide +kernel

theorem same_assignment (es : List (Event Signal)) (k : UInt64) :
    let s := run policy es
    ((Reserve.console (s.seen.filterMap assign.read)).1.slots (binding k)).granted = 1 ↔
      s.tables.owner (bindE k).runway = (1, k) :=
  owner_words assign policy controls es k

end Demos.ATC.Shift.Cases
