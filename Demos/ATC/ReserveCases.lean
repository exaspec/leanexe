module

public import Demos.ATC.Reserve

@[expose] public section

/-! Kernel examples of the reservation console.  Ground control, position 1, issues crossings of
runway 4L at point 8 of airport 1, and the tower, position 2, handles departures from runway 13
at point 2.  Each example decides the console's record, its words, and the tower
specification's predicates with `decide +kernel`.  `GrantsFollow` of each record is the theorem
`Demos.ATC.Reserve.follows`. -/

namespace Demos.ATC.Reserve.Cases

open Tower
open Issued (Binding)

def crossing : Binding := ⟨1, 1, 4, 8, 101, 1⟩
def other : Binding := ⟨7, 1, 4, 8, 107, 1⟩
def departure : Binding := ⟨5, 1, 13, 2, 105, 2⟩
def second : Binding := ⟨6, 1, 13, 2, 106, 2⟩
def announced : Binding := ⟨4, 1, 13, 2, 104, 2⟩

/-- An ordinary command as an input, with `rfl` as the proof that it is ordinary. -/
def cmd (c : Command) (o : ordinary c = true := by rfl) : Input := .command c o

/-- Service starts and a reconciliation with no relevant movement recovers the authority. -/
def opened : List Input := [cmd (.service .restored), cmd (.reconcile [])]

/-! A favorable reply withheld by the external test, and a later grant. -/

def withheld : List Input := opened ++ [.attempt departure false]

def later : List Input := withheld ++ [.attempt departure true]

/-- The tower's reply to the departure is favorable (granted word 1).  The external test refuses
the first attempt, which records the proposed grant alone: the record meets `GrantsFollow` and
fails `GrantsRecorded`, and no grant is held.  The second attempt passes and records the grant,
and the earlier passing proposal without its grant still fails `GrantsRecorded`.  The same attempt
passing at once gives a record that meets `GrantsRecorded`. -/
theorem withheld_then_granted :
    Grant (record opened) departure.visit ∧ grantedWord (console opened).1 departure = 1 ∧
    record withheld = record opened ++ [.request departure.visit] ∧
    ¬ GrantsRecorded (record withheld) ∧ ¬ ActiveGrant (record withheld) departure.visit ∧
    record later = record withheld ++ [.request departure.visit, .grant departure.visit] ∧
    ActiveGrant (record later) departure.visit ∧ ¬ GrantsRecorded (record later) ∧
    GrantsRecorded (record (opened ++ [.attempt departure true])) := by
  decide +kernel

/-! Different strips and a release of a different movement. -/

/-- A crossing of 4L, a second departure from 13, and a release of the second departure. -/
def strips : List Input :=
  later ++ [.attempt other true, .attempt second true, .release second true]

/-- With the departure's grant held on 13, a crossing of 4L is granted, a second departure from
13 is refused by the ledger's test, and a release of the second departure, which holds no grant,
leaves the departure's grant held. -/
theorem different_strips :
    ActiveGrant (record strips) departure.visit ∧ ActiveGrant (record strips) other.visit ∧
    ¬ ActiveGrant (record strips) second.visit ∧
    ¬ Grant (record (later ++ [.attempt other true])) second.visit ∧
    grantedWord (console (later ++ [.attempt other true])).1 second = 0 ∧
    record strips = record later ++ [.request other.visit, .grant other.visit,
      .request second.visit, .release second.visit] := by
  decide +kernel

/-! A duty open through a loss of service, and a fresh release on recovery. -/

/-- The granted departure is issued its takeoff clearance and enters 13, and tower service is
lost. -/
def lost : List Input :=
  later ++ [cmd (.move departure .issued), cmd (.move departure .entered), cmd (.service .lost)]

/-- Service is restored, and fresh evidence and a reconciliation recover the authority with the
departure's duty open. -/
def restored : List Input :=
  lost ++ [cmd (.service .restored), cmd (.located departure), cmd (.responsible departure 2),
    cmd (.reconcile [departure])]

/-- The departure is observed clear and reports completion. -/
def cleared : List Input :=
  restored ++ [cmd (.move departure .clear), cmd (.move departure .completionReport)]

/-- While tower service is lost, a release attempt fails, on the missing recovery and the open
duty, and leaves the record unchanged (`release_refused` states that the words stay as well), and
the duty stays open.  After the restoration and recovery the duty is still open, so a release
attempt fails again.  After the clear observation and the completion report, a fresh release
attempt releases the grant. -/
theorem loss_and_release :
    Obligated (record lost) departure.visit ∧ ¬ Recovered (record lost) ∧
    (console lost).1.recovered = 0 ∧ dutyWord (console lost).1 departure = 1 ∧
    record (lost ++ [.release departure true]) = record lost ∧
    Obligated (record restored) departure.visit ∧ Recovered (record restored) ∧
    ActiveGrant (record restored) departure.visit ∧
    record (restored ++ [.release departure true]) = record restored ∧
    ¬ Obligated (record cleared) departure.visit ∧ Recovered (record cleared) ∧
    dutyWord (console cleared).1 departure = 0 ∧
    record (cleared ++ [.release departure true]) = record cleared ++ [.release departure.visit] ∧
    ¬ ActiveGrant (record (cleared ++ [.release departure true])) departure.visit ∧
    record (cleared ++ [.release departure false]) = record cleared := by
  decide +kernel

/-- A grant attempt while tower service is lost records the proposed grant alone, with the
external test passing or refusing. -/
theorem lost_attempt :
    record (lost ++ [.attempt second true]) = record lost ++ [.request second.visit] ∧
    record (lost ++ [.attempt second false]) = record lost ++ [.request second.visit] := by
  decide +kernel

/-! Each condition of the release rule alone. -/

/-- A condition change after the departure's grant. -/
def changed : List Input := later ++ [cmd (.condition 1)]

/-- Fresh evidence of the departure and a reconciliation that lists it. -/
def reconciledAgain : List Input :=
  changed ++ [cmd (.located departure), cmd (.responsible departure 2),
    cmd (.reconcile [departure])]

/-- The condition change withdraws the recovered authority.  The departure has no open duty, so
the release attempt fails on the recovery alone.  After fresh evidence and a reconciliation the
release is recorded. -/
theorem recovery_alone :
    ¬ Recovered (record changed) ∧ ¬ Obligated (record changed) departure.visit ∧
    record (changed ++ [.release departure true]) = record changed ∧
    Recovered (record reconciledAgain) ∧
    record (reconciledAgain ++ [.release departure true]) =
      record reconciledAgain ++ [.release departure.visit] := by
  decide +kernel

/-- The tower issues the second departure, which opens its duty on 13. -/
def secondIssued : List Input := later ++ [cmd (.move second .issued)]

/-- The tower issues the departure, which opens its own duty. -/
def departureIssued : List Input := later ++ [cmd (.move departure .issued)]

/-- An open duty of the second departure on 13 does not block the release of the departure,
whose own slot has no open duty: the test reads the movement's own slot, not the strip.
Conversely, with the departure's own duty open, a release attempt for the second departure, which
has no duty and no grant, is recorded and leaves the departure's grant held, while the
departure's own release attempt fails. -/
theorem own_slot :
    Occupied (record secondIssued) departure.visit.runway ∧
    ¬ Obligated (record secondIssued) departure.visit ∧
    record (secondIssued ++ [.release departure true]) =
      record secondIssued ++ [.release departure.visit] ∧
    Obligated (record departureIssued) departure.visit ∧
    record (departureIssued ++ [.release second true]) =
      record departureIssued ++ [.release second.visit] ∧
    ActiveGrant (record (departureIssued ++ [.release second true])) departure.visit ∧
    record (departureIssued ++ [.release departure true]) = record departureIssued := by
  decide +kernel

/-- After the departure's release, the second departure's open duty on 13 refuses an attempt of
the reported pilot on the exclusion test alone: the authority is recovered, the ledger holds no
grant on 13, and the external test passes. -/
theorem exclusion_alone :
    Recovered (record (secondIssued ++ [.release departure true])) ∧
    ¬ Held (record (secondIssued ++ [.release departure true])) announced.visit.runway ∧
    Occupied (record (secondIssued ++ [.release departure true])) announced.visit.runway ∧
    record (secondIssued ++ [.release departure true, .attempt announced true]) =
      record (secondIssued ++ [.release departure true]) ++ [.request announced.visit] := by
  decide +kernel

/-- A clear observation and a completion report while tower service is lost, then the
restoration, fresh evidence, and a reconciliation. -/
def clearWhileLost : List Input :=
  lost ++ [cmd (.move departure .clear), cmd (.move departure .completionReport),
    cmd (.service .restored), cmd (.located departure), cmd (.responsible departure 2),
    cmd (.reconcile [departure])]

/-- A fresh clear observation and completion report after the restoration. -/
def clearAfter : List Input :=
  clearWhileLost ++ [cmd (.move departure .clear), cmd (.move departure .completionReport)]

/-- The clear observation and the completion report while tower service is lost leave the duty
open, so after the restoration and the reconciliation the release attempt still fails.  The
fresh clear observation and completion report allow the release. -/
theorem fresh_evidence :
    Obligated (record clearWhileLost) departure.visit ∧ Recovered (record clearWhileLost) ∧
    record (clearWhileLost ++ [.release departure true]) = record clearWhileLost ∧
    ¬ Obligated (record clearAfter) departure.visit ∧
    record (clearAfter ++ [.release departure true]) =
      record clearAfter ++ [.release departure.visit] := by
  decide +kernel

/-! A reported pilot stays relevant across closures. -/

/-- A pilot reports on 13.  After a closure and a restoration the pilot is still relevant, so a
reconciliation that omits the pilot fails and an attempt is refused. -/
def reported : List Input :=
  opened ++ [cmd (.note announced .ctaf), cmd (.service .closed), cmd (.service .restored),
    cmd (.reconcile []), .attempt departure true]

theorem pilot_relevant :
    Relevant (record reported) announced.visit ∧ ¬ Recovered (record reported) ∧
    ¬ ActiveGrant (record reported) departure.visit := by
  decide +kernel


end Demos.ATC.Reserve.Cases
