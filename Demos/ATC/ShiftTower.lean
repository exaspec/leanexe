module

public import Demos.ATC.ShiftReplay
public import Demos.ATC.Reserve

@[expose] public section

namespace Demos.ATC.Shift

open Ledger
open Composite (Operation)
open Issued (Binding)
open Wasm LeanExe.Pipeline

variable {α : Type}

abbrev PositionState := Tower.Host × List Tower.Command

def positionResult (b : Binding) (op : Operation) (s : PositionState) : Result :=
  match op with
  | .grant => if Reserve.grantedWord s.1 b = 1 then .met else .failed
  | .release => if Reserve.frees true s.1.recovered (Reserve.dutyWord s.1 b)
      then .met else .pending

def positionMonitor (read : Entry α → Option Reserve.Input) (b : Binding) (op : Operation) :
    Monitor (Entry α) Reserve.Input PositionState :=
  ⟨read, (Tower.Host.empty, []), Reserve.advance, positionResult b op⟩

def positionSpec (b : Binding) (op : Operation) (h : List Reserve.Input) : Result :=
  match op with
  | .grant => if Tower.Grant (Reserve.record h) b.visit then .met else .failed
  | .release => if Tower.Recovered (Reserve.record h) ∧ ¬ Tower.Obligated (Reserve.record h) b.visit
      then .met else .pending

theorem position_meaning (read : Entry α → Option Reserve.Input) (b : Binding) (op : Operation) :
    (positionMonitor read b op).Meaning (positionSpec b op) := by
  refine ⟨fun h s => s = Reserve.console h, rfl, ?_, ?_⟩
  · rintro h s x rfl
    exact (Reserve.console_concat h x).symm
  · rintro h s rfl
    obtain ⟨a, r⟩ := Reserve.tests_spec h b true
    simp [Reserve.admits] at a
    simp only [true_and] at r
    cases op
    · simp [positionMonitor, positionResult, positionSpec, a]
    · simp [positionMonitor, positionResult, positionSpec, r]

def positionRule (read : Entry α → Option Reserve.Input) (b : Binding) (op : Operation) : Rule α :=
  ⟨Reserve.Input, PositionState, positionMonitor read b op, positionSpec b op,
    position_meaning read b op⟩

/-- Every accepted proposal subject to the position rule has a favorable
answer in the tower history as well as a free shared runway. -/
theorem joint_grant (p : Policy α) (read : Entry α → Option Reserve.Input) (b : Binding)
    (included : positionRule read b .grant ∈ p.rules .grant b.key)
    (events : List (Event α)) (ext : List UInt64) (complete : Bool) (inv : Inventory)
    (yes : (step p (run p events) (.propose b.key ext complete inv)).2 = 2) :
    Tower.Grant (Reserve.record ((run p events).seen.filterMap read)) b.visit ∧
    ¬ Active p.bind (records (run p events)) (p.bind b.key).runway ∧
    ∀ j, (p.bind j).runway = (p.bind b.key).runway → ¬ Open (records (run p events)) j := by
  obtain ⟨-, -, met, free⟩ := (grant_iff p events b.key ext complete inv).mp yes
  have ok := met.1 _ included
  simp [positionRule, positionSpec] at ok
  exact ⟨ok, free⟩

theorem joint_release (p : Policy α) (read : Entry α → Option Reserve.Input) (b : Binding)
    (included : positionRule read b .release ∈ p.rules .release b.key)
    (events : List (Event α)) (inv : Inventory)
    (yes : (step p (run p events) (.reconcile b.key inv)).2 = 3) :
    let h := Reserve.record ((run p events).seen.filterMap read)
    Tower.Recovered h ∧ ¬ Tower.Obligated h b.visit ∧
      Outstanding (records (run p events)) b.key := by
  obtain ⟨held, met⟩ := (release_iff p events b.key inv).mp yes
  have ok := met.1 _ included
  simp [positionRule, positionSpec] at ok
  exact ⟨ok.1, ok.2, held⟩

theorem position_calls (env : HostEnv Unit) (store : Store Unit)
    (read : Entry α → Option Reserve.Input) (p : Policy α) (events : List (Event α)) :
    let h := (run p events).seen.filterMap read
    Reserve.ConsoleCalls Tower.compiled.module env store h ∧
    Tower.GrantsFollow (Reserve.record h) :=
  ⟨Reserve.console_calls env store _, Reserve.follows _⟩

end Demos.ATC.Shift
