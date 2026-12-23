module

public import DirectX86.Defined
public import DirectX86.Within

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {k n : Nat} {st t : Store α}
    {args : List Value} {xs : List (Request α)} {out : ObservableOutcome} {c : Config α}

structure Record (α : Type) where
  result : ObservableOutcome
  store : Store α
  requests : List (Request α) := []
  calls : List StepKind := []

def changed (k : StepKind) (rest : List StepKind) :=
  match k with
  | .instruction (.call _) | .administrative .returnFromCall => k :: rest
  | _ => rest

def Record.prepend (c : Config α) (k : StepKind) (r : Record α) : Record α :=
  { r with requests := effects c k ++ r.requests, calls := changed k r.calls }

def replay : Nat → Config α → Option (Record α)
  | 0, _ => none
  | fuel + 1, c =>
    match c.expr with
    | .done vs => some { result := .done vs, store := c.store.wasm }
    | .trapped reason => some { result := .trapped reason, store := c.store.wasm }
    | .running _ =>
      match stepChecked? c with
      | .ok (some (kind, next)) => (replay fuel next).map (Record.prepend c kind)
      | _ => none

def peak (m : Module) (im : Native.Image) (stack : List Activation) : List StepKind → Nat
  | [] => (stack.map Activation.bytes).sum
  | k :: ks => max (stack.map Activation.bytes).sum (peak m im (live m im stack k) ks)

variable {stack : List Activation} {ks : List StepKind} {kind : StepKind}

theorem peak.initial : (stack.map Activation.bytes).sum ≤ peak m im stack ks := by
  cases ks with
  | nil => exact Nat.le_refl _
  | cons => exact Nat.le_max_left ..

theorem peak.step : peak m im (live m im stack kind) ks ≤ peak m im stack (changed kind ks) := by
  unfold changed
  split
  · exact Nat.le_max_right ..
  · exact Nat.le_max_right ..
  next noCall noPop =>
    have same : live m im stack kind = stack := by
      unfold live
      split
      · exact False.elim (noCall _ rfl)
      · exact False.elim (noPop rfl)
      · rfl
    rw [same]
    exact Nat.le_refl _

theorem replay.sound {r : Record α} (run : replay k c = some r)
    (bound : peak m im stack r.calls ≤ n) :
    ∃ last, Prefix m im n ⟨c, stack⟩ r.requests last ∧
      terminal last r.result ∧ last.config.store.wasm = r.store := by
  induction k generalizing c stack r with
  | zero => contradiction
  | succ k ih =>
    rw [replay] at run
    cases eq : c.expr <;> rw [eq] at run <;> dsimp only at run
    case done =>
      cases run
      exact ⟨_, .nil bound, eq, rfl⟩
    case trapped =>
      cases run
      exact ⟨_, .nil bound, eq, rfl⟩
    case running =>
      split at run
      · rename_i kind next step
        obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp run
        obtain ⟨last, path, ended, store⟩ :=
          ih rest (Nat.le_trans (peak.step (kind := kind)) bound)
        exact ⟨last, .cons (Nat.le_trans peak.initial bound)
          (.step (stepChecked?_sound step)) path, ended, store⟩
      · contradiction

#print axioms replay.sound

end LeanExe.X86.Execution
