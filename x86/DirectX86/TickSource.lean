module

public import DirectX86.TickPath

@[expose] public section

namespace LeanExe.X86.Tick
open Wasm Wasm.SmallStep Execution

set_option maxRecDepth 20000

def init := Native.Object.Info.initial sample ()

def loopAt : Nat → Source Unit
  | 0 => ⟨⟨.running ⟨⟨[], [], []⟩, [repeatLoop], 0, [], [], []⟩,
           ⟨⟨#[⟨sample, host.env, #[]⟩], ⟨0⟩⟩, init⟩⟩, [frame]⟩
  | i+1 => path .loop i

def trace : Nat → List (Request Unit)
  | 0 => []
  | i+1 => emit i

theorem loop_events (n : Nat) : interval trace 0 (4*n+1) = (List.range n).map request := by
  rw [interval.cons, ← events]
  simp [interval, trace, List.range'_eq_map_range, List.flatMap_map, Nat.add_comm]

variable {im : Native.Image}

theorem recursive (cost : charge sample im 1 = 32) :
    beginCall sample im host.env 1 init [] (path .recur 0) ∧
    Diverges sample im (path .recur 0) (path .recur) emit := by
  refine ⟨⟨rfl, ?_⟩, rfl, advance .recur cost⟩
  rw [allocate, cost]
  rfl

theorem loop (cost : charge sample im 1 = 32) (entry : charge sample im 2 = 32) :
    beginCall sample im host.env 2 init [] (loopAt 0) ∧
    Diverges sample im (loopAt 0) loopAt trace := by
  refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
  · rw [allocate, entry]
    rfl
  rintro (_|i)
  · exact .step (k := .instruction repeatLoop) (stepChecked?_sound rfl)
  · exact advance .loop cost i

theorem loop_charge (i : Nat) : (loopAt i).charges.sum = 32 := by
  cases i with
  | zero => rfl
  | succ i => exact charges .loop i

theorem first (b : Nat) : FirstOver (path .recur) b (4*(b/32)) := by
  constructor
  · rw [charges, Mode.depth]
    omega
  · intro j before
    rw [charges, Mode.depth]
    omega

theorem rejected (cost : charge sample im 1 = 32) (b : Nat) :
    StoppedAt sample im b (32*(b/32)) (path .recur 0)
      ((List.range (b/32)).map request) (state (b/32)) := by
  have stop := (recursive cost).2.stoppedAt (first b).1 (Nat.mul_div_le b 32) (by
    intro j before
    rw [charges, Mode.depth]
    omega)
  rw [events] at stop
  have last (n : Nat) : (path .recur (4*n)).config.store.wasm = state n := by
    rw [path, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]
    rfl
  rwa [last] at stop

#print axioms loop_events
#print axioms loop
#print axioms rejected

end LeanExe.X86.Tick
