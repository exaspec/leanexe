module

public import DirectX86.ControlParse
public import DirectX86.ControlExecution

/-! A caller of a potentially looping function needs to recover its live
operands from a terminating invocation. Preserve the exact source fuel
and the caller's entire stack suffix. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

def Safe (m : Module) (k height : Nat) (p : Program) : Prop :=
  ∀ {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} {ws : Words},
    exec fuel m st (frame k 0 ws) p host ≠ .OutOfFuel →
    ∃ us, exec fuel m st (frame k 0 ws) p host = .Fallthrough st (frame k height us)

def Yields (m : Module) (idx k : Nat) (args : Words) (y : UInt64) : Prop :=
  ∃ (α : Type) (host : HostEnv α) (st : Store α) (fuel : Nat),
    run (fuel+1) m idx st (arguments k args).reverse host = .Success [.i64 y] st

def Returns (m : Module) (idx k : Nat) : Prop :=
  ∀ {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} (args : Words) (rest : List Value),
    run fuel m idx st ((arguments k args).reverse ++ rest) host ≠ .OutOfFuel →
    ∃ y, Yields m idx k args y ∧
      run fuel m idx st ((arguments k args).reverse ++ rest) host = .Success (.i64 y :: rest) st

variable {m : Module} {i k h idx : Nat} {fn : Function} {p q : Program}
    {args : Words} {y : UInt64}

theorem Yields.agrees (h : Yields m idx k args y) {z : UInt64}
    (word : WordResult m idx k args z) : y = z := by
  obtain ⟨α, host, st, fuel, success⟩ := h
  obtain ⟨extra, correct⟩ := word
  have eq := run_fuel_mono (show fuel+1 ≤ fuel+extra+1 by omega)
    (show run (fuel+1) m idx st (arguments k args).reverse host ≠ .OutOfFuel by
      rw [success]; simp)
  rw [correct, success] at eq
  exact (Value.i64.inj (List.cons.inj (Result.Success.inj eq).1).1).symm

theorem Returns.total (lookup : m.funcs[i]? = some fn)
    (total : ∀ ws, ∃ z, WordResult m (m.imports.length+i) fn.numParams ws z) :
    Returns m (m.imports.length+i) fn.numParams := by
  intro α host st fuel ws rest ends
  obtain ⟨z, extra, word⟩ := total ws
  refine ⟨z, ⟨α, host, st, fuel+extra, word fuel st host⟩, ?_⟩
  rw [← run_fuel_mono (show fuel ≤ fuel+extra+1 by omega) ends]
  exact run_append_of_success (List.getElem?_eq_none (by omega))
    (f := fn) (by simpa using lookup) (by simp [arguments]) (word fuel st host) rest

theorem Safe.returns (safe : Safe m fn.numParams 1 fn.body)
    (lookup : m.funcs[i]? = some fn) (locals : fn.locals = []) (results : fn.results = [.i64]) :
    Returns m (m.imports.length+i) fn.numParams := by
  intro α host st fuel ws rest ends
  have len : (arguments fn.numParams ws).reverse.length = fn.numParams := by simp [arguments]
  have input (tail : List Value) : inputs fn ((arguments fn.numParams ws).reverse ++ tail) =
      frame fn.numParams 0 ws := by
    unfold inputs
    have take := List.take_left (l₁ := (arguments fn.numParams ws).reverse) (l₂ := tail)
    rw [len] at take
    rw [take, List.reverse_reverse]
    simp [Function.toLocals, locals, frame, Linear.values]
  have body := run_def (m := m) (idx := m.imports.length+i) (st := st) (host := host)
    (fuel := fuel) (List.getElem?_eq_none (by omega)) (f := fn) (by simpa using lookup)
    (vs := (arguments fn.numParams ws).reverse ++ rest)
  rw [input] at body
  have ok : exec fuel m st (frame fn.numParams 0 ws) fn.body host ≠ .OutOfFuel := by
    intro eq
    rw [body, eq] at ends
    exact ends rfl
  obtain ⟨us, done⟩ := safe ok
  refine ⟨us fn.numParams, ⟨α, host, st, fuel, ?_⟩, ?_⟩
  · rw [run_def (List.getElem?_eq_none (by omega)) (f := fn) (by simpa using lookup)]
    have arg : inputs fn (arguments fn.numParams ws).reverse = frame fn.numParams 0 ws := by
      simpa only [List.append_nil] using input []
    rw [arg, exec_fuel_mono (Nat.le_succ _) ok, done]
    simp [finish, results, frame, Linear.values, arguments]
  · rw [body, done]
    simp [finish, results, frame, Linear.values, arguments]

theorem Safe.append (left : Safe m k 0 p) (right : Safe m k h q) :
    Safe m k h (p ++ q) := by
  intro α host st fuel ws ends
  rw [exec_append] at ends ⊢
  have ok : exec fuel m st (frame k 0 ws) p host ≠ .OutOfFuel := by
    intro eq
    rw [eq] at ends
    exact ends rfl
  obtain ⟨us, eq⟩ := left ok
  rw [eq] at ends ⊢
  exact right (ws := us) ends

#print axioms Yields.agrees
#print axioms Returns.total
#print axioms Safe.returns
#print axioms Safe.append

end LeanExe.X86.Native.Control
