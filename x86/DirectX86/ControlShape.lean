module

public import DirectX86.ControlDepth
public import DirectX86.ControlExecution

/-! A caller of a potentially looping function needs to recover its live
operands from a terminating invocation. Preserve the exact source fuel
and the caller's entire stack suffix. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

def Safe (m : Module) (k height : Nat) (p : Program) (d : Depth) : Prop :=
  ∀ {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} {ws : Words},
    d.allows fuel → exec fuel m st (frame k 0 ws) p host ≠ .OutOfFuel →
    ∃ us, exec fuel m st (frame k 0 ws) p host = .Fallthrough st (frame k height us)

def Yields (m : Module) (idx k : Nat) (args : Words) (y : UInt64) (d : Depth := .unlimited) : Prop :=
  ∃ (α : Type) (host : HostEnv α) (st : Store α) (fuel : Nat),
    d.allows fuel ∧ run fuel m idx st (arguments k args).reverse host = .Success [.i64 y] st

def Returns (m : Module) (idx k : Nat) (d : Depth := .unlimited) : Prop :=
  ∀ {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} (args : Words) (rest : List Value),
    d.allows fuel → run fuel m idx st ((arguments k args).reverse ++ rest) host ≠ .OutOfFuel →
    ∃ y, Yields m idx k args y d ∧
      run fuel m idx st ((arguments k args).reverse ++ rest) host = .Success (.i64 y :: rest) st

variable {m : Module} {i k h idx : Nat} {fn : Function} {p q : Program}
    {args : Words} {y : UInt64} {d : Depth}

theorem Yields.agrees (h : Yields m idx k args y d) {z : UInt64}
    (word : WordResult m idx k args z) : y = z := by
  obtain ⟨α, host, st, fuel, _, success⟩ := h
  obtain ⟨extra, correct⟩ := word
  have eq := run_fuel_mono (show fuel ≤ fuel+extra+1 by omega)
    (show run fuel m idx st (arguments k args).reverse host ≠ .OutOfFuel by
      rw [success]; simp)
  rw [correct, success] at eq
  exact (Value.i64.inj (List.cons.inj (Result.Success.inj eq).1).1).symm

theorem Returns.total (lookup : m.funcs[i]? = some fn)
    (total : ∀ ws, ∃ z, WordResult m (m.imports.length+i) fn.numParams ws z) :
    Returns m (m.imports.length+i) fn.numParams d := by
  intro α host st fuel ws rest bound ends
  obtain ⟨z, extra, word⟩ := total ws
  have atFuel : run fuel m (m.imports.length+i) st
      ((arguments fn.numParams ws).reverse ++ rest) host = .Success (.i64 z :: rest) st := by
    rw [← run_fuel_mono (show fuel ≤ fuel+extra+1 by omega) ends]
    exact run_append_of_success (List.getElem?_eq_none (by omega))
      (f := fn) (by simpa using lookup) (by simp [arguments]) (word fuel st host) rest
  refine ⟨z, ⟨α, host, st, fuel, bound, ?_⟩, atFuel⟩
  have internal : m.imports[m.imports.length+i]? = none := List.getElem?_eq_none (by omega)
  have got : m.funcs[m.imports.length+i-m.imports.length]? = some fn := by simpa using lookup
  have bare : run fuel m (m.imports.length+i) st (arguments fn.numParams ws).reverse host ≠
      .OutOfFuel := by
    intro bad
    rw [run_def internal got] at bad atFuel
    have len : (arguments fn.numParams ws).reverse.length = fn.numParams := by simp [arguments]
    have take := List.take_left (l₁ := (arguments fn.numParams ws).reverse) (l₂ := rest)
    have only := List.take_length (l := (arguments fn.numParams ws).reverse)
    rw [len] at take only
    unfold inputs at bad atFuel
    rw [take] at atFuel
    rw [only] at bad
    generalize exec fuel m st (fn.toLocals (arguments fn.numParams ws).reverse.reverse) fn.body host = out at bad atFuel
    cases out <;> simp only [finish, reduceCtorEq] at bad atFuel
    case Break n _ _ => cases n <;> contradiction
    case ReturnCall j u xs => cases h : runTail fuel m j u xs host <;> rw [h] at bad atFuel <;> contradiction
  rw [← run_fuel_mono (show fuel ≤ fuel+extra+1 by omega) bare, word]

inductive Reply {α : Type} (k depth : Nat) (st : Store α) (us : Words) :
    Continuation α → Prop where
  | normal : Reply k depth st us (.Fallthrough st (frame k 1 us))
  | ret {older : List Value} : Reply k depth st us (.Return st (.i64 (us k) :: older))
  | branch {older : List Value} {i : Nat} (valid : i ≤ depth) :
      Reply k depth st us (.Break i st ⟨arguments k us, [], .i64 (us k) :: older⟩)

def Settles (m : Module) (k depth : Nat) (p : Program) (d : Depth) : Prop :=
  ∀ {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} {ws : Words},
    d.allows fuel → exec fuel m st (frame k 0 ws) p host ≠ .OutOfFuel →
    ∃ us, Reply k depth st us (exec fuel m st (frame k 0 ws) p host)

theorem Safe.settles {depth : Nat} (s : Safe m k 1 p d) : Settles m k depth p d := by
  intro α host st fuel ws bound ends
  obtain ⟨vs, eq⟩ := s bound ends
  rw [eq]
  exact ⟨vs, .normal⟩

theorem Settles.returns (safe : Settles m fn.numParams 0 fn.body d)
    (lookup : m.funcs[i]? = some fn) (locals : fn.locals = []) (results : fn.results = [.i64]) :
    Returns m (m.imports.length+i) fn.numParams d := by
  intro α host st fuel ws rest bound ends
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
  obtain ⟨us, done⟩ := safe bound ok
  refine ⟨us fn.numParams, ⟨α, host, st, fuel, bound, ?_⟩, ?_⟩
  · rw [run_def (List.getElem?_eq_none (by omega)) (f := fn) (by simpa using lookup)]
    have arg : inputs fn (arguments fn.numParams ws).reverse = frame fn.numParams 0 ws := by
      simpa only [List.append_nil] using input []
    rw [arg]
    generalize exec fuel m st (frame fn.numParams 0 ws) fn.body host = out at done ⊢
    cases done
    case' branch j h => cases h
    all_goals simp [finish, results, frame, Linear.values, arguments]
  · rw [body]
    generalize exec fuel m st (frame fn.numParams 0 ws) fn.body host = out at done ⊢
    cases done
    case' branch j h => cases h
    all_goals simp [finish, results, frame, Linear.values, arguments]

theorem Safe.returns (safe : Safe m fn.numParams 1 fn.body d)
    (lookup : m.funcs[i]? = some fn) (locals : fn.locals = []) (results : fn.results = [.i64]) :
    Returns m (m.imports.length+i) fn.numParams d :=
  Settles.returns safe.settles lookup locals results

theorem Safe.append (left : Safe m k 0 p d) (right : Safe m k h q d) :
    Safe m k h (p ++ q) d := by
  intro α host st fuel ws bound ends
  rw [exec_append] at ends ⊢
  have ok : exec fuel m st (frame k 0 ws) p host ≠ .OutOfFuel := by
    intro eq
    rw [eq] at ends
    exact ends rfl
  obtain ⟨us, eq⟩ := left bound ok
  rw [eq] at ends ⊢
  exact right (ws := us) bound ends

#print axioms Yields.agrees
#print axioms Returns.total
#print axioms Settles.returns
#print axioms Safe.returns
#print axioms Safe.append

end LeanExe.X86.Native.Control
