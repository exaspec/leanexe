module

public import DirectX86.ControlShape
public import DirectX86.ControlFlat

/-! Start a word function from its actual arguments and a zero-filled
local region. Keep the caller's live operand suffix across the invocation. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot

def zeroLocals (ws : Words) (k : Nat) : Nat → Words
  | 0 => ws
  | l+1 => put (zeroLocals ws k l) (k+l) 0

theorem initialized (ws : Words) (k l : Nat) :
    arguments (k+l) (zeroLocals ws k l) =
      arguments k ws ++ List.replicate l (.i64 0) := by
  induction l with
  | zero => simp [zeroLocals]
  | succ l ih =>
    rw [zeroLocals, ← Nat.add_assoc]
    have extend (n : Nat) (vs : Words) : arguments (n+1) vs = arguments n vs ++ [.i64 (vs n)] := by
      simp [arguments, List.range_succ]
    rw [extend, Linear.arguments_keep (Nat.le_refl _), ih,
      List.replicate_succ', List.append_assoc]
    simp [put]

variable {α : Type} {m : Module} {fn : Function} {i fuel : Nat} {d : Depth}
    {st : Store α} {host : HostEnv α}

theorem Flat.finish_out (args : List Value) (c : Continuation α) :
    finish m host fuel fn args (out c) = finish m host fuel fn args c := by
  cases c with
  | Break j => cases j <;> rfl
  | _ => rfl

theorem packed_run (lookup : m.funcs[i]? = some fn)
    (locals : fn.locals = List.replicate fn.locals.length .i64)
    (uniform : Flat.Uniform fn.body) (ws : Words) (tail : List Value) :
    run fuel m (m.imports.length+i) st ((arguments fn.numParams ws).reverse ++ tail) host =
    finish m host fuel fn ((arguments fn.numParams ws).reverse ++ tail)
      (exec fuel m st (frame (fn.numParams+fn.locals.length) 0
        (zeroLocals ws fn.numParams fn.locals.length)) fn.body host) := by
  have len : (arguments fn.numParams ws).reverse.length = fn.numParams := by simp [arguments]
  rw [run_def (List.getElem?_eq_none (by omega)) (f := fn) (by simpa using lookup),
    ← Flat.finish_out, ← uniform]
  have take := List.take_left (l₁ := (arguments fn.numParams ws).reverse) (l₂ := tail)
  rw [len] at take
  simp only [inputs, take, List.reverse_reverse, frame, Linear.values, initialized,
    Flat.pack, Function.toLocals]
  conv => lhs; rw [locals]
  simp [List.map_replicate, ValueType.zero]

theorem Settles.packed_returns
    (safe : Settles m (fn.numParams+fn.locals.length) 0 fn.body d)
    (lookup : m.funcs[i]? = some fn)
    (locals : fn.locals = List.replicate fn.locals.length .i64)
    (uniform : Flat.Uniform fn.body) (results : fn.results = [.i64]) :
    Returns m (m.imports.length+i) fn.numParams d := by
  intro α host st fuel ws rest bound ends
  let k := fn.numParams + fn.locals.length
  let start := zeroLocals ws fn.numParams fn.locals.length
  have body := packed_run (fuel := fuel) (host := host) (st := st) lookup locals uniform ws rest
  have ok : exec fuel m st (frame k 0 start) fn.body host ≠ .OutOfFuel := by
    intro eq
    rw [body, eq] at ends
    exact ends rfl
  obtain ⟨us, done⟩ := safe bound ok
  refine ⟨us k, ⟨α, host, st, fuel, bound, ?_⟩, ?_⟩
  · have h := packed_run (fuel := fuel) (host := host) (st := st) lookup locals uniform ws []
    simp only [List.append_nil] at h
    rw [h]
    generalize exec fuel m st (frame k 0 start) fn.body host = out at done ⊢
    cases done
    case' branch j h => cases h
    all_goals simp [finish, results, frame, Linear.values, arguments, k]
  · rw [body]
    generalize exec fuel m st (frame k 0 start) fn.body host = out at done ⊢
    cases done
    case' branch j h => cases h
    all_goals simp [finish, results, frame, Linear.values, arguments, k]

#print axioms initialized
#print axioms packed_run
#print axioms Settles.packed_returns

end LeanExe.X86.Native.Control
