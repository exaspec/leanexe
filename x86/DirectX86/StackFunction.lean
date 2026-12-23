module

public import DirectX86.StackExpr

/-! Lift a checked expression to a source invocation at an arbitrary
defined function index. The words after the parameters can be arbitrary. -/

@[expose] public section

namespace LeanExe.X86.Slot
open Wasm

def arguments (k : Nat) (ws : Words) : List Value :=
  (List.range k).map fun i => .i64 (ws i)

structure Signature (fn : Function) (k : Nat) (e : Expr) : Prop where
  params : fn.params = List.replicate k .i64
  locals : fn.locals = []
  results : fn.results = [.i64]
  body : fn.body = e.program

def callee (m : Module) (k n : Nat) (ws : Words) : Context :=
  ⟨m, ⟨0, 0, 0, 0, 0, 0, List.replicate k .i64, [.i64]⟩, 0, n, arguments k ws, []⟩

theorem incoming (m : Module) (k n : Nat) (ws : Words) :
    Expr.Locals (callee m k n ws) ws := by
  intro i ty
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp ty
  simp only [callee, List.length_replicate] at lt
  simp [callee, arguments, Wasm.Locals.get, lt]

def ImplementsFunction (m : Module) (idx n k steps : Nat) (code : List UInt8) (e : Expr) : Prop :=
  ∀ ws : Words, ∃ us, us k = e.eval ws ∧ (∀ i, i < k → us i = ws i) ∧
    Interval n ws us code steps ∧
    ∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
      Wasm.run (fuel+1) m idx st (arguments k ws).reverse env =
        .Success [.i64 (us k)] st

theorem Expr.function {m : Module} {fn : Function} {i k n : Nat} {e : Expr}
    (atFn : m.funcs[i]? = some fn) (sig : Signature fn k e)
    (ok : e.accepts fn.params n k = true) :
    ImplementsFunction m (m.imports.length + i) n k e.steps (e.bytes k) e := by
  intro ws
  rw [sig.params] at ok
  have pos : (callee m k n ws).f.locals.length + ([] : Native.Stack).length = k := by
    simp [callee]
  obtain ⟨_, _, wasm, us, value, keep, trace⟩ :=
    e.correct (callee m k n ws) ⟨[], [], ws⟩ k rfl pos (incoming _ _ _ _) ok
  refine ⟨us, value, keep, trace, fun fuel st env => ?_⟩
  have run : Wasm.exec (fuel+1) m st (fn.toLocals (arguments k ws)) fn.body env =
      .Fallthrough st ⟨arguments k ws, [], [.i64 (us k)]⟩ := by
    rw [sig.body, value]
    simpa only [Function.toLocals, sig.locals, List.map_nil, Point.source, callee] using wasm fuel st env
  have len : fn.numParams = (arguments k ws).reverse.length := by
    simp [Function.numParams, sig.params, arguments]
  have other : m.imports[m.imports.length + i]? = none :=
    List.getElem?_eq_none (by omega)
  simp only [Wasm.run, other, Nat.add_sub_cancel_left, atFn, len,
    List.take_length, List.reverse_reverse, run, sig.results, List.length_cons, List.length_nil,
    List.drop_length, List.append_nil, List.take_succ_cons, List.take_zero]

#print axioms Expr.function

end LeanExe.X86.Slot
