module

public import DirectX86.TypedCheck
public import DirectX86.TypedInit
public import DirectX86.ControlLinked

/-! A checked body computes one scalar value for every argument vector.
It can run with arbitrary scratch words and an arbitrary source suffix. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Native.Control

structure Body (fn : Function) (n : Nat) (body : List UInt8) where
  result : ValueType
  scalarParams : fn.params.all scalar = true
  scalarLocals : fn.locals.all scalar = true
  space : fn.numParams + fn.locals.length ≤ n
  zero : checkZero (Copy.window fn.numParams body (fn.numParams + fn.locals.length))
    fn.numParams fn.locals.length = true
  packed : Flat.Uniform fn.body
  results : fn.results = [result]
  floor : Nat
  depth : Nat
  valid : Span (Copy.window fn.numParams body (fn.numParams + fn.locals.length))
    (fn.params ++ fn.locals) n (localStart fn.numParams fn.locals.length)
    (15*fn.numParams+body.length) [] [result] fn.body floor depth

variable {m : Module} {fn : Function} {n i : Nat} {body : List UInt8}

def Source (m : Module) (i : Nat) (fn : Function) (args : Words) (v : Value)
    (depth : Nat := 0) : Prop :=
  ∀ {α : Type} (fuel : Nat) (st : Store α) (host : HostEnv α) (rest : List Value),
    run (fuel+depth+1) m (m.imports.length+i) st ((params fn.params args).reverse ++ rest) host =
      .Success (v :: rest) st

theorem Body.run (h : Body fn n body) (lookup : m.funcs[i]? = some fn)
    (args scratch : Words) :
    ∃ v, Encodes h.result (bits v) v ∧ Source m i fn args v h.depth ∧
      ∀ (X : Setting) (start : Nat) (bp : U64),
        Copy.BodyPath X start fn.numParams n bp (Copy.placed scratch args fn.numParams) body (bits v)
          (fn.numParams+fn.locals.length) := by
  let ws := Copy.placed scratch args fn.numParams
  let first := zeroLocals ws fn.numParams fn.locals.length
  obtain ⟨us, vs, ok, _, eval, path⟩ := h.valid (ws := first) .nil
  cases ok with
  | @cons _ _ v _ top tail =>
    cases tail
    have word : bits v = us (fn.numParams + fn.locals.length) := by
      simpa only [Function.numParams, List.length_append, List.length_nil, Nat.add_zero] using top.word
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [word]
      simpa only [Function.numParams, List.length_append, List.length_nil, Nat.add_zero] using top
    · intro α fuel st host rest
      rw [run_def (f := fn) (List.getElem?_eq_none (by omega)) (by simpa using lookup)]
      rw [← Flat.finish_out, ← h.packed]
      have input : Flat.pack (Control.inputs fn ((params fn.params args).reverse ++ rest)) =
          state (fn.params ++ fn.locals) first [] := by
        have length : (params fn.params args).reverse.length = fn.numParams := by
          simp [Function.numParams]
        rw [Control.inputs, ← length, List.take_left, List.reverse_reverse]
        simp only [Flat.pack, state, first, ws, Function.toLocals, Function.numParams,
          initial _ _ _ h.scalarLocals, params_placed]
      rw [input]
      have step := eval fuel m st host []
      rw [List.append_nil, exec] at step
      rw [step]
      have len : (params fn.params args).reverse.length = fn.numParams := by simp [Function.numParams]
      simp only [finish, state, h.results, List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, ← len, List.drop_left, List.cons_append, List.nil_append]
    · intro X start bp a z initial
      exact (Runs.join (Runs.zero (ws := ws) h.space h.zero) path initial).bind fun _ _ here => .done ⟨us, word.symm, here⟩

#print axioms Body.run

end LeanExe.X86.Native.Typed
