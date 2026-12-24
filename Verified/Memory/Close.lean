module

public import Verified.Memory.Inspect
public import LeanExe.Encoding.RoundTrip

@[expose] public section

namespace Verified.Memory

open Wasm LeanExe.Pipeline

/-- A new, single-export interface. No memory, data, imports, globals, or
runtime functions. Only the function's declared type index changes. -/
def singleton (name : String) (f : Wasm.Function) : Module :=
  let ty : FuncType := { params := f.params, results := f.results }
  { funcs := [{ f with typeIdx := some 0 }]
    types := [ty]
    gcTypes := [{ comp := .func ty }]
    exports := [{ name, funcIdx := 0 }] }

/-- Build-time evidence about the original entry, including its entire body. -/
structure Leaf (m : Module) (index : Nat) where
  fn : Wasm.Function
  imports : m.imports = []
  atIndex : m.funcs[index]? = some fn
  portable : Portable fn.body

def leaf (m : Module) (index : Nat) : Except String (Leaf m index) :=
  if hi : m.imports = [] then
    match hf : m.funcs[index]? with
    | none => .error "missing function"
    | some f =>
      match inspect f.body with
      | none => .error "expected a closed integer function without calls or memory access"
      | some h => .ok ⟨f, hi, hf, h.down⟩
  else .error "expected a pure module before relocation"

/-- Contract for the actual output file. The decoded module has no
linear memory, imports, runtime tables or global variables. -/
def ClosedFile {α β : Type} [Scalar α] [Scalar β] (bytes : ByteArray) (name : String)
    (aborts : Bool) (f : α → β) : Prop :=
  ∃ target, Wasm.Encoding.decode bytes = .ok target ∧
    target.exports = [{ name, funcIdx := 0 }] ∧ target.funcs.length = 1 ∧
    target.imports = [] ∧ target.globals = [] ∧ target.memory = none ∧
    target.extraMemories = [] ∧ target.tables = [] ∧
    ImplementsPureA aborts target 0 f

namespace Leaf

variable {m : Module} {index : Nat} (p : Leaf m index) (name : String)

def output : Module := singleton name p.fn

/-- Equality at every fuel. No assumption about the original allocator,
memory size, host, argument values or store validity is needed. -/
theorem run_eq (fuel : Nat) (host : HostEnv Unit) (st : Store Unit) (args : List Value) :
    run fuel m index st args host = run fuel (p.output name) 0 st args host := by
  have hi : (p.output name).imports = [] := rfl
  have hf : (p.output name).funcs[0]? = some { p.fn with typeIdx := some 0 } := rfl
  simp only [run, p.imports, hi, List.getElem?_nil, List.length_nil, Nat.sub_zero,
    p.atIndex, hf, Wasm.Function.toLocals, Wasm.Function.numParams]
  rw [p.portable.same m (p.output name) fuel host st]
  let s := p.fn.toLocals (args.take p.fn.numParams).reverse
  have hSafe := p.portable.safe (p.output name) fuel host st s
  cases h : exec fuel (p.output name) st
      { params := (args.take p.fn.params.length).reverse, locals := p.fn.locals.map ValueType.zero }
      p.fn.body host with
  | Break label state after => cases label <;> rfl
  | ReturnCall entry state values =>
    simp only [s, Wasm.Function.toLocals, Wasm.Function.numParams, h, Continuation.noReturnCall, Bool.false_eq_true] at hSafe
  | _ => rfl

theorem runs {host : HostEnv Unit} {st : Store Unit} {args : List Value}
    {aborts : Bool} {post : Store Unit → List Value → Prop}
    (source : Runs aborts host m index st args post) :
    Runs aborts host (p.output name) 0 st args post := by
  obtain ⟨n, h⟩ := source
  refine ⟨n, fun fuel ge => ?_⟩
  rw [← p.run_eq name fuel host st args]
  exact h fuel ge

theorem implements {α β : Type} [Scalar α] [Scalar β] {aborts : Bool} {f : α → β}
    (source : ImplementsPureA aborts m index f) :
    ImplementsPureA aborts (p.output name) 0 f :=
  fun host st x => p.runs name (source host st x)

/-- Transfer to the exact file bytes, including the function's export name. -/
theorem encoded {α β : Type} [Scalar α] [Scalar β] {aborts : Bool} {f : α → β}
    (source : ImplementsPureA aborts m index f)
    (limit : p.fn.locals.length ≤ Wasm.Encoding.Decoder.maxLocals)
    {bytes : ByteArray} (ok : Wasm.Encoding.encode (p.output name) = .ok bytes) :
    ClosedFile bytes name aborts f := by
  refine ⟨p.output name, Wasm.Encoding.decode_encode _ _ ?_ ok,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, p.implements name source⟩
  simpa [output, singleton] using limit

end Leaf
end Verified.Memory
