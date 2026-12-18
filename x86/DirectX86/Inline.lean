module

public import DirectX86.Emit

@[expose] public section

/-! Inline a direct call when the callee is a straight-line word function.
Callees use the original call-free translator, so recursion and indirect
calls cannot enter this pass. -/

open Wasm X86 X86.Demo

namespace LeanExe.X86

variable {n k : Nat}

def Term.substitute (inputs : Fin k → Term n) : Term k → Term n
  | .param i => inputs i
  | .literal x => .literal x
  | .add a b => .add (a.substitute inputs) (b.substitute inputs)
  | .sub a b => .sub (a.substitute inputs) (b.substitute inputs)
  | .mul a b => .mul (a.substitute inputs) (b.substitute inputs)

theorem Term.eval_substitute (inputs : Fin k → Term n) (args : Fin n → UInt64) (t : Term k) :
    (t.substitute inputs).eval args = t.eval (fun i => (inputs i).eval args) := by
  induction t <;> simp [substitute, eval, *]

/-- Take the argument prefix, then put it in parameter order. -/
def callArgs (stack : List (Term n)) (h : k ≤ stack.length) (i : Fin k) : Term n :=
  stack[k - 1 - i.val]'(by omega)

def inlineCall (m : Module) (index : Nat) (stack : List (Term n)) : Option (List (Term n)) := do
  let f ← m.funcs[index]?
  if h : f.numParams ≤ stack.length then
    let t ← lower m index f.numParams
    return t.substitute (callArgs stack h) :: stack.drop f.numParams
  else none

def inlineStep (m : Module) (stack : List (Term n)) (i : Instruction) : Option (List (Term n)) :=
  match i with
  | .call index => inlineCall m index stack
  | _ => step stack i

def lowerCalls (m : Module) (index arity : Nat) : Option (Term arity) := do
  let f ← m.funcs[index]?
  if m.imports = [] ∧ f.params = List.replicate arity .i64 ∧ f.results = [.i64] then
    let [t] ← f.body.foldlM (inlineStep m) ([] : List (Term arity)) | none
    return t
  else none

def emitCalls (m : Module) (index : Nat) (args : Fin n → UInt64) : Option (List Byte) :=
  match lowerCalls m index n with
  | none => none
  | some t =>
    let bytes := executable (t.close args)
    if fits bytes.length then some bytes else none

end LeanExe.X86
