module

public import DirectX86.TypedWhile
public import DirectX86.TypedGraph

/-! A successful source execution supplies the iteration bound. Each
fragment restores a typed stack and gives an actual machine path. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable (m : Module) (im : Native.Image) (entry arity n : Nat) (body : List UInt8)
    (ps : List ValueType)

def splitAgain (p : Program) : Option {q // p = q ++ [.br_if 0]} :=
  match eq : p.reverse with
  | .br_if 0 :: q => some ⟨q.reverse, by simpa using congrArg List.reverse eq⟩
  | _ => none

def fragmentAt (off : Nat) (ts : List ValueType) : (op : Instruction) →
    Option (Fragment m im entry arity n body ps off ts [op])
  | .block 0 0 [.loop 0 0 p [] []] [] [] =>
    match whileParts p with
    | some ⟨g, u, eq⟩ => do
      let guardCode ← compose m im entry arity n body ps g off ts
      let update ← compose m im entry arity n body ps u (guardCode.last+21) ts
      let a ← guardCode.fragment.whileLoop update.fragment
      return eq.symm ▸ a
    | none => do
      let s ← nextStep m im entry arity n body ps 4096 off ts (.block 0 0 [.loop 0 0 p [] []] [] [])
      return s.fragment
  | .loop 0 0 p [] [] =>
    match splitAgain p with
    | some ⟨q, eq⟩ => do
      let s ← compose m im entry arity n body ps q off ts
      let a ← s.fragment.repeatIf
      return eq.symm ▸ a
    | none => do
      let s ← nextStep m im entry arity n body ps 4096 off ts (.loop 0 0 p [] [])
      return s.fragment
  | op => do
    let s ← nextStep m im entry arity n body ps 4096 off ts op
    return s.fragment

def fragments : (p : Program) → (off : Nat) → (ts : List ValueType) →
    Option (Fragment m im entry arity n body ps off ts p)
  | [], off, ts => some (Chain.fragment (.pure ⟨off, ts, ts.length, 0, Span.empty, Flat.empty⟩))
  | op :: p, off, ts => do
    let a ← fragmentAt m im entry arity n body ps off ts op
    let b ← fragments p a.last a.out
    return a.append b

structure LoopBody (m : Module) (im : Native.Image) (i : Nat) (fn : Function) where
  off : Nat
  here : im.entries[m.imports.length+i]? = some off
  n : Nat
  body : List UInt8
  frame : checkFlow im.code im.entries (m.imports.length+i) fn.numParams n body
    (fn.numParams+fn.locals.length) = true
  scalarParams : fn.params.all scalar = true
  scalarLocals : fn.locals.all scalar = true
  space : fn.numParams+fn.locals.length ≤ n
  zero : checkZero (Copy.window fn.numParams body (fn.numParams+fn.locals.length))
    fn.numParams fn.locals.length = true
  result : ValueType
  results : fn.results = [result]
  steps : Fragment m im off fn.numParams n body (fn.params ++ fn.locals)
    (localStart fn.numParams fn.locals.length) [] fn.body
  out : steps.out = [result]
  cover : covered steps.need (fn.body ++ Control.sites fn) = true
  stop : steps.last = 15*fn.numParams+body.length

def loopBody (i : Nat) (fn : Function) : Option (LoopBody m im i fn) := do
  let idx := m.imports.length+i
  let k := fn.numParams
  let ⟨off, here⟩ ← (im.entries[idx]?).attach
  let (n, body) := Dynamic.recover im.code im.entries idx k
  let r := k+fn.locals.length
  let text := Copy.window k body r
  let plan ← fragments m im off k n body (fn.params ++ fn.locals) fn.body
    (localStart k fn.locals.length) []
  let [t] ← pure plan.out | none
  if ok : fn.params.all scalar = true ∧ fn.locals.all scalar = true ∧ r ≤ n ∧
      Control.checkZero text k fn.locals.length ∧ fn.results = [t] ∧ plan.out = [t] ∧
      covered plan.need (fn.body ++ Control.sites fn) ∧
      plan.last = 15*k+body.length ∧ checkFlow im.code im.entries idx k n body r then
    return ⟨off, here, n, body, ok.2.2.2.2.2.2.2.2, ok.1, ok.2.1, ok.2.2.1,
      ok.2.2.2.1, t, ok.2.2.2.2.1, plan, ok.2.2.2.2.2.1, ok.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2.1⟩
  else none

def loops (i : Nat) (fn : Function) : Bool :=
  (loopBody m im i fn).isSome &&
    dependencies m (rounds m (nodes m im) m.funcs.length) (fn.body ++ sites fn)

#print axioms fragmentAt
#print axioms loopBody
#print axioms loops

end LeanExe.X86.Native.Typed
