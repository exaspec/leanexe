module

public import DirectX86.TypedChain

/-! Recover mixed signatures at actual CALL instructions. The types,
stack position, PC and successor are checked before composition. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable (m : Module) (im : Native.Image) (entry arity n : Nat) (body : List UInt8)
    (ps : List ValueType)

def callAt (off idx : Nat) (ts : List ValueType) :
    Option (Chain m im entry arity n body ps off ts [.call idx]) := do
  let child ← directTarget m im idx
  let [t] ← pure child.fn.results | none
  let ds := ts.drop child.fn.numParams
  let slot := ps.length+ds.length
  let text := Copy.window arity body ps.length
  if ok : ts = child.fn.params.reverse ++ ds ∧ child.fn.results = [t] ∧
      slot+max child.fn.numParams 1 ≤ n ∧
      siteOK text (entry+38) off child.target slot (entry+exitAt arity body) then
    return ok.1.symm ▸ Chain.call child ok.2.1 ok.2.2.1 ok.2.2.2
  else none

def nextStep (off : Nat) (ts : List ValueType) :
    (op : Instruction) → Option (Chain m im entry arity n body ps off ts [op])
  | .call idx => callAt m im entry arity n body ps off idx ts
  | op => do
    let plan ← choose (Copy.window arity body ps.length) ps n 4096 off op ts
    return .pure plan

def compose : (p : Program) → (off : Nat) → (ts : List ValueType) →
    Option (Chain m im entry arity n body ps off ts p)
  | [], off, ts => some (.pure ⟨off, ts, ts.length, 0, Span.empty, Flat.empty⟩)
  | op :: p, off, ts => do
    let a ← nextStep m im entry arity n body ps off ts op
    let b ← compose p a.last a.out
    return a.append b

structure Composed (m : Module) (im : Native.Image) (i : Nat) (fn : Function) where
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
  steps : Chain m im off fn.numParams n body (fn.params ++ fn.locals)
    (localStart fn.numParams fn.locals.length) [] fn.body
  out : steps.out = [result]
  stop : steps.last = 15*fn.numParams+body.length

def recover (i : Nat) (fn : Function) : Option (Composed m im i fn) := do
  let idx := m.imports.length+i
  let k := fn.numParams
  let ⟨off, here⟩ ← (im.entries[idx]?).attach
  let (n, body) := Dynamic.recover im.code im.entries idx k
  let r := k+fn.locals.length
  let text := Copy.window k body r
  let plan ← compose m im off k n body (fn.params ++ fn.locals) fn.body
    (localStart k fn.locals.length) []
  let [t] ← pure plan.out | none
  if ok : fn.params.all scalar = true ∧ fn.locals.all scalar = true ∧ r ≤ n ∧
      Control.checkZero text k fn.locals.length ∧ fn.results = [t] ∧ plan.out = [t] ∧
      plan.last = 15*k+body.length ∧ checkFlow im.code im.entries idx k n body r then
    return ⟨off, here, n, body, ok.2.2.2.2.2.2.2, ok.1, ok.2.1, ok.2.2.1,
      ok.2.2.2.1, t, ok.2.2.2.2.1, plan, ok.2.2.2.2.2.1, ok.2.2.2.2.2.2.1⟩
  else none

#print axioms callAt
#print axioms recover

end LeanExe.X86.Native.Typed
