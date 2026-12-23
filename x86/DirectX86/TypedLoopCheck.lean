module

public import DirectX86.TypedPass

/-! A successful source execution supplies the iteration bound. Each
fragment restores a typed stack and gives an actual machine path. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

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
  steps : Passage m im off fn.numParams n body (fn.params ++ fn.locals)
    result (15*fn.numParams+body.length) [⟨[],[result]⟩] 0
    (localStart fn.numParams fn.locals.length) [] fn.body
  out : Matches steps.out [result]
  jumps : steps.check [15*fn.numParams+body.length] = true
  cover : covered steps.need (fn.body ++ Control.sites fn) = true
  stop : steps.last = 15*fn.numParams+body.length

variable (m : Module) (im : Native.Image)

def loopBody (i : Nat) (fn : Function) : Option (LoopBody m im i fn) := do
  let idx := m.imports.length+i
  let k := fn.numParams
  let ⟨off, here⟩ ← (im.entries[idx]?).attach
  let (n, body) := Dynamic.recover im.code im.entries idx k
  let r := k+fn.locals.length
  let text := Copy.window k body r
  let [t] ← pure fn.results | none
  let stop := 15*k+body.length
  let plan ← passages m im off k n body (fn.params ++ fn.locals) t stop
    fn.body (localStart k fn.locals.length) []
  if ok : fn.params.all scalar = true ∧ fn.locals.all scalar = true ∧ r ≤ n ∧
      Control.checkZero text k fn.locals.length ∧ fn.results = [t] ∧ plan.out.getD [t] = [t] ∧
      plan.check [stop] ∧ covered plan.need (fn.body ++ Control.sites fn) ∧
      plan.last = stop ∧ checkFlow im.code im.entries idx k n body r then
    return ⟨off, here, n, body, ok.2.2.2.2.2.2.2.2.2, ok.1, ok.2.1, ok.2.2.1,
      ok.2.2.2.1, t, ok.2.2.2.2.1, plan, matched ok.2.2.2.2.2.1, ok.2.2.2.2.2.2.1,
      ok.2.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2.2.1⟩
  else none

def loops (i : Nat) (fn : Function) : Bool :=
  (loopBody m im i fn).isSome &&
    dependencies m (rounds m (nodes m im) m.funcs.length) (fn.body ++ sites fn)

#print axioms loopBody
#print axioms loops

end LeanExe.X86.Native.Typed
