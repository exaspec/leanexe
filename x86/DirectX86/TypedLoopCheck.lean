module

public import DirectX86.TypedChoice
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

def callFragment (off idx : Nat) (ts : List ValueType) :
    Option (Fragment m im entry arity n body ps off ts [.call idx]) := do
  let child ← directTarget m im idx
  let [t] ← pure child.fn.results | none
  let ds := ts.drop child.fn.numParams
  let slot := ps.length+ds.length
  let text := Copy.window arity body ps.length
  if ok : ts = child.fn.params.reverse ++ ds ∧ child.fn.results = [t] ∧
      slot+max child.fn.numParams 1 ≤ n ∧
      siteOK text (entry+38) off child.target slot (entry+exitAt arity body) then
    return ok.1.symm ▸ Fragment.call child ok.2.1 ok.2.2.1 ok.2.2.2
  else none

def Fragment.fork {m : Module} {im : Native.Image} {entry arity n off : Nat} {body : List UInt8}
    {ps ts : List ValueType} {p q : Program} (ra : Nat) (rs : List ValueType)
    (a : Fragment m im entry arity n body ps (off+16) ts p)
    (b : Fragment m im entry arity n body ps (a.last+5) ts q) :
    Option (Fragment m im entry arity n body ps off (.i32 :: ts) [.iff 0 ra p q [] rs]) :=
  let slot := ps.length+ts.length
  let text := Copy.window arity body ps.length
  if ok : ra = rs.length ∧ a.out = rs.reverse ++ ts ∧ b.out = a.out ∧
      ts.length ≤ a.floor ∧ ts.length ≤ b.floor ∧ slot < n ∧
      testOK text off slot (a.last+5) ∧ jmpOK text a.last b.last then
    let size : a.out.length = ra+ts.length := by simp [ok.1, ok.2.1]
    some (a.branch ra rs b ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.1 size ok.2.2.2.2.2.1
      ok.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2)
  else none

def foldFragment (step : (off : Nat) → (ts : List ValueType) → (op : Instruction) →
    Option (Fragment m im entry arity n body ps off ts [op])) :
    (p : Program) → (off : Nat) → (ts : List ValueType) →
    Option (Fragment m im entry arity n body ps off ts p)
  | [], off, ts => some (.ofPlan ⟨off, ts, ts.length, 0, Span.empty, Flat.empty⟩)
  | op :: p, off, ts => do
    let a ← step off ts op
    let b ← foldFragment step p a.last a.out
    return a.append b

def fragmentAt : Nat → (off : Nat) → (ts : List ValueType) →
    (op : Instruction) → Option (Fragment m im entry arity n body ps off ts [op])
  | _, off, ts, .call idx => callFragment m im entry arity n body ps off idx ts
  | d+1, off, .i32 :: ts, .iff 0 ra yes no [] rs => do
    let step := fragmentAt d
    let a ← foldFragment m im entry arity n body ps step yes (off+16) ts
    let b ← foldFragment m im entry arity n body ps step no (a.last+5) ts
    Fragment.fork ra rs a b
  | d+1, off, ts, .block 0 0 [.loop 0 0 p [] []] [] [] =>
    match whileParts p with
    | some ⟨g, u, eq⟩ => do
      let guardCode ← foldFragment m im entry arity n body ps (fragmentAt d) g off ts
      let update ← foldFragment m im entry arity n body ps (fragmentAt d) u (guardCode.last+21) ts
      let a ← guardCode.whileLoop update
      return eq.symm ▸ a
    | none => do
      let s ← foldFragment m im entry arity n body ps (fragmentAt d) [.loop 0 0 p [] []] off ts
      s.enclose false 0 []
  | d+1, off, ts, .block 0 ra p [] rs => do
    let s ← foldFragment m im entry arity n body ps (fragmentAt d) p off ts
    s.enclose false ra rs
  | d+1, off, ts, .loop 0 0 p [] [] =>
    match splitAgain p with
    | some ⟨q, eq⟩ => do
      let s ← foldFragment m im entry arity n body ps (fragmentAt d) q off ts
      let a ← s.repeatIf
      return eq.symm ▸ a
    | none => do
      let s ← foldFragment m im entry arity n body ps (fragmentAt d) p off ts
      s.enclose true 0 []
  | d+1, off, ts, .loop 0 ra p [] rs => do
    let s ← foldFragment m im entry arity n body ps (fragmentAt d) p off ts
    s.enclose true ra rs
  | _, off, ts, op => do
    let plan ← one (Copy.window arity body ps.length) ps n off op ts
    return .ofPlan plan

def fragments := foldFragment m im entry arity n body ps (fragmentAt m im entry arity n body ps 4096)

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
