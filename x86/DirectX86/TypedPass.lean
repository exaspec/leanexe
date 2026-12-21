module

public import DirectX86.TypedBack
public import DirectX86.TypedGraph

/-! Recover the emitted intervals and check their native destinations after resolving the enclosing labels. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable (m : Module) (im : Native.Image) (entry arity n : Nat) (body : List UInt8)
    (ps : List ValueType)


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

theorem matched {out : Option (List ValueType)} {expected : List ValueType}
    (eq : out.getD expected = expected) : Matches out expected := by
  intro ds shape
  rw [shape] at eq
  exact eq

variable (t : ValueType) (stop : Nat)

def foldPass (step : (ls : List Mark) → (floor off : Nat) → (ts : List ValueType) →
    (op : Instruction) → Option (Passage m im entry arity n body ps t stop ls floor off ts [op]))
    (ls : List Mark) (floor : Nat) :
    (p : Program) → (off : Nat) → (ts : List ValueType) →
    Option (Passage m im entry arity n body ps t stop ls floor off ts p)
  | [], off, ts =>
    if safe : floor ≤ ts.length then
      some (.straight (.ofPlan ⟨off, ts, ts.length, 0, Span.empty, Flat.empty⟩) safe)
    else none
  | .ret :: _, _, ts => do
    let plan ← relocate ps ts ⟨[],[t]⟩
    return .ret plan
  | .br j :: _, _, ts => do
    let ⟨l,found⟩ ← ls[j]?.attach
    let plan ← relocate ps ts l
    return .leave found plan
  | op :: rest, off, ts => do
    let s ← step ls floor off ts op
    let ⟨ds,shape⟩ ← s.out.attach
    let more ← foldPass step ls floor rest s.last ds
    return s.append shape more

def passageAt : Nat → (ls : List Mark) → (floor off : Nat) → (ts : List ValueType) →
    (op : Instruction) → Option (Passage m im entry arity n body ps t stop ls floor off ts [op])
  | _, ls, floor, off, .i32 :: ts, .br_if j => do
    let ⟨l,found⟩ ← ls[j]?.attach
    let plan ← relocate ps ts l
    let slot := ps.length+ts.length
    if ok : floor ≤ ts.length ∧ slot < n ∧ testOK (Copy.window arity body ps.length)
        off slot (off+21+plan.move.width) then
      return .leaveIf found plan ok.1 ok.2.1 ok.2.2
    else none
  | d+1, ls, floor, off, .i32 :: ts, .iff 0 ra yes no [] rs => do
    let sub := foldPass m im entry arity n body ps t stop (passageAt d)
      (⟨ts,rs.reverse⟩ :: ls) ts.length
    let a ← sub yes (off+16) ts
    let b ← sub no (a.last+5) ts
    let dest := rs.reverse ++ ts
    let text := Copy.window arity body ps.length
    let slot := ps.length+ts.length
    if ok : floor ≤ ts.length ∧ a.out.getD dest = dest ∧ b.out.getD dest = dest ∧
        ra = rs.length ∧ slot < n ∧ testOK text off slot (a.last+5) ∧ jmpOK text a.last b.last then
      return a.fork b ok.1 (matched ok.2.1) (matched ok.2.2.1) ok.2.2.2.1
        ok.2.2.2.2.1 ok.2.2.2.2.2.1 ok.2.2.2.2.2.2
    else none
  | d+1, ls, floor, off, ts, .block 0 ra p [] rs => do
    let a ← foldPass m im entry arity n body ps t stop (passageAt d)
      (⟨ts,rs.reverse⟩ :: ls) ts.length p off ts
    let dest := rs.reverse ++ ts
    if ok : floor ≤ ts.length ∧ a.out.getD dest = dest ∧ ra = rs.length then
      return a.block ok.1 (matched ok.2.1) ok.2.2
    else none
  | d+1, ls, floor, off, ts, .loop 0 ra p [] rs => do
    let a ← foldPass m im entry arity n body ps t stop (passageAt d)
      (⟨ts,[]⟩ :: ls) ts.length p off ts
    let dest := rs.reverse ++ ts
    if ok : floor ≤ ts.length ∧ a.out.getD dest = dest ∧ ra = rs.length then
      return a.loop ok.1 (matched ok.2.1) ok.2.2
    else none
  | _, _, floor, off, ts, .call idx => do
    let a ← callFragment m im entry arity n body ps off idx ts
    if safe : floor ≤ a.floor then return .straight a safe else none
  | _, _, floor, off, ts, op => do
    let s ← one (Copy.window arity body ps.length) ps n off op ts
    if safe : floor ≤ s.floor then return .straight (.ofPlan s) safe else none

def passages := foldPass m im entry arity n body ps t stop
  (passageAt m im entry arity n body ps t stop 4096) [⟨[],[t]⟩] 0

#print axioms foldPass
#print axioms passageAt

end LeanExe.X86.Native.Typed
