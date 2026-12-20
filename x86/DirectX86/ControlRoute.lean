module

public import DirectX86.ControlPartial
public import DirectX86.ControlIterate
public import DirectX86.ControlCond

/-! Validate a structured caller with potentially different call sites
in each guard, branch and loop body. Recover the list of dependencies
by traversing the same program that the validator reconstructs. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

structure Route (m : Module) (im : Native.Image) (entry k n : Nat) (body : List UInt8)
    (off height : Nat) (prog calls : Program) where
  last : Nat
  sound : ∀ {e : Disk} {pos lim}, ReadyTargets m im e pos calls lim →
    Safe m k height prog lim ∧ Motion m im e pos entry k n body off last height prog calls lim

variable {m : Module} {im : Native.Image} {entry k n : Nat} {body : List UInt8}

def stage (m : Module) (im : Native.Image) (entry k n : Nat) (body : List UInt8)
    (off height : Nat) (p : Program) :
    Option (Route m im entry k n body off height p p) := do
  let ⟨last, s⟩ ← series m im entry k n body height (p.length+1) off 0 p
  return ⟨last, by
    intro e pos lim targets
    obtain ⟨proof⟩ := s
    constructor
    · intro α host st fuel ws limit ends
      obtain ⟨us, step, _⟩ := proof.partialRun targets limit ends
      exact ⟨us, step⟩
    · intro α host st fuel l b w ws limit ct av start ends
      obtain ⟨us, step, native⟩ := proof.partialRun targets limit ends
      rw [step]
      refine (native ct.1 ct.2 av start).bind ?_
      intro d z final
      exact .done ⟨rfl, us, rfl, final⟩⟩

def Route.append {p q x y : Program} {off height : Nat}
    (left : Route m im entry k n body off 0 p x)
    (right : Route m im entry k n body left.last height q y) :
    Route m im entry k n body off height (p ++ q) (x ++ y) :=
  ⟨right.last, by
    intro e pos lim h
    obtain ⟨a, b⟩ := left.sound h.split.1
    obtain ⟨c, d⟩ := right.sound h.split.2
    exact ⟨a.append c, Motion.append b d⟩⟩

def Route.join (rs : List ValueType) {off : Nat} {pred : Condition} {g p q x y : Program}
    (a : Route m im entry k n body off pred.height g g)
    (b : Route m im entry k n body (a.last+pred.size+16) rs.length p x)
    (c : Route m im entry k n body (b.last+5) rs.length q y) :
    Option (Route m im entry k n body off rs.length (choice g p q pred rs) (g ++ (x ++ y))) := do
  let text := Copy.window k body
  if ok : k+pred.lastSlot < n ∧ pred.check text a.last k ∧
      testOK text (a.last+pred.size) k (b.last+5) ∧ jmpOK text b.last c.last then
    return ⟨c.last, by
      intro e pos lim deps
      obtain ⟨room, cmp, test, skip⟩ := ok
      obtain ⟨left, right⟩ := deps.split.2.split
      obtain ⟨safe, guardCode⟩ := a.sound deps.split.1
      obtain ⟨yes, thenPath⟩ := b.sound left
      obtain ⟨no, elsePath⟩ := c.sound right
      exact ⟨safe.branch yes no, Motion.branch guardCode room cmp test thenPath skip elsePath⟩⟩
  else none

def route (m : Module) (im : Native.Image) (entry k n : Nat) (body : List UInt8) :
    (r : Region) → (off : Nat) →
      Option (Route m im entry k n body off 0 r.program r.segments)
  | .plain p, off => stage m im entry k n body off 0 p
  | .seq l r, off => do
    let left ← route m im entry k n body l off
    let right ← route m im entry k n body r left.last
    return left.append right
  | .iterate g r pred, off => do
    let text := Copy.window k body
    let a ← stage m im entry k n body off pred.height g
    let cond := a.last+pred.size
    let b ← route m im entry k n body r (cond+21)
    if ok : k+pred.lastSlot < n ∧ pred.check text a.last k ∧ testOK text cond k (cond+21) ∧
        jmpOK text (cond+16) (b.last+5) ∧ jmpOK text b.last off then
      return ⟨b.last+5, by
        intro e pos lim deps
        change ReadyTargets m im e pos (g ++ r.segments) lim at deps
        obtain ⟨room, cmp, test, exit, back⟩ := ok
        obtain ⟨safe, guardCode⟩ := a.sound deps.split.1
        obtain ⟨step, update⟩ := b.sound deps.split.2
        exact ⟨safe.iterate step, Motion.iterate guardCode room cmp test exit update back⟩⟩
    else none
  | .branch g l r pred, off => do
    let a ← stage m im entry k n body off pred.height g
    let b ← route m im entry k n body l (a.last+pred.size+16)
    let c ← route m im entry k n body r (b.last+5)
    Route.join [] (pred := pred) a b c

def routeOutput (m : Module) (im : Native.Image) (entry k n : Nat) (body : List UInt8) :
    (t : Output) → (off : Nat) →
      Option (Route m im entry k n body off 1 t.program t.segments)
  | .word p, off => stage m im entry k n body off 1 p
  | .after r t, off => do
    let head ← route m im entry k n body r off
    let tail ← routeOutput m im entry k n body t head.last
    return head.append tail
  | .branch g pred l r, off => do
    let a ← stage m im entry k n body off pred.height g
    let b ← routeOutput m im entry k n body l (a.last+pred.size+16)
    let c ← routeOutput m im entry k n body r (b.last+5)
    Route.join [.i64] (pred := pred) a b c

#print axioms Route.join
#print axioms route
#print axioms routeOutput

end LeanExe.X86.Native.Control
