module

public import DirectX86.ControlIterate
public import DirectX86.ControlCond

/-! Validate a structured caller with potentially different call sites
in each guard, branch and loop body. Recover the list of dependencies
by traversing the same program that the validator reconstructs. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

def Region.segments : Region → Program
  | .plain p => p
  | .seq l r => l.segments ++ r.segments
  | .iterate g update => g ++ update.segments
  | .branch g l r => g ++ (l.segments ++ r.segments)

structure Route (m : Module) (im : Native.Image) (entry k n : Nat) (body : List UInt8)
    (off height : Nat) (prog calls : Program) where
  last : Nat
  sound : ∀ {e : Disk} {pos}, Targets m im e pos calls →
    Motion m im e pos entry k n body off last height prog calls

variable {m : Module} {im : Native.Image} {entry k n : Nat} {body : List UInt8}

def stage (m : Module) (im : Native.Image) (entry k n : Nat) (body : List UInt8)
    (off height : Nat) (p : Program) :
    Option (Route m im entry k n body off height p p) := do
  let ⟨last, s⟩ ← series m im entry k n body height (p.length+1) off 0 p
  return ⟨last, fun targets => s.elim fun proof => proof.motion targets⟩

def Route.append {p q x y : Program} {off height : Nat}
    (left : Route m im entry k n body off 0 p x)
    (right : Route m im entry k n body left.last height q y) :
    Route m im entry k n body off height (p ++ q) (x ++ y) :=
  ⟨right.last, fun h => Motion.append (left.sound h.split.1) (right.sound h.split.2)⟩

def route (m : Module) (im : Native.Image) (entry k n : Nat) (body : List UInt8) :
    (r : Region) → (off : Nat) →
      Option (Route m im entry k n body off 0 r.program r.segments)
  | .plain p, off => stage m im entry k n body off 0 p
  | .seq l r, off => do
    let left ← route m im entry k n body l off
    let right ← route m im entry k n body r left.last
    return left.append right
  | .iterate g r, off => do
    let text := Copy.window k body
    let a ← stage m im entry k n body off 2 g
    let cond := a.last+33
    let b ← route m im entry k n body r (cond+21)
    if ok : k+1 < n ∧ compareOK text a.last k ∧ testOK text cond k (cond+21) ∧
        jmpOK text (cond+16) (b.last+5) ∧ jmpOK text b.last off then
      return ⟨b.last+5, by
        intro e pos deps
        change Targets m im e pos (g ++ r.segments) at deps
        obtain ⟨room, cmp, test, exit, back⟩ := ok
        exact Motion.iterate (a.sound deps.split.1) room cmp test exit (b.sound deps.split.2) back⟩
    else none
  | .branch g l r, off => do
    let text := Copy.window k body
    let a ← stage m im entry k n body off 2 g
    let cond := a.last+33
    let b ← route m im entry k n body l (cond+16)
    let c ← route m im entry k n body r (b.last+5)
    if ok : k+1 < n ∧ compareOK text a.last k ∧ testOK text cond k (b.last+5) ∧
        jmpOK text b.last c.last then
      return ⟨c.last, by
        intro e pos deps
        change Targets m im e pos (g ++ (l.segments ++ r.segments)) at deps
        obtain ⟨room, cmp, test, skip⟩ := ok
        obtain ⟨left, right⟩ := deps.split.2.split
        exact Motion.branch (a.sound deps.split.1) room cmp test (b.sound left) skip (c.sound right)⟩
    else none

#print axioms route

end LeanExe.X86.Native.Control
