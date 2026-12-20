module

public import DirectX86.ControlResume
public import DirectX86.ControlIterate
public import DirectX86.ControlScope
public import DirectX86.ControlGuardPath
public import DirectX86.ControlRepeatPath
public import DirectX86.ControlFlatRoute

/-! Validate a structured caller with potentially different call sites
in each guard, branch and loop body. Recover the list of dependencies
by traversing the same program that the validator reconstructs. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

structure Route (m : Module) (im : Native.Image) (entry arity k n : Nat) (body : List UInt8)
    (off height : Nat) (prog calls : Program) where
  last : Nat
  uniform : Flat.Uniform prog
  sound : ∀ {e : Disk} {pos lim}, ReadyTargets m im e pos calls lim →
    Safe m k height prog lim ∧ Motion m im e pos entry arity k n body off last height prog calls lim

variable {m : Module} {im : Native.Image} {entry arity k n : Nat} {body : List UInt8}

def stageResult (m : Module) (im : Native.Image) (entry arity k n : Nat) (body : List UInt8)
    (off : Nat) (p : Program) :
    Option ((height : Nat) × Route m im entry arity k n body off height p p) := do
  let ⟨height, last, s⟩ ← measure m im entry arity k n body (p.length+1) off 0 p
  return ⟨height, last, s.elim (fun proof => Flat.series proof), by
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

def stage (m : Module) (im : Native.Image) (entry arity k n : Nat) (body : List UInt8)
    (off height : Nat) (p : Program) :
    Option (Route m im entry arity k n body off height p p) := do
  let ⟨h, a⟩ ← stageResult m im entry arity k n body off p
  if eq : h = height then return eq ▸ a else none

def Route.append {p q x y : Program} {off height : Nat}
    (left : Route m im entry arity k n body off 0 p x)
    (right : Route m im entry arity k n body left.last height q y) :
    Route m im entry arity k n body off height (p ++ q) (x ++ y) :=
  ⟨right.last, Flat.append left.uniform right.uniform, by
    intro e pos lim h
    obtain ⟨a, b⟩ := left.sound h.split.1
    obtain ⟨c, d⟩ := right.sound h.split.2
    exact ⟨a.append c, Motion.append b d⟩⟩

def Route.join (rs : List ValueType) {off : Nat} {pred : Condition} {g p q x y : Program}
    (a : Route m im entry arity k n body off pred.height g g)
    (b : Route m im entry arity k n body (a.last+pred.size+16) rs.length p x)
    (c : Route m im entry arity k n body (b.last+5) rs.length q y) :
    Option (Route m im entry arity k n body off rs.length (choice g p q pred rs) (g ++ (x ++ y))) := do
  let text := Copy.window arity body k
  if ok : k+pred.lastSlot < n ∧ pred.check text a.last k ∧
      testOK text (a.last+pred.size) k (b.last+5) ∧ jmpOK text b.last c.last then
    return ⟨c.last, Flat.choice (pred := pred) a.uniform b.uniform c.uniform, by
      intro e pos lim deps
      obtain ⟨room, cmp, test, skip⟩ := ok
      obtain ⟨left, right⟩ := deps.split.2.split
      obtain ⟨safe, guardCode⟩ := a.sound deps.split.1
      obtain ⟨yes, thenPath⟩ := b.sound left
      obtain ⟨no, elsePath⟩ := c.sound right
      exact ⟨safe.branch yes no, Motion.branch guardCode room cmp test thenPath skip elsePath⟩⟩
  else none

def route (m : Module) (im : Native.Image) (entry arity k n : Nat) (body : List UInt8) :
    (r : Region) → (off : Nat) →
      Option (Route m im entry arity k n body off 0 r.program r.segments)
  | .plain p, off => stage m im entry arity k n body off 0 p
  | .seq l r, off => do
    let left ← route m im entry arity k n body l off
    let right ← route m im entry arity k n body r left.last
    return left.append right
  | .scope inside, off => do
    let inner ← route m im entry arity k n body inside off
    return ⟨inner.last, Flat.cons (Flat.block inner.uniform) Flat.empty, by
      intro e pos lim deps
      obtain ⟨safe, path⟩ := inner.sound deps
      exact ⟨safe.scope, path.scope⟩⟩
  | .guarded g inside pred, off => do
    let text := Copy.window arity body k
    let a ← stage m im entry arity k n body off pred.height g
    let cond := a.last+pred.size
    let b ← route m im entry arity k n body inside (cond+21)
    if ok : k+pred.lastSlot < n ∧ pred.check text a.last k ∧ testOK text cond k (cond+21) ∧
        jmpOK text (cond+16) b.last then
      return ⟨b.last, Flat.guarded (pred := pred) a.uniform b.uniform, by
        intro e pos lim deps
        change ReadyTargets m im e pos (g ++ inside.segments) lim at deps
        obtain ⟨room, cmp, test, exit⟩ := ok
        obtain ⟨guardSafe, path⟩ := a.sound deps.split.1
        obtain ⟨update, resume⟩ := b.sound deps.split.2
        exact ⟨guardSafe.guarded update, path.guarded room cmp test exit resume⟩⟩
    else none
  | .repeatWhile inside g pred, off => do
    let text := Copy.window arity body k
    let update ← route m im entry arity k n body inside off
    let guardCode ← stage m im entry arity k n body update.last pred.height g
    let a := update.append guardCode
    let cond := a.last+pred.size
    if ok : k+pred.lastSlot < n ∧ pred.check text a.last k ∧ testOK text cond k (cond+21) ∧
        jmpOK text (cond+16) off then
      return ⟨cond+21, Flat.repeatWhile (pred := pred) a.uniform, by
        intro e pos lim deps
        obtain ⟨room, cmp, test, restart⟩ := ok
        obtain ⟨safe, path⟩ := a.sound deps
        exact ⟨safe.repeatWhile, path.repeatWhile room cmp test restart⟩⟩
    else none
  | .iterate g r pred, off => do
    let text := Copy.window arity body k
    let a ← stage m im entry arity k n body off pred.height g
    let cond := a.last+pred.size
    let b ← route m im entry arity k n body r (cond+21)
    if ok : k+pred.lastSlot < n ∧ pred.check text a.last k ∧ testOK text cond k (cond+21) ∧
        jmpOK text (cond+16) (b.last+5) ∧ jmpOK text b.last off then
      return ⟨b.last+5, Flat.iterate pred a.uniform b.uniform, by
        intro e pos lim deps
        change ReadyTargets m im e pos (g ++ r.segments) lim at deps
        obtain ⟨room, cmp, test, exit, back⟩ := ok
        obtain ⟨safe, guardCode⟩ := a.sound deps.split.1
        obtain ⟨step, update⟩ := b.sound deps.split.2
        exact ⟨safe.iterate step, Motion.iterate guardCode room cmp test exit update back⟩⟩
    else none
  | .branch g l r pred, off => do
    let a ← stage m im entry arity k n body off pred.height g
    let b ← route m im entry arity k n body l (a.last+pred.size+16)
    let c ← route m im entry arity k n body r (b.last+5)
    Route.join [] (pred := pred) a b c

structure OutputRoute (m : Module) (im : Native.Image) (entry arity k n : Nat) (body : List UInt8)
    (off depth : Nat) (prog calls : Program) where
  last : Nat
  uniform : Flat.Uniform prog
  /-- Check forward branches after the enclosing end addresses are known. -/
  links : List Nat → Bool
  sound : ∀ {e : Disk} {pos lim} {labels : List Nat}, labels.length = depth →
    links labels = true → ReadyTargets m im e pos calls lim →
    Settles m k depth prog lim ∧ Delivers m im e pos entry arity k n body off last labels prog calls lim

def leaves (depth : Nat) : (op : Instruction) → Option (PLift (op = .ret ∨ ∃ i, i ≤ depth ∧ op = .br i))
  | .ret => some ⟨.inl rfl⟩
  | .br i => if h : i ≤ depth then some ⟨.inr ⟨i,h,rfl⟩⟩ else none
  | _ => none

def routeOutput (m : Module) (im : Native.Image) (entry arity k n : Nat) (body : List UInt8) :
    (t : Output) → (off depth : Nat) →
      Option (OutputRoute m im entry arity k n body off depth t.program t.segments)
  | .word p, off, _ => do
    let a ← stage m im entry arity k n body off 1 p
    return ⟨a.last, a.uniform, fun _ => true, by
      intro e pos lim labels _ _ deps
      obtain ⟨safe, path⟩ := a.sound deps
      exact ⟨safe.settles, path.delivers⟩⟩
  | .exit p op _, off, depth => do
    let ⟨h+1, a⟩ ← stageResult m im entry arity k n body off p | none
    let ⟨transfer⟩ ← leaves depth op
    return ⟨carryPC a.last h+5, by
      rcases transfer with h | ⟨i, _, h⟩
      · exact Flat.exit (d := 0) a.uniform (.inl h)
      · exact Flat.exit (d := i) a.uniform (.inr h),
      fun labels =>
        checkCarry (Copy.window arity body k) k n a.last h &&
        jmpOK (Copy.window arity body k) (carryPC a.last h) (jumpTo labels (15*arity+body.length) op), by
      intro e pos lim labels len ok deps
      obtain ⟨safe, path⟩ := a.sound deps
      obtain ⟨copy, target⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨safe.exit transfer, path.exit (by rw [len]; exact transfer) copy target⟩⟩
  | .resume inner suffix, off, depth => do
    let a ← routeOutput m im entry arity k n body inner off depth
    let ⟨last, cert⟩ ← series m im entry arity k n body 1 (suffix.length+1) a.last 1 suffix
    return ⟨last, Flat.append a.uniform (cert.elim fun s => Flat.series s), a.links, by
      intro e pos lim labels len ok deps
      change ReadyTargets m im e pos (inner.segments ++ suffix) lim at deps
      obtain ⟨left, right⟩ := deps.split
      obtain ⟨safe, path⟩ := a.sound len ok left
      obtain ⟨tail⟩ := cert
      exact ⟨safe.resume tail right, path.resume tail right⟩⟩
  | .scope inner, off, depth => do
    let s ← routeOutput m im entry arity k n body inner off (depth+1)
    return ⟨s.last, Flat.cons (Flat.block s.uniform) Flat.empty,
      fun labels => s.links (s.last :: labels), by
      intro e pos lim labels len ok deps
      obtain ⟨safe, path⟩ := s.sound (labels := s.last :: labels) (by simp [len]) ok deps
      exact ⟨safe.scope, path.scope⟩⟩
  | .after r t, off, depth => do
    let head ← route m im entry arity k n body r off
    let tail ← routeOutput m im entry arity k n body t head.last depth
    return ⟨tail.last, Flat.append head.uniform tail.uniform, tail.links, by
      intro e pos lim labels len ok deps
      change ReadyTargets m im e pos (r.segments ++ t.segments) lim at deps
      obtain ⟨a,b⟩ := head.sound deps.split.1
      obtain ⟨c,d⟩ := tail.sound len ok deps.split.2
      exact ⟨Settles.append a c, Delivers.append b d⟩⟩
  | .branch g pred l r, off, depth => do
    let a ← stage m im entry arity k n body off pred.height g
    let b ← routeOutput m im entry arity k n body l (a.last+pred.size+16) (depth+1)
    let c ← routeOutput m im entry arity k n body r (b.last+5) (depth+1)
    let text := Copy.window arity body k
    if ok : k+pred.lastSlot < n ∧ pred.check text a.last k ∧
        testOK text (a.last+pred.size) k (b.last+5) ∧ jmpOK text b.last c.last then
      return ⟨c.last, Flat.choice (pred := pred) a.uniform b.uniform c.uniform,
        fun labels => b.links (c.last :: labels) && c.links (c.last :: labels), by
        intro e pos lim labels len valid deps
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp valid
        have next : (c.last :: labels).length = depth+1 := by simp [len]
        change ReadyTargets m im e pos (g ++ (l.segments ++ r.segments)) lim at deps
        obtain ⟨room, cmp, test, skip⟩ := ok
        obtain ⟨safe, guardCode⟩ := a.sound deps.split.1
        obtain ⟨yes, thenPath⟩ := b.sound next left deps.split.2.split.1
        obtain ⟨no, elsePath⟩ := c.sound next right deps.split.2.split.2
        exact ⟨Settles.branch safe yes no,
          Delivers.branch guardCode room cmp test thenPath skip elsePath⟩⟩
    else none

#print axioms Route.join
#print axioms route
#print axioms routeOutput

end LeanExe.X86.Native.Control
