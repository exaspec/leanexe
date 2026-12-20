module

public import DirectX86.ControlPlan
public import DirectX86.TypedChunk
public import DirectX86.Reuse

/-! Recover successive calls and their intervening linear intervals.
Each call consumes just its arguments and leaves the older operands in
place. The certificate indexes the exact source, PC and operand height. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot

structure DirectTarget (m : Module) (im : Image) (idx : Nat) where
  j : Nat
  index : idx = m.imports.length+j
  fn : Function
  lookup : m.funcs[j]? = some fn
  target : Nat
  dest : im.entries[idx]? = some target

def directTarget (m : Module) (im : Image) (idx : Nat) : Option (DirectTarget m im idx) := do
  let j := idx - m.imports.length
  let ⟨fn, lookup⟩ ← (m.funcs[j]?).attach
  let ⟨target, dest⟩ ← (im.entries[idx]?).attach
  if h : idx = m.imports.length+j then
    return ⟨j, h, fn, lookup, target, dest⟩
  else none

inductive Series (m : Module) (im : Image) (entry arity k n : Nat) (body : List UInt8)
    (want last : Nat) :
    Nat → Nat → Program → Type where
  | done {off height p} (e : Linear.Effect)
      (source : Linear.analyze k n height p = some e)
      (result : e.height = want)
      (bytes : sliceOK (Copy.window arity body k) off e.code = true)
      (finish : off+e.code.length = last) :
      Series m im entry arity k n body want last off height p
  | mixed {off height p ops q} (e : Linear.Effect)
      (source : Linear.analyze k n height p = some e)
      (bytes : sliceOK (Copy.window arity body k) off e.code = true)
      (chunk : Chunk (Copy.window arity body k) k n (off+e.code.length) e.height ops)
      (nonempty : ops ≠ [])
      (tail : Series m im entry arity k n body want last chunk.last chunk.height q) :
      Series m im entry arity k n body want last off height (p ++ (ops ++ q))
  | step {off height p idx q} (e : Linear.Effect) (child : DirectTarget m im idx) (h : Nat)
      (source : Linear.analyze k n height p = some e)
      (args : e.height = h+child.fn.numParams)
      (fit : k+h+max child.fn.numParams 1 ≤ n)
      (bytes : sliceOK (Copy.window arity body k) off e.code = true)
      (site : siteOK (Copy.window arity body k) (entry+38) (off+e.code.length)
        child.target (k+h) (entry+exitAt arity body) = true)
      (tail : Series m im entry arity k n body want last (off+e.code.length+24) (h+1) q) :
      Series m im entry arity k n body want last off height (p ++ .call idx :: q)

/-- A typed interval must end in words before an interprocedural step. -/
def beforeCall (p : Program) : Parts p :=
  let data := fun op : Instruction => match op with | .call _ => false | _ => true
  ⟨p.takeWhile data, p.dropWhile data, List.takeWhile_append_dropWhile.symm⟩

def measure (m : Module) (im : Image) (entry arity k n : Nat) (body : List UInt8) :
    Nat → (off height : Nat) → (p : Program) →
      Option ((want : Nat) × {last // Nonempty (Series m im entry arity k n body want last off height p)})
  | 0, _, _, _ => none
  | fuel+1, off, height, p => do
    let text := Copy.window arity body k
    let ⟨pre, rest, eq⟩ := parts p
    let ⟨e, source⟩ ← (Linear.analyze k n height pre).attach
    let next := off+e.code.length
    match split : rest with
    | [] =>
      if ok : sliceOK text off e.code then
        return ⟨e.height, next, by
          rw [eq, split, List.append_nil]
          exact ⟨.done e source rfl ok rfl⟩⟩
      else none
    | op :: .extendUI32 :: q =>
      let chunk ← widened text k n next e.height op
      if ok : sliceOK text off e.code then
        let ⟨want, last, tail⟩ ← measure m im entry arity k n body fuel chunk.last chunk.height q
        return ⟨want, last, by
          rw [eq, split]
          obtain ⟨cert⟩ := tail
          exact ⟨.mixed (ops := [op, .extendUI32]) (q := q) e source ok chunk (by simp) cert⟩⟩
      else none
    | .call idx :: q =>
      let child ← directTarget m im idx
      let count := child.fn.numParams
      let h := e.height - count
      if ok : e.height = h+count ∧ k+h+max count 1 ≤ n ∧ sliceOK text off e.code ∧
          siteOK text (entry+38) next child.target (k+h) (entry+exitAt arity body) then
        let ⟨want, last, tail⟩ ← measure m im entry arity k n body fuel (next+24) (h+1) q
        return ⟨want, last, by
          rw [eq, split]
          obtain ⟨args, fit, bytes, site⟩ := ok
          obtain ⟨tail⟩ := tail
          exact ⟨.step e child h source args fit bytes site tail⟩⟩
      else none
    | other =>
      let ⟨ops, q, parts⟩ := beforeCall other
      let chunk ← Typed.chunk text k n next e.height ops
      if ok : sliceOK text off e.code ∧ ops ≠ [] then
        let ⟨want, last, tail⟩ ← measure m im entry arity k n body fuel chunk.last chunk.height q
        return ⟨want, last, by
          rw [eq, split, parts]
          obtain ⟨cert⟩ := tail
          exact ⟨.mixed e source ok.1 chunk ok.2 cert⟩⟩
      else none

def series (m : Module) (im : Image) (entry arity k n : Nat) (body : List UInt8)
    (want fuel off height : Nat) (p : Program) :
    Option {last // Nonempty (Series m im entry arity k n body want last off height p)} := do
  let ⟨got, cert⟩ ← measure m im entry arity k n body fuel off height p
  if h : got = want then return h ▸ cert else none

end LeanExe.X86.Native.Control
