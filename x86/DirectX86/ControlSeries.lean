module

public import DirectX86.ControlPlan
public import DirectX86.Reuse

/-! Recover successive calls and their intervening linear intervals.
Each call consumes just its arguments and leaves the older operands in
place. The certificate indexes the exact source, PC and operand height. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot

structure Leaf (m : Module) (im : Image) (idx : Nat) where
  j : Nat
  index : idx = m.imports.length+j
  fn : Function
  lookup : m.funcs[j]? = some fn
  target : Nat
  dest : im.entries[idx]? = some target
  plain : selected m idx fn.numParams = none
  ok : im.verifyCall m j fn = true

def leaf (m : Module) (im : Image) (idx : Nat) : Option (Leaf m im idx) := do
  let j := idx - m.imports.length
  let ⟨fn, lookup⟩ ← (m.funcs[j]?).attach
  let ⟨target, dest⟩ ← (im.entries[idx]?).attach
  if h : idx = m.imports.length+j ∧ (selected m idx fn.numParams).isNone ∧
      im.verifyCall m j fn then
    return ⟨j, h.1, fn, lookup, target, dest, Option.isNone_iff_eq_none.mp h.2.1, h.2.2⟩
  else none

inductive Series (m : Module) (im : Image) (entry k n : Nat) (body : List UInt8) :
    Nat → Nat → Program → Type where
  | done {off height p} (e : Linear.Effect)
      (source : Linear.analyze k n height p = some e)
      (result : e.height = 1)
      (bytes : sliceOK (Copy.window k body) off e.code = true)
      (finish : off+e.code.length = 15*k+body.length) :
      Series m im entry k n body off height p
  | step {off height p idx q} (e : Linear.Effect) (child : Leaf m im idx) (h : Nat)
      (source : Linear.analyze k n height p = some e)
      (args : e.height = h+child.fn.numParams)
      (fit : k+h+child.fn.numParams ≤ n) (space : 0 < child.fn.numParams)
      (bytes : sliceOK (Copy.window k body) off e.code = true)
      (site : siteOK (Copy.window k body) (entry+38) (off+e.code.length)
        child.target (k+h) (entry+exitAt k body) = true)
      (tail : Series m im entry k n body (off+e.code.length+24) (h+1) q) :
      Series m im entry k n body off height (p ++ .call idx :: q)

def series (m : Module) (im : Image) (entry k n : Nat) (body : List UInt8) :
    Nat → (off height : Nat) → (p : Program) → Option (Series m im entry k n body off height p)
  | 0, _, _, _ => none
  | fuel+1, off, height, p => do
    let text := Copy.window k body
    let ⟨pre, rest, eq⟩ := parts p
    let ⟨e, source⟩ ← (Linear.analyze k n height pre).attach
    let next := off+e.code.length
    match split : rest with
    | [] =>
      if ok : e.height = 1 ∧ sliceOK text off e.code ∧ next = 15*k+body.length then
        return by
          rw [eq, split, List.append_nil]
          exact .done e source ok.1 ok.2.1 ok.2.2
      else none
    | .call idx :: q =>
      let child ← leaf m im idx
      let count := child.fn.numParams
      let h := e.height - count
      if ok : e.height = h+count ∧ k+h+count ≤ n ∧ 0 < count ∧ sliceOK text off e.code ∧
          siteOK text (entry+38) next child.target (k+h) (entry+exitAt k body) then
        let tail ← series m im entry k n body fuel (next+24) (h+1) q
        return by
          rw [eq, split]
          obtain ⟨args, fit, space, bytes, site⟩ := ok
          exact .step e child h source args fit space bytes site tail
      else none
    | _ => none

end LeanExe.X86.Native.Control
