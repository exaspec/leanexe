module

public import DirectX86.ControlInvoke
public import DirectX86.ControlParse

/-! Derive all call-site information from the source and final image.
The executable verifier returns the reconstructed split and the checks
needed to justify execution of the enclosing function. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot

structure Plan (m : Module) (im : Image) (i : Nat) (fn : Function) where
  j : Nat
  child : Function
  called : m.funcs[j]? = some child
  entry : Nat
  here : im.entries[m.imports.length+i]? = some entry
  target : Nat
  dest : im.entries[m.imports.length+j]? = some target
  plain : selected m (m.imports.length+j) child.numParams = none
  leaf : im.verifyCall m j child = true
  n : Nat
  body : List UInt8
  frame : checkFlow im.code im.entries (m.imports.length+i) fn.numParams n body = true
  h : Nat
  pre : Program
  post : Program
  before : Linear.Effect
  after : Linear.Effect
  source : Splice fn fn.numParams n h (m.imports.length+j) child.numParams pre post before after
  site : wrapperOK body entry fn.numParams n (fn.numParams+h) child.numParams target
    before.code after.code = true

structure CallParts (p : Program) where
  pre : Program
  idx : Nat
  post : Program
  eq : p = pre ++ .call idx :: post

def callParts (p : Program) : Option (CallParts p) := do
  let ⟨pre, rest, eq⟩ := parts p
  match h : rest with
  | .call idx :: post => return ⟨pre, idx, post, by rw [eq, h]⟩
  | _ => none

def plan (m : Module) (im : Image) (i : Nat) (fn : Function) : Option (Plan m im i fn) := do
  let ⟨pre, idx, post, eq⟩ ← callParts fn.body
  let j := idx - m.imports.length
  let k := fn.numParams
  let here := m.imports.length+i
  let ⟨child, childEq⟩ ← (m.funcs[j]?).attach
  let ⟨entry, entryEq⟩ ← (im.entries[here]?).attach
  let ⟨target, targetEq⟩ ← (im.entries[idx]?).attach
  let (n, body) := Dynamic.recover im.code im.entries here k
  let ⟨before, beforeEq⟩ ← (Linear.analyze k n 0 pre).attach
  let h := before.height - child.numParams
  let ⟨after, afterEq⟩ ← (Linear.analyze k n (h+1) post).attach
  if good : m.imports.length+j = idx ∧ fn.params = List.replicate k .i64 ∧
      fn.locals = [] ∧ fn.results = [.i64] ∧ before.height = h+child.numParams ∧
      after.height = 1 ∧ (selected m idx child.numParams).isNone ∧
      im.verifyCall m j child ∧ checkFlow im.code im.entries here k n body ∧
      wrapperOK body entry k n (k+h) child.numParams target before.code after.code then
    return by
      obtain ⟨offset, params, locals, results, args, out, plain, leaf, frame, site⟩ := good
      rw [← offset] at targetEq plain eq
      exact ⟨j, child, childEq, entry, entryEq, target, targetEq,
        Option.isNone_iff_eq_none.mp plain, leaf, n, body, frame, h, pre, post, before, after,
        ⟨params, locals, results, eq, beforeEq, args, afterEq, out⟩, site⟩
  else none

#print axioms plan

end LeanExe.X86.Native.Control
