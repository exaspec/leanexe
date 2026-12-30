module

public import LeanExe.Encoding.Instructions
public import LeanExe.Encoding.DecodeCorrect.Instructions

@[expose] public section

namespace Verified.Memory

open Wasm

/-- Two instruction sequences with the same encoding must agree. Apply the
decoder to both witnesses at the same fuel, terminator and empty suffix. -/
theorem eq_of_instrs {a b : Program} {bytes : List UInt8}
    (ha : Wasm.Encoding.Spec.Instrs bytes a)
    (hb : Wasm.Encoding.Spec.Instrs bytes b) : a = b := by
  have left := (Wasm.Encoding.Decoder.instrs_seq ha (bytes.length + 1)
    (Nat.lt_succ_self _)).1 []
  have right := (Wasm.Encoding.Decoder.instrs_seq hb (bytes.length + 1)
    (Nat.lt_succ_self _)).1 []
  exact congrArg (fun p => p.1.1) (Except.ok.inj (left.symm.trans right))

/-- Compare only the encodable subset. In particular, two failures to encode
are never a match. Successful comparison carries the instruction equality. -/
def matchProgram (a b : Program) : Option (PLift (a = b)) := do
  let .ok x := Wasm.Encoding.program a | none
  let .ok y := Wasm.Encoding.program b | none
  if h : x.val = y.val then
    return ⟨eq_of_instrs x.property (h.symm ▸ y.property)⟩
  else
    none

/-- Require matching declarations as well as bodies when recognizing a runtime function. -/
def matchFunction (a b : Wasm.Function) : Option (PLift (a = b)) := do
  if hd : a.params = b.params ∧ a.locals = b.locals ∧
      a.results = b.results ∧ a.typeIdx = b.typeIdx then
    let hb ← matchProgram a.body b.body
    return ⟨by
      obtain ⟨hp, hl, hr, ht⟩ := hd
      have h := hb.down
      cases a
      cases b
      simp_all⟩
  else none

end Verified.Memory
