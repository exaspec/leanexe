module

public import LeanExe.Optimization.Pass
public import LeanExe.Encoding.RoundTrip

@[expose] public section

/-! A file boundary for Wasm passes. Reject noncanonical input so that
the decoder cannot silently discard a custom section during rewriting. -/

namespace LeanExe.Optimization

open Wasm

def Encoded (R : Contract) (input output : ByteArray) : Prop :=
  ∃ before after, Encoding.decode input = .ok before ∧ Encoding.decode output = .ok after ∧
    R before after

variable {R : Contract}

/-- Carry the postcondition over the precise input and output bytes. -/
def Pass.file (p : Pass R) (input : ByteArray) :
    Except String { output : ByteArray // Encoded R input output } := do
  match decoded : Encoding.decode input with
  | .error _ => throw "cannot decode Wasm"
  | .ok m =>
    unless (← Encoding.encode m) == input do
      throw "expected canonical LeanExe bytes"
    let out ← p.apply m
    if limit : ∀ f ∈ out.val.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals then
      match encoded : Encoding.encode out.val with
      | .error msg => throw msg
      | .ok bytes =>
        return ⟨bytes, m, out.val, decoded, Encoding.decode_encode _ _ limit encoded, out.property⟩
    else throw "output exceeds the decoder's local limit"

def Pass.runFile (p : Pass R) (input : ByteArray) : Except String ByteArray :=
  (p.file input).map Subtype.val

theorem Pass.file_sound (p : Pass R) {input output : ByteArray}
    (ok : p.runFile input = .ok output) : Encoded R input output := by
  unfold runFile at ok
  cases step : p.file input with
  | error message => simp [step, Except.map] at ok
  | ok out =>
    simp only [step, Except.map, Except.ok.injEq] at ok
    exact ok ▸ out.property

end LeanExe.Optimization
