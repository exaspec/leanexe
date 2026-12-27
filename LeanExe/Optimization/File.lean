module

public import LeanExe.Optimization.Pass
public import LeanExe.Encoding.Grouped

@[expose] public section

/-! A file boundary for Wasm passes. Reject noncanonical input so that
the decoder cannot silently discard a custom section during rewriting. -/

namespace LeanExe.Optimization

open Wasm

def Encoded (R : Contract) (input output : ByteArray) : Prop :=
  ∃ before after, Encoding.decode input = .ok before ∧ Encoding.decode output = .ok after ∧
    R before after

structure OutputFormat where
  locals : Encoding.LocalFormat
  parses : Encoding.Decoder.ParsesLocals locals.decls

def OutputFormat.canonical : OutputFormat :=
  ⟨Encoding.canonical, Encoding.Decoder.parses_canonical⟩

def OutputFormat.grouped : OutputFormat :=
  ⟨Encoding.Grouped.format, fun h => Encoding.Grouped.parses_locals h⟩

variable {R : Contract}

/-- Carry the postcondition over the precise input and output bytes. -/
def Pass.fileWith (p : Pass R) (fmt : OutputFormat) (input : ByteArray) :
    Except String { output : ByteArray // Encoded R input output } := do
  match decoded : Encoding.decode input with
  | .error _ => throw "cannot decode Wasm"
  | .ok m =>
    unless (← Encoding.encode m) == input do
      throw "expected canonical LeanExe bytes"
    let out ← p.apply m
    if limit : ∀ f ∈ out.val.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals then
      match encoded : fmt.locals.encode out.val with
      | .error msg => throw msg
      | .ok bytes =>
        return ⟨bytes, m, out.val, decoded, fmt.locals.decode_encode fmt.parses _ _ limit encoded, out.property⟩
    else throw "output exceeds the decoder's local limit"

def Pass.runFileWith (p : Pass R) (fmt : OutputFormat) (input : ByteArray) :
    Except String ByteArray :=
  (p.fileWith fmt input).map Subtype.val

theorem Pass.fileWith_sound (p : Pass R) (fmt : OutputFormat) {input output : ByteArray}
    (ok : p.runFileWith fmt input = .ok output) : Encoded R input output := by
  unfold runFileWith at ok
  cases step : p.fileWith fmt input with
  | error message => simp [step, Except.map] at ok
  | ok out =>
    simp only [step, Except.map, Except.ok.injEq] at ok
    exact ok ▸ out.property

def Pass.file (p : Pass R) (input : ByteArray) :
    Except String { output : ByteArray // Encoded R input output } :=
  p.fileWith .canonical input

def Pass.runFile (p : Pass R) (input : ByteArray) : Except String ByteArray :=
  p.runFileWith .canonical input

theorem Pass.file_sound (p : Pass R) {input output : ByteArray}
    (ok : p.runFile input = .ok output) : Encoded R input output :=
  p.fileWith_sound .canonical ok

end LeanExe.Optimization
