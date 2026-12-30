module

public import LeanExe.Optimization.Pass
public import LeanExe.Encoding.GroupedSize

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

/-- A bound on local declarations lifts through the file adapter for any pass. -/
theorem Pass.file_size (p : Pass R) {a b : OutputFormat}
    (le : ∀ ts, Encoding.NoLarger (a.locals.write ts) (b.locals.write ts))
    {input original : ByteArray} (ok : p.runFileWith b input = .ok original) :
    ∃ out, p.runFileWith a input = .ok out ∧ Encoding.decode out = Encoding.decode original ∧
      out.size ≤ original.size := by
  unfold runFileWith fileWith at ok ⊢
  split at ok <;> try contradiction
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' first | contradiction | split at ok
  rename_i _ inputOk canon _ _ step limit bytes encoded
  change Except.ok (ε := String) bytes = .ok original at ok
  cases ok
  obtain ⟨out, wrote, size⟩ := Encoding.LocalFormat.encode_size le encoded
  refine ⟨out, ?_, ?_, size⟩
  · simp only [bind, Except.bind, pure, Except.pure, inputOk, canon, ite_true, step]
    rw [dite_eq_left limit]
    split
    · rename_i _ bad; simp [wrote] at bad
    · rename_i _ done; exact congrArg Except.ok (Except.ok.inj (done.symm.trans wrote))
  · exact (a.locals.decode_encode a.parses _ _ limit wrote).trans
      (b.locals.decode_encode b.parses _ _ limit encoded).symm

theorem Pass.grouped_size (p : Pass R) {input original : ByteArray}
    (ok : p.runFile input = .ok original) :
    ∃ out, p.runFileWith .grouped input = .ok out ∧ Encoding.decode out = Encoding.decode original ∧
      out.size ≤ original.size :=
  p.file_size (b := .canonical) Encoding.Grouped.locals_le ok

end LeanExe.Optimization
