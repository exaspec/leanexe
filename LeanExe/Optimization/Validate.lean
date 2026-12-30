module

public import LeanExe.Optimization.Pass
public import LeanExe.Encoding.RoundTrip

@[expose] public section

/-! Translation validation for a transformation that has a separately
proved input and output. Equality uses the verified Wasm round trip. -/

namespace LeanExe.Optimization

open Wasm

/-- Two successfully encoded modules within the decoder limits are equal
when their bytes agree. Encoding errors are never a match. -/
def sameModule (a b : Module) : Except String (PLift (a = b)) := do
  if ha : ∀ f ∈ a.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals then
    if hb : ∀ f ∈ b.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals then
      match ea : Encoding.encode a, eb : Encoding.encode b with
      | .ok x, .ok y =>
        if h : x = y then
          let left := Encoding.decode_encode a x ha ea
          let right := Encoding.decode_encode b y hb eb
          return ⟨Except.ok.inj (left.symm.trans (h.symm ▸ right))⟩
        else throw "different Wasm encodings"
      | .error e, _ | _, .error e => throw e
    else throw "reference exceeds the decoder's local limit"
  else throw "module exceeds the decoder's local limit"

/-- The rewrite computes the candidate. The validator guards both ends of
the transformation, including the code of all callees, imports, memory
and exports. A successful result inherits the reference pair's contract. -/
def validate {R : Contract} (source target : Module) (cert : R source target)
    (rewrite : Module → Except String Module) : Pass R where
  apply m := do
    let input ← (sameModule m source).mapError (fun e => "input mismatch: " ++ e)
    let out ← rewrite m
    let output ← (sameModule out target).mapError (fun e => "output mismatch: " ++ e)
    return ⟨out, by rw [input.down, output.down]; exact cert⟩

end LeanExe.Optimization
