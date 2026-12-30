module

public import LeanExe.Optimization.Validate
public import LeanExe.Optimization.File
public import Verified.Memory.LineCode
public import Verified.Call
public import Verified.Bytes.Cost

@[expose] public section

namespace Verified.Memory.Lines

open Wasm LeanExe.Optimization

/-- Both call specifications return the same decimal text to the caller.
The optimized entry only needs room for its returned bytes, saving at least
the fixed charge for one temporary word array. The two calls
may consume different amounts of fuel and return different addresses. -/
def Direct (spec : Array UInt64 → LeanExe.Bytes) (size : Array UInt64 → UInt64)
    (oldBound : Array UInt64 → Nat) (before after : Module) : Prop :=
  ({name := "render", funcIdx := 9} : Export) ∈ before.exports ∧
  ({name := "render", funcIdx := 9} : Export) ∈ after.exports ∧
  CallSpec before [] 9 spec oldBound ∧
  (∀ xs, Verified.Bytes.allocationCost (size xs).toNat + 56 ≤ oldBound xs) ∧
  CallSpec after [] 9 spec (fun xs => Verified.Bytes.allocationCost (size xs).toNat)

/-- The selected edit is computed by the Wasm templates. The separate
module pair supplies the certificate and guards all unedited callees. -/
def linePass (kind : LineCode.Kind) {spec size oldBound} (source target : Module)
    (proof : Direct spec size oldBound source target) : Pass (Direct spec size oldBound) :=
  validate source target proof (LineCode.candidate kind)

/-- The serialized contract includes both decoder results. -/
abbrev Files (spec : Array UInt64 → LeanExe.Bytes) (size : Array UInt64 → UInt64)
    (oldBound : Array UInt64 → Nat) :=
  Encoded (Direct spec size oldBound)

end Verified.Memory.Lines
