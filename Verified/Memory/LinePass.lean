module

public import LeanExe.Optimization.Validate
public import Verified.Memory.LineCode
public import Verified.Memory.LinesProof

@[expose] public section

namespace Verified.Memory.Lines

open Wasm LeanExe.Optimization

/-- Both call specifications return the same decimal text to the caller.
The optimized entry only needs room for its returned bytes. The two calls
may consume different amounts of fuel and return different addresses. -/
def Direct (spec : Array UInt64 → LeanExe.Bytes) (size : Array UInt64 → UInt64)
    (before after : Module) : Prop :=
  ({name := "render", funcIdx := 9} : Export) ∈ before.exports ∧
  ({name := "render", funcIdx := 9} : Export) ∈ after.exports ∧
  (∃ bound, CallSpec before [] 9 spec bound) ∧
  CallSpec after [] 9 spec (fun xs => Verified.Bytes.allocationCost (size xs).toNat)

/-- The selected edit is computed by the Wasm templates. The separate
module pair supplies the certificate and guards all unedited callees. -/
def linePass (kind : LineCode.Kind) {spec size} (source target : Module)
    (proof : Direct spec size source target) : Pass (Direct spec size) :=
  validate source target proof (LineCode.candidate kind)

/-- The serialized contract includes both decoder results. -/
def Files (spec : Array UInt64 → LeanExe.Bytes) (size : Array UInt64 → UInt64)
    (input output : ByteArray) : Prop :=
  ∃ before after, Encoding.decode input = .ok before ∧ Encoding.decode output = .ok after ∧
    Direct spec size before after

end Verified.Memory.Lines
