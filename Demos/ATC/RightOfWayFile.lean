module

public import Demos.ATC.RightOfWayExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.RightOfWay

open Wasm

file_theorems atcRightOfWay compiled "../../build/verified/atcRightOfWay.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The emitted file holds the encoding of the compiled module, decodes to it, and is a valid
binary, and that module meets `Interface` and `Behavior`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcRightOfWay.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcRightOfWay_file
  exact ⟨atcRightOfWay_file, atcRightOfWay_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcRightOfWay_file, interface, behavior,
    ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.RightOfWay
