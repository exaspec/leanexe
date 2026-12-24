module

public import Demos.ATC.RunwayUseExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.RunwayUse

open Wasm

file_theorems atcRunwayUse compiled "../../build/verified/atcRunwayUse.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcRunwayUse.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcRunwayUse_file
  exact ⟨atcRunwayUse_file, atcRunwayUse_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcRunwayUse_file, interface, behavior,
    ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.RunwayUse
