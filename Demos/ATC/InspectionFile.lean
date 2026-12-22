module

public import Demos.ATC.InspectionExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Inspection

open Wasm

file_theorems atcInspection compiled "../../build/verified/atcInspection.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcInspection.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcInspection_file
  exact ⟨atcInspection_file, atcInspection_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcInspection_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Inspection
