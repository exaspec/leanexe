module

public import Demos.ATC.SpacingExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Spacing

open Wasm

file_theorems atcSpacing compiled "../../build/verified/atcSpacing.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcSpacing.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcSpacing_file
  exact ⟨atcSpacing_file, atcSpacing_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcSpacing_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Spacing
