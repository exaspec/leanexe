module

public import Demos.ATC.LightingExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Lighting

open Wasm

file_theorems atcLighting compiled "../../build/verified/atcLighting.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcLighting.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcLighting_file
  exact ⟨atcLighting_file, atcLighting_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcLighting_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Lighting
