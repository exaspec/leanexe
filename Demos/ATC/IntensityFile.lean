module

public import Demos.ATC.IntensityExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Intensity

open Wasm

file_theorems atcIntensity compiled "../../build/verified/atcIntensity.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcIntensity.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcIntensity_file
  exact ⟨atcIntensity_file, atcIntensity_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcIntensity_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Intensity
