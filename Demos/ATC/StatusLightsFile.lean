module

public import Demos.ATC.StatusLightsExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.StatusLights

open Wasm

file_theorems atcStatusLights compiled "../../build/verified/atcStatusLights.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcStatusLights.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcStatusLights_file
  exact ⟨atcStatusLights_file, atcStatusLights_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcStatusLights_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.StatusLights
