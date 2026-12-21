module

public import Demos.ATC.LandingExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Landing

open Wasm

file_theorems atcLanding compiled "../../build/verified/atcLanding.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcLanding.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcLanding_file
  exact ⟨atcLanding_file, atcLanding_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcLanding_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Landing
