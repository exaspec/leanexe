module

public import Demos.ATC.IcingExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Icing

open Wasm

file_theorems atcIcing compiled "../../build/verified/atcIcing.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcIcing.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcIcing_file
  exact ⟨atcIcing_file, atcIcing_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcIcing_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Icing
