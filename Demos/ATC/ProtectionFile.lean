module

public import Demos.ATC.ProtectionExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Protection

open Wasm

file_theorems atcProtection compiled "../../build/verified/atcProtection.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcProtection.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcProtection_file
  exact ⟨atcProtection_file, atcProtection_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcProtection_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Protection
