module

public import Demos.ATC.SharedExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Shared

open Wasm

file_theorems atcShared compiled "../../build/verified/atcShared.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcShared.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcShared_file
  exact ⟨atcShared_file, atcShared_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcShared_file, interface, behavior, series, ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Shared
