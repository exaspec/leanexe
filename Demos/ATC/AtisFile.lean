module

public import Demos.ATC.AtisExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Atis

open Wasm

file_theorems atcAtis compiled "../../build/verified/atcAtis.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcAtis.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcAtis_file
  exact ⟨atcAtis_file, atcAtis_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcAtis_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Atis
