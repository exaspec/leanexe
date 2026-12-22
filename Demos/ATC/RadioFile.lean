module

public import Demos.ATC.RadioExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Radio

open Wasm

file_theorems atcRadio compiled "../../build/verified/atcRadio.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcRadio.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcRadio_file
  exact ⟨atcRadio_file, atcRadio_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcRadio_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Radio
