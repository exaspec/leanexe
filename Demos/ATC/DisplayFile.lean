module

public import Demos.ATC.DisplayExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Display

open Wasm

file_theorems atcDisplay compiled "../../build/verified/atcDisplay.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcDisplay.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcDisplay_file
  exact ⟨atcDisplay_file, atcDisplay_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcDisplay_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Display
