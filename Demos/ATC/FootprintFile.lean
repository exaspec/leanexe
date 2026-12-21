module

public import Demos.ATC.FootprintExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Footprint

open Wasm

file_theorems atcFootprint compiled "../../build/verified/atcFootprint.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcFootprint.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcFootprint_file
  exact ⟨atcFootprint_file, atcFootprint_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcFootprint_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Footprint
