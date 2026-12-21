module

public import Demos.ATC.VortexExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Vortex

open Wasm

file_theorems atcVortex compiled "../../build/verified/atcVortex.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcVortex.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcVortex_file
  exact ⟨atcVortex_file, atcVortex_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcVortex_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Vortex
