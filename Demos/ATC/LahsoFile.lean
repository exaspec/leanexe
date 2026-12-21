module

public import Demos.ATC.LahsoExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Lahso

open Wasm

file_theorems atcLahso compiled "../../build/verified/atcLahso.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcLahso.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcLahso_file
  exact ⟨atcLahso_file, atcLahso_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcLahso_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Lahso
