module

public import Demos.ATC.HabitatExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Habitat

open Wasm

file_theorems atcHabitat compiled "../../build/verified/atcHabitat.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The emitted file holds the encoding of the compiled module, decodes to it, and is a valid
binary, and that module meets `Interface`, `Behavior`, and `Folds`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcHabitat.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Folds compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Folds m) bytes := by
  have enc := Encoding.encode_correct _ _ atcHabitat_file
  exact ⟨atcHabitat_file, atcHabitat_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcHabitat_file, interface, behavior, folds,
    ⟨compiled.module, enc, interface, behavior, folds⟩⟩

#print axioms artifact

end Demos.ATC.Habitat
