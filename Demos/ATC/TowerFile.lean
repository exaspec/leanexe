module

public import Demos.ATC.Reserve
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Tower

open Wasm

file_theorems atcTower compiled "../../build/verified/atcTower.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The statement holds the file's bytes, a term nested as deep as the file is long, which the
kernel checks under the limit that `file_theorems` raises for its own theorems. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcTower.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcTower_file
  exact ⟨atcTower_file, atcTower_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcTower_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Tower

namespace Demos.ATC.Reserve

open Wasm

set_option maxRecDepth 100000 in
/-- The file `atcTower.wasm` holds the bytes of a module with the tower module's interface, whose
exports `survey` and `reply` are functions 25 and 26, and whose calls meet `ConsoleCalls` for
every input list from empty words, in every host environment and store. -/
theorem file_console :
    let bytes := binary_file% "../../build/verified/atcTower.wasm"
    Encoding.Represents
      (fun m => Tower.Interface m ∧ ∀ env store inputs, ConsoleCalls m env store inputs) bytes :=
  ⟨Tower.compiled.module, Encoding.encode_correct _ _ Tower.atcTower_file, Tower.interface,
    fun env store inputs => console_calls env store inputs⟩

#print axioms file_console

end Demos.ATC.Reserve
