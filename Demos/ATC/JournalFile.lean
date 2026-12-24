module

public import Demos.ATC.JournalExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Journal

open Wasm

file_theorems atcJournal compiled "../../build/verified/atcJournal.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The emitted file holds the encoding of the compiled module, decodes to it, and is a valid
binary, and that module meets `Interface`, `Behavior`, `Series`, and `Compare`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcJournal.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Compare compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m ∧ Compare m) bytes := by
  have enc := Encoding.encode_correct _ _ atcJournal_file
  exact ⟨atcJournal_file, atcJournal_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcJournal_file, interface, behavior, series_calls, compare_module,
    ⟨compiled.module, enc, interface, behavior, series_calls, compare_module⟩⟩

#print axioms artifact

end Demos.ATC.Journal
