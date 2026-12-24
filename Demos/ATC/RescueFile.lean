module

public import Demos.ATC.RescueExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Rescue.Words

open Wasm

file_theorems atcRescue compiled "../../build/verified/atcRescue.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file's bytes nest as deep as the file is long, so the kernel checks this statement under
the recursion limit that `file_theorems` sets for its own theorems. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcRescue.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcRescue_file
  exact ⟨atcRescue_file, atcRescue_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcRescue_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Rescue.Words
