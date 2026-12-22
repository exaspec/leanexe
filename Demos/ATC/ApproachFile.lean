module

public import Demos.ATC.ApproachExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Approach

open Wasm

file_theorems atcApproach compiled "../../build/verified/atcApproach.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The emitted file holds the encoding of the compiled module, decodes to it, and is a valid
binary, and that module meets `Interface`, `Behavior`, and `Series`.  The literal of the file's
bytes nests as deep as the file is long, which the kernel checks under the raised `maxRecDepth`
that the file theorems also use. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcApproach.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcApproach_file
  exact ⟨atcApproach_file, atcApproach_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcApproach_file, interface, behavior, series_calls,
    ⟨compiled.module, enc, interface, behavior, series_calls⟩⟩

#print axioms artifact

end Demos.ATC.Approach
