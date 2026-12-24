module

public import Demos.ATC.RetentionExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Retention

open Wasm

file_theorems atcRetention compiled "../../build/verified/atcRetention.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The emitted file holds the encoding of the compiled module, decodes to it, and is a valid
binary, and that module meets `Interface`, `Behavior`, and `Rows`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcRetention.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Rows compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Rows m) bytes := by
  have enc := Encoding.encode_correct _ _ atcRetention_file
  exact ⟨atcRetention_file, atcRetention_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcRetention_file, interface, behavior, rows,
    ⟨compiled.module, enc, interface, behavior, rows⟩⟩

#print axioms artifact

end Demos.ATC.Retention
