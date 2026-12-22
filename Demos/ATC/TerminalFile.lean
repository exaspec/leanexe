module

public import Demos.ATC.TerminalExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Terminal

open Wasm

file_theorems atcTerminal compiled "../../build/verified/atcTerminal.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The emitted file holds the encoding of the compiled module, decodes to it, and is a valid
binary, and that module meets `Interface`, `Behavior`, and `Histories`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcTerminal.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Histories compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Histories m) bytes := by
  have enc := Encoding.encode_correct _ _ atcTerminal_file
  exact ⟨atcTerminal_file, atcTerminal_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcTerminal_file, interface, behavior,
    histories, ⟨compiled.module, enc, interface, behavior, histories⟩⟩

#print axioms artifact

end Demos.ATC.Terminal
