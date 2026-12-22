module

public import Demos.ATC.LedgerExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Ledger.Words

open Wasm

file_theorems atcLedger compiled "../../build/verified/atcLedger.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file's bytes nest as deep as the file is long, so the kernel checks this statement under
the recursion limit that `file_theorems` sets for its own theorems. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcLedger.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    HostSeries compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m ∧ HostSeries m) bytes := by
  have enc := Encoding.encode_correct _ _ atcLedger_file
  exact ⟨atcLedger_file, atcLedger_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcLedger_file, interface, behavior, series, hostSeries,
    ⟨compiled.module, enc, interface, behavior, series, hostSeries⟩⟩

#print axioms artifact

end Demos.ATC.Ledger.Words
