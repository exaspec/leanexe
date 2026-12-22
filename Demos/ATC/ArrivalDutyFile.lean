module

public import Demos.ATC.ArrivalDutyExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.ArrivalDuty.Words

open Wasm

file_theorems atcArrivalDuty compiled "../../build/verified/atcArrivalDuty.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file's bytes nest as deep as the file is long, so the kernel checks this statement under
the recursion limit that `file_theorems` sets for its own theorems. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcArrivalDuty.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ TriggerAdvisory compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ TriggerAdvisory m) bytes := by
  have enc := Encoding.encode_correct _ _ atcArrivalDuty_file
  exact ⟨atcArrivalDuty_file, atcArrivalDuty_file_decode, enc, Encoding.encode_valid _ _
    compiled.validity atcArrivalDuty_file, interface, behavior, trigger_advisory,
    ⟨compiled.module, enc, interface, behavior, trigger_advisory⟩⟩

#print axioms artifact

end Demos.ATC.ArrivalDuty.Words
