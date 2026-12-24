module

public import Demos.ATC.BriefingExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Briefing

open Wasm

file_theorems atcBriefing compiled "../../build/verified/atcBriefing.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcBriefing.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcBriefing_file
  exact ⟨atcBriefing_file, atcBriefing_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcBriefing_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Briefing
