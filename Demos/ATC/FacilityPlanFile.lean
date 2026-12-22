module

public import Demos.ATC.FacilityPlanExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.FacilityPlan

open Wasm

file_theorems atcFacilityPlan compiled "../../build/verified/atcFacilityPlan.wasm"
  from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file holds the bytes of the compiled module, which meets `Interface` and `Behavior`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcFacilityPlan.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcFacilityPlan_file
  exact ⟨atcFacilityPlan_file, atcFacilityPlan_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcFacilityPlan_file, interface, behavior,
    ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.FacilityPlan
