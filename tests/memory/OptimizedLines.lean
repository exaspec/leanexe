module

public import Verified.Memory.Transfer
public import Verified.Examples.Lines.Histogram
public import Verified.Examples.Lines.Choice
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Check the final bytes after the allocation pass followed by local
instruction optimization. Both renderers retain the smaller heap bounds. -/

namespace OptimizedLines

open LeanExe.Pipeline Verified Verified.Memory Verified.Memory.Lines

set_option maxRecDepth 100000

def counts := binary_file% "../../build/mem-opt/histogram.wasm"

theorem histogramFile : OptimizedFile Histogram.compiled.module counts := by
  exact optimizedFile (by decide +kernel) Histogram.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

theorem histogram :
    ∃ m, Wasm.Encoding.decode counts = .ok m ∧
      ({name := "render", funcIdx := 9} : Wasm.Export) ∈ m.exports ∧
      CallSpec m [] 9 Demos.RandomHistogram.renderSpec
        (fun xs => Verified.Bytes.allocationCost (Histogram.length xs).toNat) := by
  obtain ⟨m, decode, eq⟩ := histogramFile
  refine ⟨m, decode, ?_, eq.callSpec Histogram.callSpec⟩
  have exports := congrArg Wasm.Module.exports eq.metadata
  change m.exports = Histogram.compiled.module.exports at exports
  rw [exports]
  decide +kernel

def picks := binary_file% "../../build/mem-opt/choice.wasm"

theorem choiceFile : OptimizedFile Choice.compiled.module picks := by
  exact optimizedFile (by decide +kernel) Choice.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

theorem choice :
    ∃ m, Wasm.Encoding.decode picks = .ok m ∧
      ({name := "render", funcIdx := 9} : Wasm.Export) ∈ m.exports ∧
      CallSpec m [] 9 Demos.RandomChoice.renderSpec
        (fun xs => Verified.Bytes.allocationCost (Demos.RandomChoice.textSize xs).toNat) := by
  obtain ⟨m, decode, eq⟩ := choiceFile
  refine ⟨m, decode, ?_, eq.callSpec Choice.callSpec⟩
  have exports := congrArg Wasm.Module.exports eq.metadata
  change m.exports = Choice.compiled.module.exports at exports
  rw [exports]
  decide +kernel

#print axioms histogram
#print axioms choice

end OptimizedLines
