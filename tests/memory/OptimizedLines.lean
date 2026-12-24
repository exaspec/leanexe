module

public import Verified.Examples.Lines.Optimize
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Read the original compiler output and final optimized bytes. Retain the
two-ended allocation contract without assuming the intermediate file. -/

namespace OptimizedLines

open LeanExe.Pipeline LeanExe.Optimization Verified.Memory Verified.Memory.Lines

set_option maxRecDepth 100000

def countsIn := binary_file% "../../build/mem-lines/histogram-source.wasm"
def counts := binary_file% "../../build/mem-opt/histogram.wasm"

theorem histogramFile : OptimizedFile Histogram.compiled.module counts := by
  exact optimizedFile (by decide +kernel) Histogram.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

theorem histogram : Files Demos.RandomHistogram.renderSpec Histogram.length
    Demos.RandomHistogram.compiled.render.bound countsIn counts := by
  obtain ⟨m, decode, eq⟩ := histogramFile
  refine ⟨_, m, ?_, decode, Histogram.certificate.transfer eq⟩
  obtain ⟨bytes, locals⟩ := Demos.RandomHistogram.compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

def picksIn := binary_file% "../../build/mem-lines/choice-source.wasm"
def picks := binary_file% "../../build/mem-opt/choice.wasm"

theorem choiceFile : OptimizedFile Choice.compiled.module picks := by
  exact optimizedFile (by decide +kernel) Choice.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

theorem choice : Encoded Choice.Shared picksIn picks := by
  obtain ⟨m, decode, eq⟩ := choiceFile
  refine ⟨_, m, ?_, decode, Choice.certificate.transfer eq⟩
  obtain ⟨bytes, locals⟩ := Demos.RandomChoice.compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

#print axioms histogram
#print axioms choice

end OptimizedLines
