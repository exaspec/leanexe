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

def countsBounds := binary_file% "../../build/mem-bounds/histogram.wasm"
def countsLoops := binary_file% "../../build/mem-loops/histogram.wasm"
def countsAlias := binary_file% "../../build/mem-alias/histogram.wasm"
def countsAdvanced := binary_file% "../../build/mem-advanced/histogram.wasm"

-- No further arithmetic call site matches in either renderer.
theorem sameHistogram :
    (binary_file% "../../build/mem-ranges/histogram.wasm") = countsAdvanced ∧
    (binary_file% "../../build/mem-smallest/histogram.wasm") = countsAdvanced := ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem fastHistogramFile : OptimizedFile Histogram.compiled.module countsAdvanced := by
  exact advancedFile (by decide +kernel) Histogram.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

private theorem relateHistogram {output : ByteArray}
    (file : OptimizedFile Histogram.compiled.module output) :
    Files Demos.RandomHistogram.renderSpec Histogram.length
    Demos.RandomHistogram.compiled.render.bound countsIn output := by
  obtain ⟨m, decode, eq⟩ := file
  refine ⟨_, m, ?_, decode, Histogram.certificate.transfer eq⟩
  obtain ⟨bytes, locals⟩ := Demos.RandomHistogram.compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

theorem histogram : Files Demos.RandomHistogram.renderSpec Histogram.length
    Demos.RandomHistogram.compiled.render.bound countsIn counts :=
  relateHistogram histogramFile

set_option maxHeartbeats 2200000 in
theorem aliasHistogram : Files Demos.RandomHistogram.renderSpec Histogram.length
    Demos.RandomHistogram.compiled.render.bound countsIn countsAlias := by
  apply relateHistogram
  exact aliasFile (by decide +kernel) Histogram.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

theorem advancedHistogram : Files Demos.RandomHistogram.renderSpec Histogram.length
    Demos.RandomHistogram.compiled.render.bound countsIn countsAdvanced :=
  relateHistogram fastHistogramFile

set_option maxHeartbeats 1000000 in
theorem boundsHistogram : Files Demos.RandomHistogram.renderSpec Histogram.length
    Demos.RandomHistogram.compiled.render.bound countsIn countsBounds := by
  apply relateHistogram
  exact rewrittenFile checkedBounds (by decide +kernel) Histogram.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

set_option maxHeartbeats 1000000 in
theorem loopsHistogram : Files Demos.RandomHistogram.renderSpec Histogram.length
    Demos.RandomHistogram.compiled.render.bound countsIn countsLoops := by
  apply relateHistogram
  exact rewrittenFile prepare (by decide +kernel) Histogram.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

def picksIn := binary_file% "../../build/mem-lines/choice-source.wasm"
def picks := binary_file% "../../build/mem-opt/choice.wasm"

theorem choiceFile : OptimizedFile Choice.compiled.module picks := by
  exact optimizedFile (by decide +kernel) Choice.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

def picksBounds := binary_file% "../../build/mem-bounds/choice.wasm"
def picksLoops := binary_file% "../../build/mem-loops/choice.wasm"
def picksAlias := binary_file% "../../build/mem-alias/choice.wasm"
def picksAdvanced := binary_file% "../../build/mem-advanced/choice.wasm"

theorem sameChoice :
    (binary_file% "../../build/mem-ranges/choice.wasm") = picksAdvanced ∧
    (binary_file% "../../build/mem-smallest/choice.wasm") = picksAlias := ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem fastChoiceFile : OptimizedFile Choice.compiled.module picksAdvanced := by
  exact advancedFile (by decide +kernel) Choice.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

private theorem relateChoice {output : ByteArray}
    (file : OptimizedFile Choice.compiled.module output) :
    Encoded Choice.Shared picksIn output := by
  obtain ⟨m, decode, eq⟩ := file
  refine ⟨_, m, ?_, decode, Choice.certificate.transfer eq⟩
  obtain ⟨bytes, locals⟩ := Demos.RandomChoice.compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

theorem choice : Encoded Choice.Shared picksIn picks :=
  relateChoice choiceFile

set_option maxHeartbeats 2200000 in
theorem aliasChoice : Encoded Choice.Shared picksIn picksAlias := by
  apply relateChoice
  exact aliasFile (by decide +kernel) Choice.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

theorem advancedChoice : Encoded Choice.Shared picksIn picksAdvanced :=
  relateChoice fastChoiceFile

set_option maxHeartbeats 1000000 in
theorem boundsChoice : Encoded Choice.Shared picksIn picksBounds := by
  apply relateChoice
  exact rewrittenFile checkedBounds (by decide +kernel) Choice.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

set_option maxHeartbeats 1000000 in
theorem loopsChoice : Encoded Choice.Shared picksIn picksLoops := by
  apply relateChoice
  exact rewrittenFile prepare (by decide +kernel) Choice.compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

#print axioms aliasHistogram
#print axioms aliasChoice
#print axioms sameHistogram
#print axioms sameChoice
#print axioms loopsHistogram
#print axioms loopsChoice
#print axioms boundsHistogram
#print axioms boundsChoice
#print axioms advancedHistogram
#print axioms advancedChoice
#print axioms histogram
#print axioms choice

end OptimizedLines
