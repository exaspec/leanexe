import Verified.Memory.Histogram
import Verified.Memory.Choice
import LeanExe.Pipeline.FileBytes

/-! Check the actual inputs and outputs of the standalone rewrite.
Neither execution tests nor a checked template alone suffice. -/

open Verified.Memory.Lines LeanExe.Pipeline

namespace RenderFiles

set_option maxRecDepth 100000

def counts := binary_file% "../../build/mem-lines/histogram-source.wasm"
def countsOut := binary_file% "../../build/mem-lines/histogram.wasm"

theorem histogram :
    Files Demos.RandomHistogram.renderSpec Histogram.length
      Demos.RandomHistogram.compiled.render.bound counts countsOut := by
  refine ⟨_, _, ?_, ?_, Histogram.certificate⟩
  · obtain ⟨bytes, locals⟩ := Demos.RandomHistogram.compiled.encoded
    exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))
  · obtain ⟨bytes, locals⟩ := Histogram.compiled.encoded
    exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

def picks := binary_file% "../../build/mem-lines/choice-source.wasm"
def picksOut := binary_file% "../../build/mem-lines/choice.wasm"

theorem choice :
    Files Demos.RandomChoice.renderSpec Demos.RandomChoice.textSize
      Demos.RandomChoice.compiled.render.bound picks picksOut := by
  refine ⟨_, _, ?_, ?_, Choice.certificate⟩
  · obtain ⟨bytes, locals⟩ := Demos.RandomChoice.compiled.encoded
    exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))
  · obtain ⟨bytes, locals⟩ := Choice.compiled.encoded
    exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

#print axioms histogram
#print axioms choice
#print axioms Verified.Memory.Lines.writeLine_eq
#print axioms Histogram.compiled.writeLine.bound_eq
#print axioms Choice.compiled.writeLine.bound_eq
#print axioms Histogram.callSpec
#print axioms Choice.callSpec
#print axioms Histogram.render_bound
#print axioms Histogram.savings
#print axioms Choice.savings
#print axioms LeanExe.Optimization.Pass.sound

end RenderFiles
