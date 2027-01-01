module

public import TestSupport.Numerical.Program
public import Verified.Reflect.Command

@[expose] public section

namespace Performance.Numerical

open Demos.Gpt32

set_option verified_compile.alignedNative true in
verified_compile compiled := [expArray32, embed32, Performance.Numerical.layerNorm32,
  Performance.Numerical.linear32, append32, scores32, headMax32, headSum32, probs32, mix32,
  Library.Numerics.LinearAlgebra.Binary32.add32, geluArray32, logits32]

#print axioms compiled.layerNorm32.trapFree
#print axioms compiled.linear32.trapFree

end Performance.Numerical
