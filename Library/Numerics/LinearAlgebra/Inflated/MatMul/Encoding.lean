module

public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Inflated.MatMul

instance : LeanExe.Pipeline.Flat Entry (UInt64 × Float × Float × Float × Float) :=
  ⟨fun e => (e.status, e.lo, e.hi, e.mag, e.err)⟩

instance : LeanExe.Pipeline.Flat IntervalMat
    (UInt64 × Array Float × Array Float × Array Float × Array Float) :=
  ⟨fun v => (v.status, v.lo, v.hi, v.mag, v.err)⟩

end Library.Numerics.LinearAlgebra.Inflated.MatMul
