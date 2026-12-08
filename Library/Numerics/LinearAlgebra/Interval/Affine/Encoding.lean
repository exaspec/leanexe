module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Interval.Affine

instance : LeanExe.Pipeline.Flat IntervalVec (UInt64 × Array Float × Array Float) :=
  ⟨fun v => (v.status, v.lo, v.hi)⟩

end Library.Numerics.LinearAlgebra.Interval.Affine
