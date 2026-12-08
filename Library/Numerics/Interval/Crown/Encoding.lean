module

public import Library.Numerics.Interval.Crown.Program
public import Library.Numerics.Interval.Relaxation.Encoding
public import Library.Numerics.Interval.AffineForms.Encoding
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding

@[expose] public section

namespace Library.Numerics.Interval.Crown

instance : LeanExe.Pipeline.Flat Back (UInt64 × Float × Array Float) :=
  ⟨fun v => (v.status, v.d, v.p)⟩

end Library.Numerics.Interval.Crown
