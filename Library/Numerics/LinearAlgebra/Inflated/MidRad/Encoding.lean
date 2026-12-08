module

public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Inflated.MidRad

instance : LeanExe.Pipeline.Flat MREntry (UInt64 × Float × Float × Float × Float) :=
  ⟨fun e => (e.status, e.lo, e.hi, e.mid, e.rad)⟩

instance : LeanExe.Pipeline.Flat MRMat
    (UInt64 × Array Float × Array Float × Array Float × Array Float) :=
  ⟨fun v => (v.status, v.lo, v.hi, v.mid, v.rad)⟩

end Library.Numerics.LinearAlgebra.Inflated.MidRad
