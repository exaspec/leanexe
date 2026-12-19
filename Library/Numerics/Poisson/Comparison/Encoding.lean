module

public import Library.Numerics.Poisson.Comparison.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.Poisson.Comparison

instance : LeanExe.Pipeline.Flat Report (UInt64 × UInt64 × Float × Float × Float) :=
  ⟨fun r => (r.status, r.node, r.bound, r.nodal, r.residual)⟩

end Library.Numerics.Poisson.Comparison
