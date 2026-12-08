module

public import Library.Numerics.Poisson.Checker.Program
public import Library.Numerics.Interval.Cells.Encoding

@[expose] public section

namespace Library.Numerics.Poisson.Checker

instance : LeanExe.Pipeline.Flat Report (UInt64 × Float × Float × Float) :=
  ⟨fun r => (r.status, r.bound, r.residual, r.boundary)⟩

end Library.Numerics.Poisson.Checker
