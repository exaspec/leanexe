module

public import Library.Numerics.Helmholtz.Checker.Program
public import Library.Numerics.Interval.Cells.Encoding

@[expose] public section

namespace Library.Numerics.Helmholtz.Checker

instance : LeanExe.Pipeline.Flat HReport (UInt64 × Float × Float × Float × Float × Float) :=
  ⟨fun r => (r.status, r.bound, r.residual, r.jump0, r.jump1, r.gain)⟩

end Library.Numerics.Helmholtz.Checker
