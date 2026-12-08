module

public import Library.Numerics.Interval.Relaxation.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.Interval.Relaxation

instance : LeanExe.Pipeline.Flat Relax (UInt64 × Float × Float × Float × Float) :=
  ⟨fun r => (r.status, r.aL, r.bL, r.aU, r.bU)⟩

end Library.Numerics.Interval.Relaxation
