module

public import Library.Numerics.Poisson.Learned.Program
public import Library.Numerics.Poisson.Comparison.Encoding
public import Library.Numerics.Fourier.Lift.Encoding
public import Library.Numerics.Interval.Jets.Encoding

@[expose] public section

namespace Library.Numerics.Poisson.Learned

open Library.Numerics.Interval.Jets

instance : LeanExe.Pipeline.Flat LiftCell (UInt64 × Jet2 × Jet2 × Jet2 × Jet2) :=
  ⟨fun r => (r.status, r.c0, r.c1, r.c2, r.c3)⟩

instance : LeanExe.Pipeline.Flat Enclosed
    (UInt64 × Array Float × Array Float × Array Float × Array Float × Array Float × Array Float) :=
  ⟨fun d => (d.status, d.aLo, d.aHi, d.dLo, d.dHi, d.vLo, d.vHi)⟩

end Library.Numerics.Poisson.Learned
