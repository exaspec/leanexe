module

public import Library.Numerics.Fourier.Lift.Program
public import Library.Numerics.Fourier.Spectral.Encoding
public import Library.Numerics.Integration.Fourier.Encoding
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding

@[expose] public section

namespace Library.Numerics.Fourier.Lift

instance : LeanExe.Pipeline.Flat NodeVal
    (UInt64 × Float × Float × Float × Float × Float × Float × Float × Float) :=
  ⟨fun v => (v.status, v.lo0, v.w0, v.lo1, v.w1, v.lo2, v.w2, v.lo3, v.w3)⟩

end Library.Numerics.Fourier.Lift
