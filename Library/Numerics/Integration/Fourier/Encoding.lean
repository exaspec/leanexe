module

public import Library.Numerics.Integration.Fourier.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.Integration.Fourier

instance : LeanExe.Pipeline.Flat Coefficients
    (UInt64 × Array Float × Array Float × Array Float × Array Float) :=
  ⟨fun v => (v.status, v.relo, v.rehi, v.imlo, v.imhi)⟩

end Library.Numerics.Integration.Fourier
