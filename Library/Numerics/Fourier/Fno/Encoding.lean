module

public import Library.Numerics.Fourier.Fno.Program
public import Library.Numerics.Interval.Jets.Encoding

@[expose] public section

namespace Library.Numerics.Fourier.Fno

instance : LeanExe.Pipeline.Flat FnoState (UInt64 × UInt64 × Array Float × Array Float ×
    Array Float × Array Float × Array Float × Array Float) :=
  ⟨fun s => (s.status, s.off, s.vlo, s.vhi, s.d1lo, s.d1hi, s.d2lo, s.d2hi)⟩

end Library.Numerics.Fourier.Fno
