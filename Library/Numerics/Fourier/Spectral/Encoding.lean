module

public import Library.Numerics.Fourier.Spectral.Program
public import Library.Numerics.Interval.Jets.Encoding

@[expose] public section

namespace Library.Numerics.Fourier.Spectral

open Library.Numerics.Interval.Jets

instance : LeanExe.Pipeline.Flat SpectralJet (Jet2 × Jet2) := ⟨fun s => (s.re, s.im)⟩

end Library.Numerics.Fourier.Spectral
