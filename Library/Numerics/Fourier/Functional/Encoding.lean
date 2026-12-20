module

public import Library.Numerics.Fourier.Functional.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.Fourier.Functional

/-- The twelve words of an input, in the order of its fields. -/
instance : LeanExe.Pipeline.Flat Input
    (Float × Float × Float × Float × Float × Float × Float × Float × Float × Float × Float ×
      Float) :=
  ⟨fun x => (x.zlo, x.zhi, x.b, x.w, x.r, x.a, x.c, x.d, x.p, x.q0, x.q1, x.q2)⟩

end Library.Numerics.Fourier.Functional
