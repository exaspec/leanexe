module

public import Library.Numerics.Interval.AffineForms.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.Interval.AffineForms

instance : LeanExe.Pipeline.Flat FormVec (UInt64 × Array Float × Array Float × Array Float) :=
  ⟨fun v => (v.status, v.c, v.g, v.r)⟩

end Library.Numerics.Interval.AffineForms
