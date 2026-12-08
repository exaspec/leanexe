module

public import Library.Numerics.Heat.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.Heat

instance : LeanExe.Pipeline.Flat Result (UInt64 × Float × Float × Float × Float) :=
  ⟨fun r => (r.status, r.resid, r.init, r.side, r.bound)⟩

end Library.Numerics.Heat
