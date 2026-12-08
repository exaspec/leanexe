module

public import Library.Numerics.Interval.Jets.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.Interval.Jets

open Library.Numerics.Interval

instance : LeanExe.Pipeline.Flat Jet2 (Interval × Interval × Interval) :=
  ⟨fun j => (j.val, j.d1, j.d2)⟩

instance : LeanExe.Pipeline.Flat JetVec
    (UInt64 × Array Float × Array Float × Array Float × Array Float × Array Float × Array Float) :=
  ⟨fun v => (v.status, v.vlo, v.vhi, v.d1lo, v.d1hi, v.d2lo, v.d2hi)⟩

end Library.Numerics.Interval.Jets
