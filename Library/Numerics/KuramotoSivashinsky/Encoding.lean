module

public import Library.Numerics.KuramotoSivashinsky.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.KuramotoSivashinsky

instance : LeanExe.Pipeline.Flat Result (UInt64 × Float × Float × Float × Float) :=
  ⟨fun r => (r.status, r.resid, r.init, r.growth, r.bound)⟩

end Library.Numerics.KuramotoSivashinsky
