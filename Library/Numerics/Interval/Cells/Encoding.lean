module

public import Library.Numerics.Interval.Cells.Program
public import Library.Numerics.Interval.Encoding

@[expose] public section

namespace Library.Numerics.Interval.Cells

instance : LeanExe.Pipeline.Flat Enclosure (UInt64 × Float × Float) :=
  ⟨fun e => (e.status, e.lo, e.hi)⟩

instance : LeanExe.Pipeline.Flat CellEnclosures (UInt64 × Array Float × Array Float) :=
  ⟨fun r => (r.status, r.lo, r.hi)⟩

instance : LeanExe.Pipeline.Flat Spread (UInt64 × Float) :=
  ⟨fun r => (r.status, r.value)⟩

end Library.Numerics.Interval.Cells
