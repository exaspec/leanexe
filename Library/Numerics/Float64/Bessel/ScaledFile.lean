module

public import Library.Numerics.Float64.Bessel.ScaledCompiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

namespace Library.Numerics.Float64.Bessel.ScaledFile

file_theorems besselscaled scaledCompiled "../../../../build/verified/besselscaled.wasm"
  from scaledCompiled.bytes

end Library.Numerics.Float64.Bessel.ScaledFile
