module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalgaffine` writes `build/verified/liblinalgaffine.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Interval.Affine.File

file_theorems liblinalgaffine compiled "../../../../../build/verified/liblinalgaffine.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Interval.Affine.File
