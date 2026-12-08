module

public import Library.Numerics.LinearAlgebra.Interval.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalginterval` writes `build/verified/liblinalginterval.wasm`: the
file holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Interval.File

file_theorems liblinalginterval compiled "../../../../build/verified/liblinalginterval.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Interval.File
