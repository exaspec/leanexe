module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalgcontraction` writes
`build/verified/liblinalgcontraction.wasm`: the file holds `encode compiled.module`, and it decodes
to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction.File

file_theorems liblinalgcontraction compiled "../../../../../build/verified/liblinalgcontraction.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Interval.Contraction.File
