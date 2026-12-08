module

public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalginflatedmatmul` writes
`build/verified/liblinalginflatedmatmul.wasm`: the file holds `encode compiled.module`, and it
decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Inflated.MatMul.File

file_theorems liblinalginflatedmatmul compiled "../../../../../build/verified/liblinalginflatedmatmul.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Inflated.MatMul.File
