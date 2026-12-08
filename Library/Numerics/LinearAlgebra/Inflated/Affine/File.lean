module

public import Library.Numerics.LinearAlgebra.Inflated.Affine.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalginflatedaffine` writes
`build/verified/liblinalginflatedaffine.wasm`: the file holds `encode compiled.module`, and it
decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Inflated.Affine.File

file_theorems liblinalginflatedaffine compiled "../../../../../build/verified/liblinalginflatedaffine.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Inflated.Affine.File
