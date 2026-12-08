module

public import Library.Numerics.LinearAlgebra.Inflated.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalginflated` writes `build/verified/liblinalginflated.wasm`: the
file holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Inflated.File

file_theorems liblinalginflated compiled "../../../../build/verified/liblinalginflated.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Inflated.File
