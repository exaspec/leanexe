module

public import Library.Numerics.LinearAlgebra.TanhNet.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalgtanhnet` writes `build/verified/liblinalgtanhnet.wasm`: the
file holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.TanhNet.File

file_theorems liblinalgtanhnet compiled "../../../../build/verified/liblinalgtanhnet.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.TanhNet.File
