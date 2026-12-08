module

public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalginflatedmidrad` writes
`build/verified/liblinalginflatedmidrad.wasm`: the file holds `encode compiled.module`, and it
decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Inflated.MidRad.File

file_theorems liblinalginflatedmidrad compiled "../../../../../build/verified/liblinalginflatedmidrad.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Inflated.MidRad.File
