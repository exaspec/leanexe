module

public import Library.Numerics.Heat.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-heat` writes `build/verified/heat.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Heat.File

file_theorems heat compiled "../../../build/verified/heat.wasm" from compiled.bytes

end Library.Numerics.Heat.File
