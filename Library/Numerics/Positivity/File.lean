module

public import Library.Numerics.Positivity.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-positivity` writes `build/verified/positivity.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Positivity.File

file_theorems positivity compiled "../../../build/verified/positivity.wasm" from compiled.bytes

end Library.Numerics.Positivity.File
