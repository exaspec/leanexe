module

public import Library.Numerics.Burgers.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-burgers` writes `build/verified/burgers.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Burgers.File

file_theorems burgers compiled "../../../build/verified/burgers.wasm" from compiled.bytes

end Library.Numerics.Burgers.File
