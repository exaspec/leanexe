module

public import Library.Numerics.Integration.Simpson.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libsimpson` writes `build/verified/libsimpson.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Integration.Simpson.File

file_theorems libsimpson compiled "../../../../build/verified/libsimpson.wasm" from compiled.bytes

end Library.Numerics.Integration.Simpson.File
