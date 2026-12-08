module

public import Library.Numerics.Poisson.Checker.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libpoisson` writes `build/verified/libpoisson.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Poisson.Checker.File

file_theorems libpoisson compiled "../../../../build/verified/libpoisson.wasm" from compiled.bytes

end Library.Numerics.Poisson.Checker.File
