module

public import Library.Numerics.Poisson.Rectangle.Checker.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libpoisson2` writes `build/verified/libpoisson2.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Poisson.Rectangle.Checker.File

file_theorems libpoisson2 compiled "../../../../../build/verified/libpoisson2.wasm" from compiled.bytes

end Library.Numerics.Poisson.Rectangle.Checker.File
