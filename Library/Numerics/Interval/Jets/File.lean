module

public import Library.Numerics.Interval.Jets.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libjets` writes `build/verified/libjets.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Interval.Jets.File

file_theorems libjets compiled "../../../../build/verified/libjets.wasm" from compiled.bytes

end Library.Numerics.Interval.Jets.File
