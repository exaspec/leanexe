module

public import Library.Numerics.Interval.Crown.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libcrown` writes `build/verified/libcrown.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Interval.Crown.File

file_theorems libcrown compiled "../../../../build/verified/libcrown.wasm" from compiled.bytes

end Library.Numerics.Interval.Crown.File
