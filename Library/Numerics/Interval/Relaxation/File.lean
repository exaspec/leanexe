module

public import Library.Numerics.Interval.Relaxation.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-librelax` writes `build/verified/librelax.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Interval.Relaxation.File

file_theorems librelax compiled "../../../../build/verified/librelax.wasm" from compiled.bytes

end Library.Numerics.Interval.Relaxation.File
