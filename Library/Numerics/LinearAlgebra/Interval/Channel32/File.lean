module

public import Library.Numerics.LinearAlgebra.Interval.Channel32.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalgchannel32` writes `build/verified/liblinalgchannel32.wasm`:
the file holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32.File

file_theorems liblinalgchannel32 compiled "../../../../../build/verified/liblinalgchannel32.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Interval.Channel32.File
