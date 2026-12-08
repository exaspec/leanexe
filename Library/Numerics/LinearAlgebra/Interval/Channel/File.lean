module

public import Library.Numerics.LinearAlgebra.Interval.Channel.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalgchannel` writes `build/verified/liblinalgchannel.wasm`: the
file holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Interval.Channel.File

file_theorems liblinalgchannel compiled "../../../../../build/verified/liblinalgchannel.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Interval.Channel.File
