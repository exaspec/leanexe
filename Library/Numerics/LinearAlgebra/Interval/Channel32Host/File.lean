module

public import Library.Numerics.LinearAlgebra.Interval.Channel32Host.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblinalgchannel32host` writes
`build/verified/liblinalgchannel32host.wasm`: the file holds `encode compiled.module`, and it
decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32Host.File

file_theorems liblinalgchannel32host compiled "../../../../../build/verified/liblinalgchannel32host.wasm" from compiled.bytes

end Library.Numerics.LinearAlgebra.Interval.Channel32Host.File
