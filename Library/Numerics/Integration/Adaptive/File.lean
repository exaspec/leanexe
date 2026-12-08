module

public import Library.Numerics.Integration.Adaptive.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libadaptive` writes `build/verified/libadaptive.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Integration.Adaptive.File

file_theorems libadaptive compiled "../../../../build/verified/libadaptive.wasm" from compiled.bytes

end Library.Numerics.Integration.Adaptive.File
