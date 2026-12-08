module

public import Library.Numerics.Integration.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libintegration` writes `build/verified/libintegration.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Integration.File

file_theorems libintegration compiled "../../../build/verified/libintegration.wasm" from compiled.bytes

end Library.Numerics.Integration.File
