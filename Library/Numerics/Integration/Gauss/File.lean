module

public import Library.Numerics.Integration.Gauss.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libgausslegendre` writes `build/verified/libgausslegendre.wasm`: the
file holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Integration.Gauss.File

file_theorems libgausslegendre compiled "../../../../build/verified/libgausslegendre.wasm" from compiled.bytes

end Library.Numerics.Integration.Gauss.File
