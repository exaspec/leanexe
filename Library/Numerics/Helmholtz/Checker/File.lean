module

public import Library.Numerics.Helmholtz.Checker.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libhelmholtz` writes `build/verified/libhelmholtz.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Helmholtz.Checker.File

file_theorems libhelmholtz compiled "../../../../build/verified/libhelmholtz.wasm" from compiled.bytes

end Library.Numerics.Helmholtz.Checker.File
