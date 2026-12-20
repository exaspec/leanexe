module

public import Library.Numerics.Poisson.Comparison.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libpoissoncmp` writes `build/verified/libpoissoncmp.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Poisson.Comparison.File

file_theorems libpoissoncmp compiled "../../../../build/verified/libpoissoncmp.wasm" from compiled.bytes

end Library.Numerics.Poisson.Comparison.File
