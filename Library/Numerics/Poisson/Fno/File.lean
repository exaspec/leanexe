module

public import Library.Numerics.Poisson.Fno.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libpoissonfno` writes `build/verified/libpoissonfno.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Poisson.Fno.File

file_theorems libpoissonfno compiled "../../../../build/verified/libpoissonfno.wasm" from
  compiled.bytes

end Library.Numerics.Poisson.Fno.File
