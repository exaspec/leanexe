module

public import Library.Numerics.Poisson.Network.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libpoissonnet` writes `build/verified/libpoissonnet.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Poisson.Network.File

file_theorems libpoissonnet compiled "../../../../build/verified/libpoissonnet.wasm" from compiled.bytes

end Library.Numerics.Poisson.Network.File
