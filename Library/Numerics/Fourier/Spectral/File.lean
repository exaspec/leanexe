module

public import Library.Numerics.Fourier.Spectral.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-spectral` writes `build/verified/spectral.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Fourier.Spectral.File

file_theorems spectral compiled "../../../../build/verified/spectral.wasm" from compiled.bytes

end Library.Numerics.Fourier.Spectral.File
