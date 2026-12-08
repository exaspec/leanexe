module

public import Library.Numerics.Fourier.Bridge.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-fftbridge` writes `build/verified/fftbridge.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Fourier.Bridge.File

file_theorems fftbridge compiled "../../../../build/verified/fftbridge.wasm" from compiled.bytes

end Library.Numerics.Fourier.Bridge.File
