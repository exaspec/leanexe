module

public import Library.Numerics.Fourier.Fft.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-fft` writes `build/verified/fft.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Fourier.Fft.File

file_theorems fft compiled "../../../../build/verified/fft.wasm" from compiled.bytes

end Library.Numerics.Fourier.Fft.File
