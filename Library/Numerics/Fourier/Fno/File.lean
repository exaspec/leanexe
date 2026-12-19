module

public import Library.Numerics.Fourier.Fno.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-fno` writes `build/verified/fno.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Fourier.Fno.File

file_theorems fno compiled "../../../../build/verified/fno.wasm" from compiled.bytes

end Library.Numerics.Fourier.Fno.File
