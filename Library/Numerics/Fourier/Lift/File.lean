module

public import Library.Numerics.Fourier.Lift.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-fourierlift` writes `build/verified/fourierlift.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Fourier.Lift.File

file_theorems fourierlift compiled "../../../../build/verified/fourierlift.wasm" from compiled.bytes

end Library.Numerics.Fourier.Lift.File
