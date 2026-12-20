module

public import Library.Numerics.Fourier.Layer.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-fourierlayer` writes `build/verified/fourierlayer.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Fourier.Layer.File

file_theorems fourierlayer compiled "../../../../build/verified/fourierlayer.wasm" from compiled.bytes

end Library.Numerics.Fourier.Layer.File
