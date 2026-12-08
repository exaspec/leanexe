module

public import Library.Numerics.Integration.Fourier.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libfouriercoeff` writes `build/verified/libfouriercoeff.wasm`: the
file holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Integration.Fourier.File

file_theorems libfouriercoeff compiled "../../../../build/verified/libfouriercoeff.wasm" from compiled.bytes

end Library.Numerics.Integration.Fourier.File
