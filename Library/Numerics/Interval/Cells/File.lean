module

public import Library.Numerics.Interval.Cells.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libcells` writes `build/verified/libcells.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Interval.Cells.File

file_theorems libcells compiled "../../../../build/verified/libcells.wasm" from compiled.bytes

end Library.Numerics.Interval.Cells.File
