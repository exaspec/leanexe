module

public import Library.Numerics.Interval.AffineForms.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libforms` writes `build/verified/libforms.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Interval.AffineForms.File

file_theorems libforms compiled "../../../../build/verified/libforms.wasm" from compiled.bytes

end Library.Numerics.Interval.AffineForms.File
