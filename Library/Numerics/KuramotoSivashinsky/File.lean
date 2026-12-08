module

public import Library.Numerics.KuramotoSivashinsky.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-ks` writes `build/verified/ks.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.KuramotoSivashinsky.File

file_theorems ks compiled "../../../build/verified/ks.wasm" from compiled.bytes

end Library.Numerics.KuramotoSivashinsky.File
