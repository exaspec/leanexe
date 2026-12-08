module

public import Library.Numerics.Trajectory.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-trajectory` writes `build/verified/trajectory.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Trajectory.File

file_theorems trajectory compiled "../../../build/verified/trajectory.wasm" from compiled.bytes

end Library.Numerics.Trajectory.File
