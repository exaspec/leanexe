module

public import Verified.Examples.Modes
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-modes_nested` writes `build/verified/modes_nested.wasm`: the file
holds `encode Modes.nestedCompiled.module`, and it decodes to the module of
`Modes.nestedCompiled.bytes`. -/

namespace Verified.Examples.ModesNestedFile

file_theorems modesNested Modes.nestedCompiled "../../build/verified/modes_nested.wasm"
  from Modes.nestedCompiled.bytes

end Verified.Examples.ModesNestedFile
