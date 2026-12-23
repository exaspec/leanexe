import DirectX86.PackedImage
import Verified.Examples.WasiReadAll

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace LeanExe.X86.CopyFile
open LeanExe.X86.Link LeanExe.X86.Native

def objectFile : Disk :=
  ⟨file_nat% "build/x86/commands/copy.o", file_size% "build/x86/commands/copy.o"⟩

run_cmd
  checkDecoder (Lean.mkIdent `image) (Lean.mkIdent `objectFile)
    objectFile.text (objectFile.entries.getD #[])

run_cmd
  Packed.checkCompilation (Lean.mkIdent `image) (Lean.mkIdent `objectFile)
    (Lean.mkIdent `Verified.Examples.WasiReadAll.command.module)
    Verified.Examples.WasiReadAll.command.module

#print axioms image_scan
#print axioms image

end LeanExe.X86.CopyFile
