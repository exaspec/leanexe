import DirectX86.DiskAccess

set_option Elab.async false
set_option maxRecDepth 400000
set_option maxHeartbeats 24000000

namespace LeanExe.X86.SumFpFile
open LeanExe.X86.Link LeanExe.X86.Native

def objectFile : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp.o", file_size% "build/x86/commands/sumfp.o"⟩

run_cmd do
  let bytes ← IO.FS.readBinFile "build/x86/commands/sumfp.o"
  checkDecoder (Lean.mkIdent `image) (Lean.mkIdent `objectFile)
    (bytes.extract 64 (64 + objectFile.length 1)) (objectFile.entries.getD #[])

#print axioms image_scan
#print axioms image_text_eq
#print axioms image_entries_eq

end LeanExe.X86.SumFpFile
