import DirectX86.PackedImage
import DirectX86.SumFpObject
import Demos.RunningSumFp.Module

set_option Elab.async false
set_option maxRecDepth 400000
set_option maxHeartbeats 24000000

namespace LeanExe.X86.SumFpFile
open LeanExe.X86.Native

run_cmd
  Packed.checkCompilation (Lean.mkIdent `image) (Lean.mkIdent `objectFile)
    (Lean.mkIdent `Demos.RunningSumFp.module) Demos.RunningSumFp.module

#print axioms image

end LeanExe.X86.SumFpFile
