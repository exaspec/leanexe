import DirectX86.PackedImage
import DirectX86.SumObject
import Demos.RunningSum.Module

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

namespace LeanExe.X86.SumFile
open LeanExe.X86.Native

run_cmd
  Packed.checkCompilation (Lean.mkIdent `image) (Lean.mkIdent `objectFile)
    (Lean.mkIdent `Demos.RunningSum.module) Demos.RunningSum.module

#print axioms image

end LeanExe.X86.SumFile
