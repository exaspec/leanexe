import DirectX86.PackedImage
import DirectX86.StateObject

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace LeanExe.X86.StateModule
open LeanExe.X86.Link LeanExe.X86.Native

run_cmd
  Packed.checkCompilation (Lean.mkIdent `image) (Lean.mkIdent `obj)
    (Lean.mkIdent `sample) sample

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  (files.compile_iff (by decide +kernel)).mpr ⟨image_entries, image_entries_eq, image⟩

#print axioms image
#print axioms exact_object

end LeanExe.X86.StateModule
