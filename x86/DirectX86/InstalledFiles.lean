import DirectX86.PureFiles
import DirectX86.InstalledContracts

/-! Use the object equality and the link certificate. No explicit
function layout, compiler image or register selection is supplied. -/

namespace LeanExe.X86
open LeanExe.X86.Link

theorem Madd.installed_calls : LinkedContracts Madd.source Madd.obj Madd.exe true :=
  Madd.files.pure (by decide +kernel) Madd.certified_object.1

theorem Det.installed_calls : LinkedContracts Det.source Det.obj Det.exe true :=
  Det.files.pure (by decide +kernel) Det.certified_object.1

/-- The automatic rule still gives a complete call for the inner
determinant and a frame for the wrapper. DetPlus.native_call handles
both frames and the live operand across the call. -/
theorem DetPlus.installed_calls : LinkedContracts DetPlus.source DetPlus.obj DetPlus.exe false :=
  DetPlus.files.ordinary (by decide +kernel) DetPlus.exact_object

#print axioms Madd.installed_calls
#print axioms Det.installed_calls
#print axioms DetPlus.installed_calls

end LeanExe.X86
