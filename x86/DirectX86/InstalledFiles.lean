import DirectX86.PureFiles
import DirectX86.ExecutionWindow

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

theorem Madd.all_calls :
    ∃ entries code, Madd.obj.entries = some entries ∧ locate Madd.obj Madd.exe .code = some code ∧
      ∀ i fn, Madd.source.funcs[i]? = some fn →
        CorrectAt Madd.source Madd.obj Madd.exe entries code i fn :=
  (Madd.files.all_calls (by decide +kernel) Madd.certified_object.1).2

theorem Det.all_calls :
    ∃ entries code, Det.obj.entries = some entries ∧ locate Det.obj Det.exe .code = some code ∧
      ∀ i fn, Det.source.funcs[i]? = some fn →
        CorrectAt Det.source Det.obj Det.exe entries code i fn :=
  (Det.files.all_calls (by decide +kernel) Det.certified_object.1).2

/-- The callee can be used by CorrectAt.window even though the enclosing
module requires an out-of-line call and fails the all-functions test. -/
theorem DetPlus.inner_call :
    ∃ entries code, DetPlus.obj.entries = some entries ∧
      locate DetPlus.obj DetPlus.exe .code = some code ∧
      CorrectAt DetPlus.source DetPlus.obj DetPlus.exe entries code 0 Det.fn := by
  obtain ⟨entries, code, table, loc, run⟩ := DetPlus.installed_calls.calls
  exact ⟨entries, code, table, loc, run 0 Det.fn rfl (by decide +kernel)⟩

#print axioms Madd.installed_calls
#print axioms Det.installed_calls
#print axioms DetPlus.installed_calls
#print axioms Madd.all_calls
#print axioms Det.all_calls
#print axioms DetPlus.inner_call

end LeanExe.X86
