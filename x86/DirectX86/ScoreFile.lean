import DirectX86.ScoreImage
import DirectX86.ExportRule

/-! Link the all-input result to the ordinary compiler output, including
both private callees and the frame of the exported function. -/

set_option Elab.async false

namespace LeanExe.X86.Score
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000

theorem certified : Object.compileVerified wasm = .ok obj.contents := by
  refine Object.compileVerified_iff.mpr ⟨exact_object, ?_⟩
  intro m im parse built
  rw [decoded] at parse
  cases parse
  rw [image] at built
  cases built
  decide +kernel

theorem export_rule :
    ExportRule wasm source obj exe "score" score id
      (fun w : Words => answer (w 0) (w 1)) := by
  refine files.verified_export (i := 2) (by decide +kernel) certified rfl rfl ?_
  intro words
  refine ⟨63, ?_⟩
  intro α fuel st host
  rw [← register_arguments]
  exact Score.run (Register.args 2 words) fuel st host

#print axioms decoded
#print axioms image
#print axioms exact_object
#print axioms certified
#print axioms export_rule

end LeanExe.X86.Score
