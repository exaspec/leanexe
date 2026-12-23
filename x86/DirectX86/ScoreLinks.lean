import DirectX86.ScoreDraft
import DirectX86.ScoreScan

/-! Check the installed jump targets and direct-call candidates. -/

set_option Elab.async false

namespace LeanExe.X86.Score
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 8000000

theorem patches : patchesOK obj.text table marks labels links = true := by
  decide +kernel

#print axioms patches

theorem calls : directCallsOK obj.text marks table = true :=
  directCalls_of_candidates (xs := []) (by decide +kernel) rfl

#print axioms calls

end LeanExe.X86.Score
