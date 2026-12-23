import DirectX86.ScoreBase

/-! Compare the whole generated text, entry offsets and relocation tables. -/

namespace LeanExe.X86.Score
open LeanExe.X86.Native

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 8000000

theorem draft : generated source =
    some (obj.text.data.toList, table.toList, labels.toList, links.toList) := by
  apply eq_of_beq
  decide +kernel

#print axioms draft
end LeanExe.X86.Score
