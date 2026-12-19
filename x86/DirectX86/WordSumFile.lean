import DirectX86.WordSumObject
import DirectX86.WordStream

/-! Every prefix of an arbitrary word stream. The host handles
framing and supplies each next machine call. -/

namespace LeanExe.X86.WordSum
open LeanExe.X86.Link LeanExe.X86.Native

set_option maxRecDepth 100000

theorem running_sum :
    Object.compilePure wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    source.findExport "step" = some 0 ∧
    (∃ entries code, obj.entries = some entries ∧ locate obj exe .code = some code ∧
      StreamAt source fn 0 obj exe entries code (· + ·)) ∧
    ∀ (xs : List UInt64) i, i < xs.length →
      (Link.scan (· + ·) 0 xs)[i]? = some ((xs.take (i+1)).foldl (· + ·) 0) := by
  exact ⟨certified, files, rfl, stream_of_compilation files (by decide +kernel) certified,
    prefix_sum 0⟩

#print axioms running_sum

end LeanExe.X86.WordSum
