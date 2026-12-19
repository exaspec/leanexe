import DirectX86.MutableSumObject

/-! The ordinary stack compiler's linked step for every input and prefix.
The host supplies each call and handles decimal I/O. -/

namespace LeanExe.X86.MutableSum
open LeanExe.X86.Link LeanExe.X86.Native

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem installed : ∃ pos, locate obj exe .code = some pos ∧
    CorrectAt source obj exe #[0] pos 0 fn :=
  files.flow_call image (i := 0) rfl general.1 flow (by decide +kernel)

#print axioms installed

theorem all_calls : Calls source obj exe true :=
  (files.verified_calls (by decide +kernel) certified).2

#print axioms all_calls

theorem running_sum :
    Object.compileObject wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    source.findExport "step" = some 0 ∧
    (∃ pos, obj.entries = some #[0] ∧ locate obj exe .code = some pos ∧
      StreamAt source fn 0 obj exe #[0] pos (· + ·)) ∧
    ∀ (xs : List UInt64) i, i < xs.length →
      (Link.scan (· + ·) 0 xs)[i]? = some ((xs.take (i+1)).foldl (· + ·) 0) := by
  obtain ⟨entries, pos, table, loc, calls⟩ := all_calls
  have tbl : obj.entries = some #[0] := by decide +kernel
  rw [tbl] at table
  cases table
  have ok := calls 0 fn rfl rfl
  exact ⟨exact_object, files, rfl, ⟨pos, tbl, loc, ok.stream rfl step⟩,
    WordSum.prefix_sum 0⟩

#print axioms running_sum

end LeanExe.X86.MutableSum
