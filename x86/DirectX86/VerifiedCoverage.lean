module

public import DirectX86.VerifiedProof

/-! Inclusion of the expression-only mode and per-definition
compositional rules for ordinary modules with partial coverage. -/

@[expose] public section

namespace LeanExe.X86.Native

theorem Object.verified_of_pure {src obj : ByteArray}
    (ok : compilePure src = .ok obj) : compileVerified src = .ok obj := by
  obtain ⟨ordinary, all⟩ := compilePure_iff.mp ok
  refine compileVerified_iff.mpr ⟨ordinary, ?_⟩
  intro m im decoded _
  obtain ⟨empty, every⟩ := all m decoded
  refine (Bool.and_eq_true _ _).mpr ⟨List.isEmpty_iff.mpr empty, List.all_eq_true.mpr ?_⟩
  rintro ⟨fn, i⟩ mem
  have known : hasCallProof m i fn = true := List.all_eq_true.mp every (fn, i) mem
  simp [Image.verifyCall, known]

#print axioms Object.verified_of_pure

end LeanExe.X86.Native

namespace LeanExe.X86.Link
open LeanExe.X86.Native

theorem Artifacts.checked_calls {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (compiled : Object.compileObject src = .ok o.contents) :
    ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
      compile m = .ok ⟨o.text, entries⟩ ∧
      ∀ i fn, m.funcs[i]? = some fn →
        Image.verifyCall ⟨o.text, entries⟩ m i fn = true →
        CorrectAt m o e entries code i fn := by
  obtain ⟨entries, table, image⟩ := (files.compile_iff fits).mp compiled
  obtain ⟨_, _, code, _, _, _, _, loc, _, same, _⟩ := files.installed
  have len : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  rw [← len] at same
  exact ⟨entries, code, table, loc, image,
    fun _ _ lookup valid => (Image.call image same lookup valid).correct⟩

#print axioms Artifacts.checked_calls

end LeanExe.X86.Link
