module

public import DirectX86.VerifiedProof

/-! Inclusion of the expression-only mode and per-definition
compositional rules for ordinary modules with partial coverage. -/

@[expose] public section

namespace LeanExe.X86.Slot.Linear

theorem analyze_unsupported {bad : Wasm.Instruction} (miss : parse bad = none)
    {p : Wasm.Program} (mem : bad ∈ p) (k n h : Nat) : analyze k n h p = none := by
  induction p generalizing h with
  | nil => contradiction
  | cons i p ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [analyze, miss]
    · simp [analyze, ih tail]

#print axioms analyze_unsupported

end LeanExe.X86.Slot.Linear

namespace LeanExe.X86.Native
open LeanExe.X86.Slot

/-- A definition outside both expression paths with an unsupported instruction
rules out every image, regardless of whether the function is exported. -/
theorem Image.rejects_unsupported {m : Wasm.Module} {i : Nat} {fn : Wasm.Function}
    (lookup : m.funcs[i]? = some fn) (outside : hasCallProof m i fn = false)
    {bad : Wasm.Instruction} (mem : bad ∈ fn.body) (miss : Linear.parse bad = none)
    (im : Image) : im.verifyCalls m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have one := (Image.verifyCalls_iff.mp ok).2 i fn lookup
  have no (n : Nat) : Linear.validate fn n = none := by
    simp [Linear.validate, Linear.analyze_unsupported miss mem]
  simp [Image.verifyCall, outside, no] at one

#print axioms Image.rejects_unsupported

theorem Object.verified_of_pure {src obj : ByteArray}
    (ok : compilePure src = .ok obj) : compileVerified src = .ok obj := by
  obtain ⟨ordinary, all⟩ := compilePure_iff.mp ok
  refine compileVerified_iff.mpr ⟨ordinary, ?_⟩
  intro m im decoded _
  obtain ⟨empty, every⟩ := all m decoded
  refine Image.verifyCalls_iff.mpr ⟨empty, ?_⟩
  intro i fn lookup
  have known : hasCallProof m i fn = true :=
    List.all_eq_true.mp every (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr lookup)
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
