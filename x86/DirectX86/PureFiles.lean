import DirectX86.Backend
import DirectX86.MaddFile
import DirectX86.DetFile
import DirectX86.DetPlusFile

/-! Positive examples for both automatic paths, and an example needing
a separate proof of an out-of-line call. -/

namespace LeanExe.X86
open LeanExe.X86.Native

private theorem certify {src obj : ByteArray} {m : Wasm.Module}
    (decoded : Wasm.Encoding.decode src = .ok m)
    (ordinary : Object.compileObject src = .ok obj)
    (pure : m.imports = []) (all : covered m = true) :
    Object.compilePure src = .ok obj ∧ Object.Contracts src obj true := by
  have result : Object.compilePure src = .ok obj := by
    refine Object.compilePure_iff.mpr ⟨ordinary, ?_⟩
    intro other found
    rw [decoded] at found
    cases found
    exact ⟨pure, all⟩
  exact ⟨result, (Object.compilePure_correct result).2⟩

namespace Madd

theorem certified_object :
    Object.compilePure wasm = .ok obj.contents ∧ Object.Contracts wasm obj.contents true :=
  certify decoded exact_object rfl (by decide +kernel)

end Madd

namespace Det

theorem certified_object :
    Object.compilePure wasm = .ok obj.contents ∧ Object.Contracts wasm obj.contents true :=
  certify decoded exact_object rfl (by decide +kernel)

end Det

namespace DetPlus

/-- This is a limit of automatic recognition. DetPlus.native_call
discharges the same program's nested calls with a separate proof. -/
theorem needs_composition (out : ByteArray) :
    Object.compilePure wasm ≠ .ok out := by
  intro accepted
  have h := (Object.compilePure_iff.mp accepted).2 source decoded
  exact (by decide +kernel : covered source ≠ true) h.2

end DetPlus

#print axioms Madd.certified_object
#print axioms Det.certified_object
#print axioms DetPlus.needs_composition

end LeanExe.X86
