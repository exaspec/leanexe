import DirectX86.ExportRule
import DirectX86.ObjectCalls
import DirectX86.LinearPass
import DirectX86.VerifiedCoverage
import DirectX86.PureFiles
import DirectX86.MutableSumFile

/-! Exercise all three automatic paths and the boundary at a nested
call. Reuse the same object and link proofs as the ordinary compiler. -/

namespace LeanExe.X86
open LeanExe.X86.Native LeanExe.X86.Link

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000

theorem Madd.verified_object : Object.compileVerified Madd.wasm = .ok Madd.obj.contents :=
  Object.verified_of_pure Madd.certified_object.1

theorem Det.verified_object : Object.compileVerified Det.wasm = .ok Det.obj.contents :=
  Object.verified_of_pure Det.certified_object.1

namespace MutableSum

theorem object_call :
    64 + obj.text.size ≤ obj.size ∧ ImageCall source obj.text #[0] obj 64 0 fn := by
  obtain ⟨m, im, parse, _, built, fit, each⟩ := Object.verified_disk_calls certified
  have equal := Except.ok.inj (parse.symm.trans decoded)
  subst m
  have same := Except.ok.inj (built.symm.trans image)
  subst im
  dsimp only at fit each
  exact ⟨fit, each 0 fn rfl⟩

theorem compiler_pass :
    ∃ b a, (generate source 4096).run (initialBuilder source) = .ok ((), b) ∧
      checkedLink b #[0] = .ok obj.text ∧ LinearPass source ⟨obj.text, #[0]⟩ 0 fn b a := by
  obtain ⟨m, im, _, b, parse, _, built, _, _, gen, _, linked, _, each⟩ :=
    Object.verified_passes certified
  rw [decoded] at parse
  cases parse
  rw [image] at built
  cases built
  obtain ⟨a, pass⟩ := (each 0 fn rfl).2.1 (by decide +kernel)
  exact ⟨b, a, gen, linked, pass⟩

def kept : Wasm.Function :=
  {fn with body := [.localGet 0, .localGet 1, .addI64, .localTee 0, .drop, .nop, .localGet 0]}

/-- A second source with the identical 12-instruction body. -/
theorem kept_body : Slot.WordFlow source kept 5 2 4 12 code :=
  Slot.Linear.validate_ok source (fn := kept) (n := 5) (a := ⟨1, code, 4, 12⟩) (by decide +kernel)

end MutableSum

namespace DetPlus

theorem wrapper_rejected (im : Image) :
    ∀ exports, im.verifyCalls {source with exports} = false := by
  intro exports
  apply Image.rejects_unsupported (i := 1) (fn := wrapper) (bad := .call 0)
  · rfl
  · rfl
  · simp [wrapper]
  · rfl

theorem needs_nested_proof (out : ByteArray) : Object.compileVerified wasm ≠ .ok out := by
  intro accepted
  have all := (Object.compileVerified_iff.mp accepted).2 source _ decoded image
  have bad : Image.verifyCalls ⟨obj.text, #[0,305]⟩ source = false :=
    wrapper_rejected _ source.exports
  rw [bad] at all
  contradiction

theorem checked_inner : ∃ code, locate obj exe .code = some code ∧
    CorrectAt source obj exe #[0,305] code 0 Det.fn := by
  obtain ⟨entries, code, _, loc, built, calls⟩ :=
    files.checked_calls (by decide +kernel) exact_object
  rw [image] at built
  cases built
  exact ⟨code, loc, calls 0 Det.fn rfl (by decide +kernel)⟩

end DetPlus

#print axioms Madd.verified_object
#print axioms Det.verified_object
#print axioms MutableSum.object_call
#print axioms MutableSum.compiler_pass
#print axioms MutableSum.kept_body
#print axioms DetPlus.wrapper_rejected
#print axioms DetPlus.needs_nested_proof
#print axioms DetPlus.checked_inner


/- The same machine continuation rule on all three compiler paths. -/
open LeanExe.X86.Slot

theorem Madd.export_rule :
    ExportRule Madd.wasm Madd.source Madd.obj Madd.exe "madd" Madd.fn id
      (fun w : Words => w 0 * w 1 + w 2) := by
  obtain ⟨_, found, _, _, _, _, extra, run⟩ := Madd.correct
  refine Madd.files.verified_export (by decide +kernel) Madd.verified_object found rfl ?_
  intro w
  exact ⟨extra, (run (w 0) (w 1) (w 2)).2⟩

theorem Det.export_rule :
    ExportRule Det.wasm Det.source Det.obj Det.exe "det" Det.fn id
      (fun w : Words => w 0 * w 3 - w 1 * w 2) := by
  refine Det.files.verified_export (i := 0) (by decide +kernel) Det.verified_object rfl rfl ?_
  intro w
  exact ⟨0, Det.run (w 0) (w 1) (w 2) (w 3)⟩

theorem MutableSum.export_rule :
    ExportRule MutableSum.wasm MutableSum.source MutableSum.obj MutableSum.exe "step" MutableSum.fn
      (fun x : UInt64 × UInt64 => pairWords x.1 x.2) (fun x => x.1 + x.2) :=
  MutableSum.files.verified_export (i := 0) (by decide +kernel) MutableSum.certified rfl rfl
    (fun x => MutableSum.step x.1 x.2)

#print axioms Madd.export_rule
#print axioms Det.export_rule
#print axioms MutableSum.export_rule

end LeanExe.X86
