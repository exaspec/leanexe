import DirectX86.MixedSum
import DirectX86.ControlSimulation
import DirectX86.ImageProof
import LeanExe.Pipeline.FileBytes

/-! Identify the three files and prove the result for every pair of input words. -/

set_option Elab.async false

open X86 X86.Demo
open X86.User hiding Image
namespace LeanExe.X86.MixedSum
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000

def wasm := binary_file% "../../build/x86/mixed-sum/step.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/mixed-sum/step.o", file_size% "build/x86/mixed-sum/step.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/mixed-sum/sum", file_size% "build/x86/mixed-sum/sum"⟩

theorem decoded : Encoding.decode wasm = .ok source := by
  apply Encoding.decode_encode
  · intro f mem
    have eq : f = fn := List.mem_singleton.mp mem
    subst f
    decide +kernel
  · exact LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

#print axioms decoded

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts wasm source obj exe :=
  artifacts decoded linked (by decide +kernel)

#print axioms files

theorem image : compile source = .ok ⟨obj.text, #[0]⟩ :=
  exact_image (by decide +kernel)

#print axioms image

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  files.exact (by decide +kernel) image

#print axioms exact_object

def compiled : Native.Image := ⟨obj.text, #[0]⟩

theorem certified : Object.compileChecked wasm = .ok obj.contents := by
  refine (Object.checked_eq decoded image).mpr ⟨exact_object, ?_⟩
  decide +kernel

theorem installed :
    ∃ pos, locate obj exe .code = some pos ∧
      Implements source compiled exe pos 0 fn .scalar .typed := by
  obtain ⟨_, entries, pos, tab, loc, calls⟩ :=
    files.checked_implements (by decide +kernel) certified
  have table : obj.entries = some #[0] := by decide +kernel
  rw [table] at tab
  cases tab
  have call : Implements source compiled exe pos 0 fn (storage source compiled 0 fn)
      (convention source compiled 0 fn) := calls 0 fn rfl
  have dead : compiled.verifyCall source 0 fn = false := by decide +kernel
  have mixed : Typed.mixed fn = true := by decide +kernel
  simp only [storage, convention, mixed, dead, Bool.not_false, Bool.and_self, ↓reduceIte] at call
  exact ⟨pos, loc, call⟩

theorem correct :
    Encoding.decode wasm = .ok source ∧ source.findExport "sum32" = some 0 ∧
    Object.compileObject wasm = .ok obj.contents ∧
    Object.compileChecked wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    ∃ code, locate obj exe .code = some code ∧
      let size := readWord obj.text 34
      let charge := readWord obj.text 1
      RejectsLinked exe code obj.text.size size charge ∧
      ∀ args, Typed.Source source 0 fn args (.i32 (answer args)) ∧
        ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
          {sp bp p q balance : U64} {caller scratch : Words},
          MappedCall exe code obj.text.size size (size/8) X a v start count sp bp p q
            balance caller args scratch →
          start+obj.text.size ≤ bp.toNat →
          (q.toNat + 8*count ≤ bp.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
          Budget.restartSafe X.config → charge ≤ balance.toNat → 2 ≤ count →
          ∀ {Q : IntRegs → MachineView → Prop},
            (∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance bp sp count
              args (answer args).toUInt64 b w → Path X Q b w) →
            Path X Q a v := by
  obtain ⟨code, loc, simulation⟩ := installed
  have installedFrame := simulation
  obtain ⟨off, entry, reject, _⟩ := installedFrame
  change some 0 = some off at entry
  cases entry
  refine ⟨decoded, rfl, exact_object, certified, files, code, loc, reject, ?_⟩
  intro args
  refine ⟨eval args, ?_⟩
  intro X a v start count sp bp p q balance caller scratch init below vec policy paid room Q next
  have src := eval args 0 (source.initialStore : Store Unit) {} []
  rw [List.append_nil] at src
  exact simulation.then_scalar (off := 0) (base := start) (args := args) rfl
    src init below vec policy paid room (by omega) next

#print axioms certified
#print axioms installed
#print axioms correct

end LeanExe.X86.MixedSum
