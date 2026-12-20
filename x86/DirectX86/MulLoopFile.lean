import DirectX86.MulLoop
import DirectX86.ControlCompiler
import DirectX86.ImageProof
import LeanExe.Pipeline.FileBytes

/-! An arbitrary UInt64 trip count, from the decoded file to the linked
function's return address. The source proof supplies termination. -/

set_option Elab.async false

open X86 X86.User X86.Demo
namespace LeanExe.X86.MulLoop
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop
open LeanExe.X86.Dispatch Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 8000000

def wasm := binary_file% "../../build/x86/mul-loop/mul.wasm"
def obj : Disk :=
  ⟨file_nat% "build/x86/mul-loop/mul.o", file_size% "build/x86/mul-loop/mul.o"⟩
def exe : Disk :=
  ⟨file_nat% "build/x86/mul-loop/mul", file_size% "build/x86/mul-loop/mul"⟩

theorem decoded : Encoding.decode wasm = .ok source := by
  apply Encoding.decode_encode
  · intro f mem
    have eq : f = fn := List.mem_singleton.mp mem
    subst f
    decide +kernel
  · exact LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

theorem files : Artifacts wasm source obj exe :=
  artifacts decoded linked (by decide +kernel)

theorem image : compile source = .ok ⟨obj.text, #[0]⟩ :=
  exact_image (by decide +kernel)

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  files.exact (by decide +kernel) image

theorem certified : Object.compileChecked wasm = .ok obj.contents := by
  refine (Object.checked_eq decoded image).mpr ⟨exact_object, ?_⟩
  decide +kernel

theorem installed : ∃ code, locate obj exe .code = some code ∧
    PathCall source obj.text #[0] exe code 0 fn := by
  obtain ⟨_, entries, code, table, loc, calls⟩ :=
    files.checked_executions (by decide +kernel) certified
  have entry : obj.entries = some #[0] := by decide +kernel
  rw [entry] at table
  cases table
  have call := calls 0 fn rfl
  have plain : (Control.callParts fn.body).isSome = false := rfl
  have simple : Control.usesRoute source fn = false := by decide +kernel
  have directGraph : Control.recursive source fn = false := by decide +kernel
  simp only [Image.contract, show Typed.useScalar source fn = false by decide, directGraph, simple, Image.nested, plain, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at call
  exact ⟨code, loc, call.stack native_path⟩

def answer (ws : Words) : UInt64 := ws 2 + ws 0 * ws 1

theorem result (ws : Words) : WordResult source 0 3 ws (answer ws) :=
  ⟨(ws 0).toNat+2, fun fuel st host =>
    MulLoop.run st host (fuel+(ws 0).toNat) (ws 0) (ws 1) (ws 2) (by omega)⟩

theorem correct :
    Encoding.decode wasm = .ok source ∧ source.findExport "mulLoop" = some 0 ∧
    Object.compileObject wasm = .ok obj.contents ∧
    Object.compileChecked wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    ∃ code, locate obj exe .code = some code ∧
      let size := readWord obj.text 34
      let charge := readWord obj.text 1
      RejectsLinked exe code obj.text.size size charge ∧
      ∀ args, WordResult source 0 3 args (answer args) ∧
        Continues source 0 3 args (answer args) ∧
        ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
          {sp base p q balance : U64} {caller scratch : Words},
          MappedCall exe code obj.text.size size (size/8) X a v start count sp base p q
            balance caller args scratch →
          Budget.restartSafe X.config → charge ≤ balance.toNat → 3 ≤ count →
          ∀ {Q : IntRegs → MachineView → Prop},
            (∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance base sp count
              args (answer args) b w → Path X Q b w) →
            Path X Q a v := by
  obtain ⟨code, loc, off, entry, _, _, reject, execute⟩ := installed
  change some 0 = some off at entry
  cases entry
  change RejectsLinked exe code obj.text.size (readWord obj.text 34) (readWord obj.text 1) at reject
  refine ⟨decoded, rfl, exact_object, certified, files, code, loc, reject, ?_⟩
  intro args
  have src := result args
  refine ⟨src, src.continues (fn := fn) rfl rfl rfl, ?_⟩
  intro X a v start count sp base p q balance caller scratch init policy paid room Q next
  obtain ⟨fuel, enough⟩ := src
  exact (execute (args := args) (enough 0 (source.initialStore : Store Unit) {})
    init policy paid room (by omega)).bind next

#print axioms decoded
#print axioms image
#print axioms exact_object
#print axioms certified
#print axioms installed
#print axioms result
#print axioms correct

end LeanExe.X86.MulLoop
