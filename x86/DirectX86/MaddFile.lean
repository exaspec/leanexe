import DirectX86.Madd
import DirectX86.SelectedProof
import DirectX86.ImageProof
import LeanExe.Pipeline.FileBytes

/-! An unconditional compiler-to-object equality. The image check covers
all bytes of the text, including code outside the register body. -/

namespace LeanExe.X86.Madd
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Runtime Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def wasm := binary_file% "../../build/x86/madd/madd.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/madd/madd.o", file_size% "build/x86/madd/madd.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/madd/madd", file_size% "build/x86/madd/madd"⟩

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

theorem linked_body :
    ∃ pos, locate obj exe .code = some pos ∧
      ContainsBody #[0] (exe.bytes pos (obj.length 1)) 0 fn body := by
  obtain ⟨pos, found, same⟩ := linked.1.bytes
  refine ⟨pos, found, ?_⟩
  obtain ⟨im, hi, located, _⟩ := Object.compiled_body decoded exact_object
    (i := 0) (fn := fn) rfl (t := body) Madd.selected
  obtain ⟨im', _, hi', _, _, text, _⟩ := Object.compiled_payload decoded exact_object
  rw [image] at hi hi'
  cases hi
  cases hi'
  rw [text, Disk.text, List.toList_data_toByteArray] at located
  change obj.bytes (obj.offset 1) (obj.length 1) = exe.bytes pos (obj.length 1) at same
  rw [show obj.offset 1 = 64 by decide +kernel] at same
  rw [← same]
  exact located

/-- The exact compiler output, the linked body and the word result for
all inputs. The register continuation starts after the parameter loads. -/
theorem correct :
    Encoding.decode wasm = .ok source ∧ source.findExport "madd" = some 0 ∧
    Object.compileObject wasm = .ok obj.contents ∧
    ∃ pos, locate obj exe .code = some pos ∧
      ContainsBody #[0] (exe.bytes pos (obj.length 1)) 0 fn body ∧
      ∃ extra : Nat, ∀ a b c : UInt64,
        Runtime.Computes body.code (args a b c) (a * b + c) ∧
        ∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
          Wasm.run (fuel + extra + 1) source 0 st [.i64 c, .i64 b, .i64 a] env =
            .Success [.i64 (a * b + c)] st := by
  obtain ⟨pos, found, located⟩ := linked_body
  have lower : lowerFunction source 0 3 = some body := by rfl
  obtain ⟨_, extra, run⟩ := lowerFunction_run lower
  refine ⟨decoded, rfl, exact_object, pos, found, located, extra, fun a b c => ?_⟩
  rw [← value a b c]
  exact ⟨computes body (args a b c), fun fuel st env => run (args a b c) fuel st env⟩

#print axioms exact_object
#print axioms correct

end LeanExe.X86.Madd
