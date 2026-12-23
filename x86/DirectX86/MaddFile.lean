import DirectX86.Madd
import DirectX86.SelectedProof
import DirectX86.CompiledRegister
import LeanExe.Pipeline.FileBytes

/-! An unconditional compiler-to-object equality. The image check covers
all bytes of the text, including code outside the register body. -/

namespace LeanExe.X86.Madd
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Runtime Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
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

/-- All paths from the actual linked entry. The register tree requires
two words immediately below the five-word local allocation. -/
theorem linked_call :
    Object.compileObject wasm = .ok obj.contents ∧
    ∃ pos, locate obj exe .code = some pos ∧
      RejectsLinked exe pos 185 40 80 ∧ RunsRegister exe pos 40 80 body source 0 := by
  obtain ⟨exactObj, pos, off, loc, entry, _, _, _, _, _, _, reject, complete⟩ :=
    files.compiled_register (by decide +kernel) image (i := 0) (fn := fn) rfl Madd.selected
  change some 0 = some off at entry
  cases entry
  have bytes : readWord obj.text 34 = 40 := by decide +kernel
  have funds : readWord obj.text 1 = 80 := by decide +kernel
  change RejectsLinked exe pos 185 (readWord obj.text 34) (readWord obj.text 1) at reject
  change RunsRegister exe pos (readWord obj.text 34) (readWord obj.text 1) body source 0 at complete
  rw [bytes, funds] at reject complete
  exact ⟨exactObj, pos, loc, reject, complete⟩

open _root_.X86 _root_.X86.User _root_.X86.Demo LeanExe.X86.Dispatch

/-- All arguments and scratch values, including arithmetic overflow. -/
theorem native_madd :
    Object.compileObject wasm = .ok obj.contents ∧
    ∃ pos, locate obj exe .code = some pos ∧
    ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start m : Nat}
      {sp base p q balance low : U64} {caller words scratch tmp : Slot.Words},
      MappedCall exe pos 185 40 5 X a v start m sp base p q balance caller words scratch →
      Temporaries exe pos 185 2 X v start m sp base p q low tmp →
      Budget.restartSafe X.config → 80 ≤ balance.toNat → 3 ≤ m →
      Reaches X (Copy.Success X a v (caller 2).toBitVec p q balance low sp m words
        (words 0 * words 1 + words 2)) 37 a v := by
  obtain ⟨exactObj, pos, loc, _, _, complete⟩ := linked_call
  refine ⟨exactObj, pos, loc, ?_⟩
  intro X a v start m sp base p q balance low caller words scratch tmp layout temp policy funds room
  exact (complete words).2 layout temp policy funds room (by omega)

#print axioms linked_call
#print axioms native_madd

end LeanExe.X86.Madd
