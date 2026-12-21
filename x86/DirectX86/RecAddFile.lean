import DirectX86.RecAddProof
import DirectX86.ControlSimulation
import DirectX86.RecAddObject
import DirectX86.RecAddValidity
import DirectX86.LinkedBodies
import LeanExe.Pipeline.FileBytes

/-! A recursive function, from the decoded file to the linked
function's return address. The source proof supplies termination. -/

set_option Elab.async false

open X86 X86.Demo
open X86.User hiding Image
namespace LeanExe.X86.RecAdd
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop
open LeanExe.X86.Dispatch Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 8000000

theorem execution : Execution.Implements source (linkedImage obj exe) :=
  Execution.Sim.linked files (by decide +kernel) recursive.validity exact_object (direct _)

private def compiled : Image := ⟨obj.text, #[0]⟩

-- Check the section witness independently against the object. Literal
-- bytes avoid reconstructing the entire section during each read.
private def text := binary_file% "../../build/x86/rec-add/text.bin"
private def candidate : Image := ⟨text, #[0]⟩

private theorem same : compiled = candidate := by
  have eq : obj.text = text := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change ((obj.bytes 64 (obj.length 1)).toByteArray).data.toList = _
    rw [List.toList_data_toByteArray]
    decide +kernel
  unfold compiled candidate
  rw [eq]

private def payload := (text.data.toList.drop 83).take 280

private theorem recovered :
    Dynamic.recover candidate.code candidate.entries (source.imports.length+0) fn.numParams =
      (7, payload) := by
  simp only [Dynamic.recover, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop]
  decide +kernel

private theorem frame :
    checkFlow candidate.code candidate.entries (source.imports.length+0)
      fn.numParams 7 payload (fn.numParams + fn.locals.length) = true := by
  simp only [checkFlow, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  decide +kernel

private theorem checked : (Control.inspectRoute source candidate 0 fn).isSome = true := by
  simp only [Control.inspectRoute, recovered, frame]
  decide +kernel

theorem certified : Object.compileChecked wasm = .ok obj.contents := by
  refine (Object.checked_eq decoded image).mpr ⟨exact_object, ?_⟩
  change compiled.checkExecution source = true
  rw [same, Image.checkExecution]
  have valid : Control.allBodies source candidate = true := by
    change ((candidate.verifyCall source 0 fn ||
      (Control.inspectRoute source candidate 0 fn).isSome) && true) = true
    rw [checked, Bool.or_true]
    rfl
  change (true && ((candidate.verifyCall source 0 fn || candidate.fallback source 0 fn)
    && true)) = true
  rw [Image.fallback, ite_eq_right (show Typed.useScalar source fn ≠ true by decide),
    ite_eq_left recursive_path, valid, Bool.or_true]
  rfl

theorem installed : ∃ code, locate obj exe .code = some code ∧
    Implements source compiled exe code 0 fn (.descendants (Control.sites fn) Control.Depth.limit) := by
  obtain ⟨_, entries, code, table, loc, calls⟩ :=
    files.checked_implements (by decide +kernel) certified
  have entry : obj.entries = some #[0] := by decide +kernel
  rw [entry] at table
  cases table
  have call : Implements source compiled exe code 0 fn (storage source compiled 0 fn) :=
    calls 0 fn rfl
  have stack : compiled.verifyCall source 0 fn = false := by
    rw [same]
    decide +kernel
  simp only [storage, show Typed.useScalar source fn = false by decide, Bool.false_and,
    Bool.false_eq_true, recursive_path, stack, Bool.not_false, Bool.and_self,
    ↓reduceIte] at call
  exact ⟨code, loc, call⟩

/-- Each recursive branch consumes two units of interpreter fuel. This
bound is sufficient for the reservation, including the final base case. -/
def depth (ws : Words) := 2*(ws 0).toNat+2

theorem correct :
    Encoding.decode wasm = .ok source ∧ source.findExport "recAdd" = some 0 ∧
    Object.compileObject wasm = .ok obj.contents ∧
    Object.compileChecked wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    ∃ code, locate obj exe .code = some code ∧
      let size := readWord obj.text 34
      let charge := readWord obj.text 1
      RejectsLinked exe code obj.text.size size charge ∧
      ∀ args, WordResult source 0 3 args (answer args) ∧
        Continues source 0 3 args (answer args) ∧
        ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
          {sp base low p q balance : U64} {caller scratch : Words},
          MappedCall exe code obj.text.size size (size/8) X a v start count sp base p q
            balance caller args scratch →
          Control.Available source ⟨obj.text, #[0]⟩ exe code X v start base low p
            (balance - Bits.ofNat 64 charge) (Control.sites fn) (.limit (depth args)) →
          start+obj.text.size ≤ low.toNat → low.toNat ≤ base.toNat →
          (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
          Budget.restartSafe X.config → charge ≤ balance.toNat → 3 ≤ count →
          ∀ {Q : IntRegs → MachineView → Prop},
            (∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance low sp count
              args (answer args) b w → Path X Q b w) →
            Path X Q a v := by
  obtain ⟨code, loc, bound⟩ := installed
  have frame := bound
  obtain ⟨off, entry, reject, _⟩ := frame
  change some 0 = some off at entry
  cases entry
  change RejectsLinked exe code obj.text.size (readWord obj.text 34) (readWord obj.text 1) at reject
  refine ⟨decoded, rfl, exact_object, certified, files, code, loc, reject, ?_⟩
  intro args
  have src := result args
  refine ⟨src, src.continues (fn := fn) rfl rfl rfl, ?_⟩
  intro X a v start count sp base low p q balance caller scratch init av below deep vec
    policy paid room Q next
  have success : Wasm.run (depth args) source 0 (source.initialStore : Store Unit)
      (arguments 3 args).reverse {} = .Success [.i64 (answer args)] source.initialStore := by
    have invocation := run (source.initialStore : Store Unit) {} 0 (args 0).toNat
      (args 0) (args 1) (args 2) (Nat.le_refl _)
    rw [Nat.zero_add] at invocation
    exact invocation
  exact bound.then_run (off := 0) (base := start) (args := args) rfl success
    init av below deep vec policy paid room (by omega) next

#print axioms decoded
#print axioms image
#print axioms exact_object
#print axioms execution
#print axioms certified
#print axioms installed
#print axioms correct

end LeanExe.X86.RecAdd
