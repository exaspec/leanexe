import DirectX86.ControlStream
import DirectX86.ResetSumObject

/-! The generic compiler rule handles the unmodified two-function file.
This proof does not import the example-specific native body proof. -/

set_option Elab.async false

open X86 X86.Demo
open X86.User hiding Image
namespace LeanExe.X86.ResetSum
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop
open LeanExe.X86.Dispatch Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

def compiled : Image := ⟨obj.text, #[0,206]⟩

-- Check the section witness independently against the object. Literal
-- bytes avoid reconstructing the entire section during each read.
private def text := binary_file% "../../build/x86/reset-sum/text.bin"
private def candidate : Image := ⟨text, #[0,206]⟩

private theorem same : compiled = candidate := by
  have eq : obj.text = text := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change ((obj.bytes 64 (obj.length 1)).toByteArray).data.toList = _
    rw [List.toList_data_toByteArray]
    decide +kernel
  unfold compiled candidate
  rw [eq]

private theorem child : candidate.fallback source 0 add = true := by decide +kernel

private theorem caller : candidate.fallback source 1 fn = true := by decide +kernel

theorem certified : Object.compileChecked wasm = .ok obj.contents := by
  refine (Object.checked_eq decoded image).mpr ⟨exact_object, ?_⟩
  change compiled.checkExecution source = true
  rw [same, Image.checkExecution]
  change (true && [(add, 0), (fn, 1)].all
    (fun (fn, i) => candidate.verifyCall source i fn || candidate.fallback source i fn)) = true
  simp only [List.all_cons, child, caller, Bool.or_true, List.all_nil, Bool.and_self]

abbrev plan : Storage :=
  .descendants (fn.body ++ Control.sites fn) (fun _ => .unlimited)

theorem installed :
    ∃ pos, locate obj exe .code = some pos ∧ Implements source compiled exe pos 1 fn plan .typed := by
  obtain ⟨_, entries, pos, tab, loc, calls⟩ :=
    files.checked_implements (by decide +kernel) certified
  have table : obj.entries = some #[0,206] := by decide +kernel
  rw [table] at tab
  cases tab
  have call : Implements source compiled exe pos 1 fn (storage source compiled 1 fn)
      (convention source compiled 1 fn) := calls 1 fn rfl
  have stack : compiled.verifyCall source 1 fn = false := by rw [same]; decide +kernel
  have typed : Typed.useScalar source fn = true := by decide +kernel
  have has : (Typed.transfers fn || Typed.calls fn) = true := by decide +kernel
  have bounded : Typed.needsDepth source fn = false := by decide +kernel
  simp only [storage, convention, stack, typed, has, bounded, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte] at call
  exact ⟨pos, loc, call⟩

abbrev Row := UInt64 × UInt64

def inputs (s : UInt64) (r : Row) : Words
  | 0 => r.1
  | 1 => r.2
  | _ => s

def step (s : UInt64) (r : Row) : UInt64 :=
  ((if low32 r.1 = 0 then low32 s else 0) + low32 r.2).toUInt64

def fuel (_ : UInt64) (_ : Row) : Nat := 3

theorem row (s : UInt64) (r : Row) :
    Invocation .typed source (source.imports.length+1) fn (source.initialStore : Store Unit)
      {} (fuel s r) (inputs s r) (step s r) := by
  refine ⟨.i32 (answer (inputs s r)), rfl, ?_⟩
  have h := eval (inputs s r) 0 (source.initialStore : Store Unit) {} []
  rwa [List.append_nil] at h

theorem running_sum :
    Encoding.decode wasm = .ok source ∧ source.findExport "resetSum" = some 1 ∧
    Object.compileObject wasm = .ok obj.contents ∧
    Object.compileChecked wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    ∃ code, locate obj exe .code = some code ∧
      RejectsLinked exe (code+206) (obj.text.size-206)
        (readWord obj.text (206+34)) (readWord obj.text (206+1)) ∧
      ∀ s xs, RunsRows source compiled exe code 1 fn plan 206 inputs fuel s xs (totals step s xs) ∧
        (totals step s xs).length = xs.length ∧
        ∀ i, i < xs.length →
          (totals step s xs)[i]? = some ((xs.take (i+1)).foldl step s) := by
  obtain ⟨pos, loc, h⟩ := installed
  have frame := h
  obtain ⟨off, entry, reject, _⟩ := frame
  change some 206 = some off at entry
  cases entry
  exact ⟨decoded, rfl, exact_object, certified, files, pos, loc,
    reject, fun s xs => ⟨h.streamAs (off := 206) rfl inputs fuel step row s xs,
      totals_length step s xs, totals_prefix step s xs⟩⟩

#print axioms certified
#print axioms installed
#print axioms running_sum

end LeanExe.X86.ResetSum
