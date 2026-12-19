import DirectX86.DetBody
import DirectX86.ImageProof
import DirectX86.StackArtifact
import LeanExe.Pipeline.FileBytes

/-! An unconditional compiler-to-object equality. The image check covers
all bytes of the text, including code outside the stack body. -/

namespace LeanExe.X86.Det
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def wasm := binary_file% "../../build/x86/det/det.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/det/det.o", file_size% "build/x86/det/det.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/det/det", file_size% "build/x86/det/det"⟩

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

/-- The generic expression certificate recovers the linked interval
without any determinant-specific byte offset. -/
theorem certified : StackArtifact wasm source obj exe 0 fn 4 7 expression :=
  files.stack_function exact_object (Budget.guarded files (by decide +kernel))
    rfl ⟨rfl, rfl, rfl, certificate.1.symm⟩ stack_path (by decide +kernel)

#print axioms certified

def placed (obj exe : Disk) : Bool :=
  match locate obj exe .code with
  | none => false
  | some pos =>
    obj.length 1 == 305 && exe.read (pos+1) 4 == 80 && exe.read (pos+34) 4 == 56 &&
      exe.agrees (pos+98) 147 code.toByteArray

theorem body_bytes {o e : Disk} {pos : Nat} (found : locate o e .code = some pos)
    (ok : placed o e = true) :
    o.length 1 = 305 ∧ e.read (pos+1) 4 = 80 ∧ e.read (pos+34) 4 = 56 ∧
      code = e.bytes (pos+98) 147 := by
  simp only [placed, found, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨len, charge⟩, size⟩, same⟩ := ok
  have bytes := Disk.agrees_bytes same
  rw [List.toList_data_toByteArray] at bytes
  exact ⟨len, charge, size, bytes⟩

/-- The general compiler's exact output and the complete stack body
starting just after the parameter copy. Scratch words are arbitrary. -/
theorem correct :
    Encoding.decode wasm = .ok source ∧ source.findExport "det" = some 0 ∧
    selected source 0 fn.numParams = none ∧
    Object.compileObject wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    Budget.Guarded source obj exe ∧
    ∃ pos, locate obj exe .code = some pos ∧ obj.length 1 = 305 ∧
      exe.read (pos+1) 4 = 80 ∧ exe.read (pos+34) 4 = 56 ∧
      ∀ ws : Slot.Words,
        (output ws).words 4 = ws 0 * ws 3 - ws 1 * ws 2 ∧
        (∀ f : Frame, f.locals = fn.params →
          Slot.Segment (context f ws) (input ws) (output ws) fn.body (exe.bytes (pos+98) 147) 7 20) ∧
        ∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
          Wasm.run (fuel+1) source 0 st [.i64 (ws 3), .i64 (ws 2), .i64 (ws 1), .i64 (ws 0)] env =
            .Success [.i64 (ws 0 * ws 3 - ws 1 * ws 2)] st := by
  obtain ⟨pos, found, _⟩ := linked.1.bytes
  obtain ⟨len, charge, size, bytes⟩ := body_bytes found (by decide +kernel)
  refine ⟨decoded, rfl, stack_path, exact_object, files, Budget.guarded files (by decide +kernel),
    pos, found, len, charge, size, fun ws => ⟨saved ws, ?_, fun fuel st env =>
      run (ws 0) (ws 1) (ws 2) (ws 3) fuel st env⟩⟩
  intro f locals
  rw [← bytes]
  exact segment f locals ws

/-- Project the stack simulation into a ready-to-use machine rule. The
callee's label numbers are irrelevant to the straight-line computation. -/
theorem computes :
    ∃ pos, locate obj exe .code = some pos ∧
      ∀ ws : Slot.Words,
        Slot.Interval 7 ws (output ws).words (exe.bytes (pos+98) 147) 20 ∧
        ∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
          Wasm.run (fuel+1) source 0 st [.i64 (ws 3), .i64 (ws 2), .i64 (ws 1), .i64 (ws 0)] env =
            .Success [.i64 ((output ws).words 4)] st := by
  obtain ⟨_, _, _, _, _, _, pos, found, _, _, _, result⟩ := correct
  refine ⟨pos, found, fun ws => ?_⟩
  obtain ⟨word, body, wasmRun⟩ := result ws
  let f : Frame := ⟨0, 0, 0, 0, 0, 0, fn.params, fn.results⟩
  refine ⟨(body f rfl).native, fun fuel st env => ?_⟩
  rw [word]
  exact wasmRun fuel st env

#print axioms computes

#print axioms exact_object
#print axioms correct

end LeanExe.X86.Det
