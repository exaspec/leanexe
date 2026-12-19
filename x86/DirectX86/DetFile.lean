import DirectX86.DetBody
import DirectX86.ImageProof
import DirectX86.CompiledFrame
import LeanExe.Pipeline.FileBytes

/-! An unconditional compiler-to-object equality. The image check covers
all bytes of the text, including code outside the stack body. -/

namespace LeanExe.X86.Det
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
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

/-- The linked bytes implement the entire call through RET, including
eight argument-copy instructions, twenty body instructions and four
result instructions between the nine entry and five exit instructions. -/
theorem linked_call :
    ∃ pos, locate obj exe .code = some pos ∧ RunsLinked exe pos 305 56 80 4 7 46 source 0 := by
  obtain ⟨pos, off, loc, entry, _, _, _, _, _, complete⟩ :=
    files.compiled_call exact_object image (i := 0) (fn := fn) (t := expression) rfl
      stack_path rfl
  change some 0 = some off at entry
  cases entry
  have bytes : readWord obj.text 34 = 56 := by decide +kernel
  have funds : readWord obj.text 1 = 80 := by decide +kernel
  change RunsLinked exe pos 305 (readWord obj.text 34) (readWord obj.text 1) 4
    (readWord obj.text 34 / 8) 46 source 0 at complete
  rw [bytes, funds] at complete
  exact ⟨pos, loc, complete⟩

open _root_.X86 _root_.X86.User _root_.X86.Demo LeanExe.X86.Dispatch

/-- Every possible input and every initial scratch vector. -/
theorem native_determinant :
    Object.compileObject wasm = .ok obj.contents ∧
    ∃ pos, locate obj exe .code = some pos ∧
    ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start m : Nat}
      {sp base p q balance : U64} {caller words scratch : Slot.Words},
      MappedCall exe pos 305 56 7 X a v start m sp base p q balance caller words scratch →
      Budget.restartSafe X.config → 80 ≤ balance.toNat → 4 ≤ m →
      Reaches X (Copy.Success X a v (caller 2).toBitVec p q balance base sp m words
        (words 0 * words 3 - words 1 * words 2)) 46 a v := by
  obtain ⟨pos, loc, complete⟩ := linked_call
  refine ⟨exact_object, pos, loc, ?_⟩
  intro X a v start m sp base p q balance caller words scratch layout policy funds room
  obtain ⟨y, native, wasmRun⟩ := complete layout policy funds room (by omega)
  have same := @wasmRun Unit 0 source.initialStore .empty
  change Wasm.run 1 source 0 source.initialStore
    [.i64 (words 3), .i64 (words 2), .i64 (words 1), .i64 (words 0)]
    (HostEnv.empty (α := Unit)) = .Success [.i64 y] _ at same
  rw [run] at same
  cases same
  exact native

#print axioms linked_call
#print axioms native_determinant

/-- No frame writes or CPU policy assumption on the short-budget path. -/
theorem rejected :
    ∃ pos, locate obj exe .code = some pos ∧
    ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start m : Nat}
      {sp base p q balance : U64} {caller words scratch : Slot.Words},
      MappedCall exe pos 305 56 7 X a v start m sp base p q balance caller words scratch →
      balance.toNat < 80 →
      Reaches X (fun b w => w = v ∧ b.rip = (caller 2).toBitVec ∧
        b.gpr = (a.gpr.set .rax 4).set .rsp (a.gpr.get .rsp + 8)) 5 a v := by
  obtain ⟨pos, off, loc, entry, _, _, _, reject⟩ :=
    files.compiled_frame image (i := 0) (fn := fn) rfl
  change some 0 = some off at entry
  cases entry
  change RejectsLinked exe pos (obj.length 1) (readWord obj.text 34) (readWord obj.text 1) at reject
  rw [show obj.length 1 = 305 by decide +kernel, show readWord obj.text 34 = 56 by decide +kernel,
    show readWord obj.text 1 = 80 by decide +kernel] at reject
  exact ⟨pos, loc, fun layout short => reject layout short⟩

#print axioms rejected

end LeanExe.X86.Det
