import DirectX86.CompiledFrame
import DirectX86.DetPlusInvoke
import DirectX86.DetPlusObject
import DirectX86.DetPlusInput

namespace LeanExe.X86.DetPlus
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem specialize {obj exe : Disk} (files : Artifacts wasm source obj exe)
    (compiled : Object.compileObject wasm = .ok obj.contents)
    (generatedImage : compile source = .ok ⟨obj.text, #[0,305]⟩)
    (bytes : readWord obj.text 34 = 56) (funds : readWord obj.text 1 = 80) :
    ∃ pos, locate obj exe .code = some pos ∧ RunsLinked exe pos 305 56 80 4 7 46 source 0 := by
  obtain ⟨pos, off, loc, entry, _, _, _, _, _, complete⟩ :=
    files.compiled_call compiled generatedImage (i := 0) (fn := Det.fn) (t := Det.expression)
      rfl rfl rfl
  change some 0 = some off at entry
  cases entry
  change RunsLinked exe pos 305 (readWord obj.text 34) (readWord obj.text 1) 4
    (readWord obj.text 34 / 8) 46 source 0 at complete
  rw [bytes, funds] at complete
  exact ⟨pos, loc, complete⟩

theorem callee :
    ∃ pos, locate obj exe .code = some pos ∧ RunsLinked exe pos 305 56 80 4 7 46 source 0 :=
  specialize files exact_object image (by decide +kernel) (by decide +kernel)

#print axioms callee

open _root_.X86 _root_.X86.User _root_.X86.Demo LeanExe.X86.Dispatch LeanExe.X86.Slot

private def checkBody (o e : Disk) : Bool :=
  match locate o e .code with
  | none => false
  | some pos => o.length 1 == 596 && e.codeSlice (pos+403) 133 == body

private theorem installed {o e : Disk} {pos : Nat} (loc : locate o e .code = some pos)
    (ok : checkBody o e = true) : o.length 1 = 596 ∧ e.codeSlice (pos+403) 133 = body := by
  simpa only [checkBody, loc, Bool.and_eq_true, beq_iff_eq] using ok

/-- All input words, arbitrary inactive slots and a live operand under
the call arguments. The interval begins after the wrapper's incoming
copies and ends just before the outgoing copy. -/
theorem native_body :
    Object.compileObject wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    source.findExport "detPlusOne" = some 1 ∧
    ∃ pos, locate obj exe .code = some pos ∧ obj.length 1 = 596 ∧
      exe.codeSlice (pos+403) 133 = body ∧
      ∀ ws : Words,
        after (loaded ws) 4 = 1 + (ws 0 * ws 3 - ws 1 * ws 2) ∧
        (∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
          Wasm.run (fuel+2) source 1 st [.i64 (ws 3), .i64 (ws 2), .i64 (ws 1), .i64 (ws 0)] env =
            .Success [.i64 (after (loaded ws) 4)] st) ∧
        ∀ (X : Setting) (a : IntRegs) (v : MachineView) (base : Nat)
          (sp frame p balance : U64) (saves scratch : Words),
          a.rip = pc (base+403) 0 → base+596 < 2^47 →
          CallerFrame X a v (base+403) 9 5 4 (exe.codeSlice (pos+403) 133) ws p frame →
          PreparedCall exe pos 305 56 7 X (prepare a 5) v base 4 sp frame p
            (addr (a.gpr.get .rsp) 5) balance saves (fromSlot ws 5) scratch →
          Budget.restartSafe X.config → 80 ≤ balance.toNat →
          Reaches X (Done X a v base (loaded ws) p balance frame) 65 a v := by
  obtain ⟨pos, loc, invoke⟩ := callee
  obtain ⟨size, text⟩ := installed loc (by decide +kernel)
  refine ⟨exact_object, files, rfl, pos, loc, size, text, fun ws => ⟨rfl, ?_, ?_⟩⟩
  · exact fun fuel st env => run (ws 0) (ws 1) (ws 2) (ws 3) fuel st env
  · rw [text]
    exact fun _ _ _ _ _ _ _ _ _ _ start fits context ready policy funds =>
      body_run invoke start fits context ready policy funds

#print axioms native_body

private theorem wrapper_frame {o e : Disk} {pos : Nat} (loc : locate o e .code = some pos)
    (installedFiles : Artifacts wasm source o e)
    (compiled : compile source = .ok ⟨o.text, #[0,305]⟩)
    (len : o.length 1 = 596) (size : readWord o.text 339 = 72)
    (charge : readWord o.text 306 = 96) :
    FrameContract wrapper (extraWords source 1 wrapper) 72 96 (e.bytes (pos+305) 17)
      (e.bytes (pos+322) 21) (e.bytes (pos+575) 21) ∧
    RejectsLinked e (pos+305) 291 72 96 := by
  obtain ⟨code, off, here, entry, _, _, result⟩ :=
    installedFiles.compiled_frame compiled (i := 1) (fn := wrapper) rfl
  rw [loc] at here
  cases here
  change some 305 = some off at entry
  cases entry
  change FrameContract wrapper (extraWords source 1 wrapper)
      (readWord o.text 339) (readWord o.text 306) (e.bytes (pos+305) 17)
      (e.bytes (pos+322) 21) (e.bytes (pos+(o.length 1-21)) 21) ∧
    RejectsLinked e (pos+305) (o.length 1-305) (readWord o.text 339) (readWord o.text 306) at result
  rw [size, charge, len] at result
  exact result


private theorem callee_reject {o e : Disk} {pos : Nat} (loc : locate o e .code = some pos)
    (installedFiles : Artifacts wasm source o e)
    (compiled : compile source = .ok ⟨o.text, #[0,305]⟩)
    (size : readWord o.text 34 = 56) (charge : readWord o.text 1 = 80) :
    RejectsLinked e pos 305 56 80 := by
  obtain ⟨code, off, here, entry, _, _, _, short⟩ :=
    installedFiles.compiled_frame compiled (i := 0) (fn := Det.fn) rfl
  rw [loc] at here
  cases here
  change some 0 = some off at entry
  cases entry
  change RejectsLinked e pos 305 (readWord o.text 34) (readWord o.text 1) at short
  rw [size, charge] at short
  exact short

private def checkWindow (o e : Disk) : Bool :=
  match locate o e .code with
  | none => false
  | some pos => e.codeSlice (pos+343) (Copy.window 4 payload).length == Copy.window 4 payload

private theorem fullWindow {o e : Disk} {pos : Nat} (loc : locate o e .code = some pos)
    (ok : checkWindow o e = true) :
    e.codeSlice (pos+343) (Copy.window 4 payload).length = Copy.window 4 payload := by
  simpa only [checkWindow, loc, beq_iff_eq] using ok

/-- The outer function, from ABI entry through the final return to the
original caller. The two allocated frames have disjoint stack ranges. -/
theorem native_call :
    Object.compileObject wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    source.findExport "detPlusOne" = some 1 ∧
    ∃ pos, locate obj exe .code = some pos ∧ RejectsLinked exe (pos+305) 291 72 96 ∧
      ∀ args : Words,
        (∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
          Wasm.run (fuel+2) source 1 st
            [.i64 (args 3), .i64 (args 2), .i64 (args 1), .i64 (args 0)] env =
            .Success [.i64 (answer args)] st) ∧
        ∀ (X : Setting) (a : IntRegs) (v : MachineView) (base m : Nat)
          (sp bp innerSp low p q balance : U64) (caller scratch saves temp : Words),
          MappedCall exe (pos+305) 291 72 9 X a v (base+305) m sp bp p q balance
            caller args scratch →
          Subframe exe pos 305 56 7 X v base innerSp low bp p saves temp →
          base+596 ≤ low.toNat →
          (q.toNat + 8*m ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
          Budget.restartSafe X.config → 4 ≤ m →
          (176 ≤ balance.toNat → Reaches X (Copy.Success X a v (caller 2).toBitVec p q balance low sp m args
            (answer args)) 91 a v) ∧
          (96 ≤ balance.toNat → balance.toNat < 176 →
            Reaches X (fun b w =>
              Copy.Failure X a v (caller 2).toBitVec 4 p balance low sp b w ∧
              Cells X (base+305) (exe.codeSlice (pos+305) 291) q m args w) 42 a v) := by
  obtain ⟨pos, loc, innerCall⟩ := callee
  obtain ⟨outer, short⟩ := wrapper_frame loc files image
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have bytes := fullWindow loc (by decide +kernel)
  refine ⟨exact_object, files, rfl, pos, loc, short, fun args => ⟨?_, ?_⟩⟩
  · exact fun fuel st env => run (args 0) (args 1) (args 2) (args 3) fuel st env
  · intro X a v base m sp bp innerSp low p q balance caller scratch saves temp
      setup deeper before vector policy count
    constructor
    · exact fun enough => invoke innerCall outer bytes setup deeper before vector policy enough count
    · intro paid insufficientFunds
      have rejected : RejectsLinked exe pos 305 56 80 :=
        callee_reject loc files image (by decide +kernel) (by decide +kernel)
      refine (decline rejected outer bytes setup deeper before policy paid insufficientFunds count).mono ?_
      intro b w failed
      have mem := failed.2.2.2.2.2.2.2
      refine ⟨failed, mem.cells setup.vector ?_ ?_ (by omega) setup.vectorField⟩
      · rw [Disk.codeSliceLength]; exact before
      · rw [Disk.codeSliceLength]; exact setup.codeField

#print axioms native_call

end LeanExe.X86.DetPlus
