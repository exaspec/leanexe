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

end LeanExe.X86.DetPlus
