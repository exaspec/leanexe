import DirectX86.ControlSimulation
import DirectX86.LoopCallRoute

/-! The generic compiler rule handles the unmodified two-function file.
This proof does not import the example-specific native body proof. -/

set_option Elab.async false

open X86 X86.Demo
open X86.User hiding Image
namespace LeanExe.X86.LoopCall
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop
open LeanExe.X86.Dispatch Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

theorem installed {e : Disk} (files : Artifacts wasm source obj e) :
    ∃ pos, locate obj e .code = some pos ∧
      Implements source compiled e pos 1 fn (.descendants (Control.sites fn) (fun _ => .unlimited)) := by
  obtain ⟨_, entries, pos, tab, loc, calls⟩ :=
    files.checked_implements (by decide +kernel) certified
  have table : obj.entries = some #[0,185] := by decide +kernel
  rw [table] at tab
  cases tab
  have call : Implements source compiled e pos 1 fn (storage source compiled 1 fn) :=
    calls 1 fn rfl
  have directGraph : Control.recursive source fn = false := by decide +kernel
  rw [storage, show Typed.useScalar source fn = false by decide, Bool.false_and,
    ite_eq_right Bool.false_ne_true, directGraph, Bool.false_and, ite_eq_right Bool.false_ne_true,
    combined, routed, Bool.not_false, Bool.and_self, ite_eq_left rfl] at call
  exact ⟨pos, loc, call⟩

def answer (ws : Words) : UInt64 := ws 2 + ws 0 * ws 1

theorem result (ws : Words) : WordResult source 1 3 ws (answer ws) :=
  ⟨(ws 0).toNat+3, fun fuel st host =>
    LoopCall.run st host (fuel+(ws 0).toNat) (ws 0) (ws 1) (ws 2) (by omega)⟩

theorem correct :
    Encoding.decode wasm = .ok source ∧ source.findExport "loopCall" = some 1 ∧
    Object.compileObject wasm = .ok obj.contents ∧
    Object.compileChecked wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    ∃ code, locate obj exe .code = some code ∧
      let size := readWord obj.text (185+34)
      let charge := readWord obj.text (185+1)
      RejectsLinked exe (code+185) (obj.text.size-185) size charge ∧
      ∀ args, WordResult source 1 3 args (answer args) ∧
        Continues source 1 3 args (answer args) ∧
        ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
          {sp base low p q balance : U64} {caller scratch : Words},
          MappedCall exe (code+185) (obj.text.size-185) size (size/8) X a v (start+185) count sp base p q
            balance caller args scratch →
          Control.Available source compiled exe code X v start base low p
            (balance - Bits.ofNat 64 charge) (Control.sites fn) →
          start+obj.text.size ≤ low.toNat → low.toNat ≤ base.toNat →
          (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
          Budget.restartSafe X.config → charge ≤ balance.toNat → 3 ≤ count →
          ∀ {Q : IntRegs → MachineView → Prop},
            (∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance low sp count
              args (answer args) b w → Path X Q b w) →
            Path X Q a v := by
  obtain ⟨code, loc, simulation⟩ := installed files
  have installedFrame := simulation
  obtain ⟨off, entry, reject, _⟩ := installedFrame
  change some 185 = some off at entry
  cases entry
  refine ⟨decoded, rfl, exact_object, certified, files, code, loc, reject, ?_⟩
  intro args
  have src := result args
  refine ⟨src, src.continues (fn := fn) rfl rfl rfl, ?_⟩
  intro X a v start count sp base low p q balance caller scratch init av below depth vec
    policy paid room Q next
  obtain ⟨fuel, enough⟩ := src
  exact simulation.then_run (off := 185) (base := start) (args := args) rfl
    (enough 0 (source.initialStore : Store Unit) {})
    init av below depth vec policy paid room (by omega) next

#print axioms certified
#print axioms installed
#print axioms result
#print axioms correct

end LeanExe.X86.LoopCall
