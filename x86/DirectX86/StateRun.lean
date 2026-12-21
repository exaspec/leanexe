import DirectX86.StateImage
import DirectX86.StateRepeat
import DirectX86.StateSimulation
import DirectX86.LinkedImage

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace LeanExe.X86.StateModule
open Link Native Execution

def installed := linkedImage obj exe

def trapOffset := image_entries[15]'(by decide +kernel)
def touchOffset := image_entries[6]'(by decide +kernel)

private def trapEnd := image_entries[16]'(by decide +kernel)
private def touchEnd := image_entries[7]'(by decide +kernel)

private theorem trapCharge : readWord obj.text (trapOffset+1) = 32 := by
  rw [Disk.text_word]
  decide +kernel

private theorem touchCharge : readWord obj.text (touchOffset+1) = 48 := by
  rw [Disk.text_word]
  decide +kernel

private theorem trapRoom : 0 < readWord obj.text (trapOffset+34) / 8 := by
  rw [Disk.text_word]
  decide +kernel

private theorem touchRoom : 2 < readWord obj.text (touchOffset+34) / 8 := by
  rw [Disk.text_word]
  decide +kernel

private theorem trapMatch :
    setTrapOK (bodyCode ⟨obj.text, image_entries⟩ trapOffset trapEnd) 77 = true := by
  rw [Disk.text_body]
  decide +kernel

private theorem touchMatch :
    touchOK (bodyCode ⟨obj.text, image_entries⟩ touchOffset touchEnd) = true := by
  rw [Disk.text_body]
  decide +kernel

private theorem body_entries : Entries ⟨obj.text, image_entries⟩ trapOffset touchOffset :=
  Entries.of_offsets (stop := trapEnd) (next := touchEnd) image
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    trapCharge touchCharge trapRoom touchRoom trapMatch touchMatch

theorem installed_entries : Entries installed trapOffset touchOffset :=
  Eq.mpr (congrArg (fun im => Entries im trapOffset touchOffset)
    (files.linkedImage_eq image_entries_eq)) body_entries

variable {α : Type} {s : Site} {st : Wasm.Store α} {X : _root_.X86.Demo.Setting}
    {h : Host α} {old : UInt64} {rest : List Wasm.Value} {x : Machine}

theorem observe77
    (stable : h.stable X)
    (start : Start sample installed X (nullSite s) h 15 (counter st old rest) [] x)
    (rip : x.a.rip = Dispatch.pc s.code trapOffset) (enough : 48 ≤ s.budget.toNat)
    (space : 48 ≤ s.stackBytes)
    (placed : Placed s sample installed) (count : s.count = 1) (away : PrivateDisjoint h s.args)
    (arg : Execution.word X x.v s.vector.toNat 0) :
    Object.compileObject wasm = .ok obj.contents ∧
    (∀ fuel, Wasm.run (fuel+1) sample 15 (counter st old rest) [] h.env =
      .Trap (counter st 77 rest) "unreachable") ∧
    (∀ fuel, Wasm.run (fuel+1) sample 6 (counter st 77 rest) [.i64 0] h.env =
      .Success [.i64 77] (counter st 77 rest)) ∧
    Runs X (callback sample installed X (nullSite s) h) (fun y =>
      Returned sample installed X (nullSite s) h x (counter st 77 rest) 1 [] y ∧
      Runs X (callback sample installed X s h)
        (Returned sample installed X s h (reenter s touchOffset x y) (counter st 77 rest) 0 [.i64 77])
        [] (reenter s touchOffset x y)) [] x := by
  refine ⟨exact_object, fun n => trap_run n h.env st old rest, fun n => touch_run n h.env st 77 rest 0, ?_⟩
  have run := installed_entries.repeatCall (delta := 0) stable start rip (by omega) (by omega) placed count away arg
  simp only [touchResult, ite_eq_left enough] at run
  exact run

theorem insufficient
    (start : Start sample installed X (nullSite s) h 15 (counter st old rest) [] x)
    (rip : x.a.rip = Dispatch.pc s.code trapOffset) (short : s.budget.toNat < 32) :
    Runs X (callback sample installed X (nullSite s) h)
      (Returned sample installed X (nullSite s) h x (counter st old rest) 4 []) [] x :=
  installed_entries.reject start rip short

theorem counter_definitions :
    DefinedCorrect sample installed 12 trap ∧ DefinedCorrect sample installed 3 touch :=
  installed_entries.definitions

#print axioms counter_definitions
#print axioms installed_entries
#print axioms observe77
#print axioms insufficient

end LeanExe.X86.StateModule
