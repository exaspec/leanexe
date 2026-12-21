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

private theorem trapCharge : readWord obj.text (3005+1) = 32 := by
  rw [Disk.text_word]
  decide +kernel

private theorem touchCharge : readWord obj.text (884+1) = 48 := by
  rw [Disk.text_word]
  decide +kernel

private theorem trapRoom : 0 < readWord obj.text (3005+34) / 8 := by
  rw [Disk.text_word]
  decide +kernel

private theorem touchRoom : 2 < readWord obj.text (884+34) / 8 := by
  rw [Disk.text_word]
  decide +kernel

private theorem trapMatch :
    setTrapOK (bodyCode ⟨obj.text, image_entries⟩ 3005 3139) 77 = true := by
  rw [Disk.text_body]
  decide +kernel

private theorem touchMatch :
    touchOK (bodyCode ⟨obj.text, image_entries⟩ 884 1112) = true := by
  rw [Disk.text_body]
  decide +kernel

private theorem body_entries : Entries ⟨obj.text, image_entries⟩ 3005 884 :=
  Entries.of_offsets (stop := 3139) (next := 1112) image
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    trapCharge touchCharge trapRoom touchRoom trapMatch touchMatch

theorem installed_entries : Entries installed 3005 884 :=
  Eq.mpr (congrArg (fun im => Entries im 3005 884)
    (files.linkedImage_eq image_entries_eq)) body_entries

variable {α : Type} {s : Site} {st : Wasm.Store α} {X : _root_.X86.Demo.Setting}
    {h : Host α} {old : UInt64} {rest : List Wasm.Value} {x : Machine}

theorem observe77
    (stable : h.stable X)
    (start : Start sample installed X (nullSite s) h 15 (counter st old rest) [] x)
    (rip : x.a.rip = Dispatch.pc s.code 3005) (enough : 48 ≤ s.budget.toNat)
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
        (Returned sample installed X s h (reenter s 884 x y) (counter st 77 rest) 0 [.i64 77])
        [] (reenter s 884 x y)) [] x := by
  refine ⟨exact_object, fun n => trap_run n h.env st old rest, fun n => touch_run n h.env st 77 rest 0, ?_⟩
  have run := installed_entries.repeatCall (delta := 0) stable start rip (by omega) placed count away arg
  simp only [touchResult, ite_eq_left enough] at run
  exact run

theorem insufficient
    (start : Start sample installed X (nullSite s) h 15 (counter st old rest) [] x)
    (rip : x.a.rip = Dispatch.pc s.code 3005) (short : s.budget.toNat < 32) :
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
