module

public import DirectX86.Scratch

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot

def setTrapOK (code : List Byte) (x : UInt64) :=
  checkFill code 0 0 (.literal x) &&
  Global.setOK code 18 0 0 &&
  Copy.exitOK code 38 5 (imm .rax 1)

theorem setTrap {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {st : Wasm.Store α} {v : MachineView} {start size : Nat} {code : List Byte}
    {old new : UInt64} (placed : Placed s m im) (data : Data m X s.instancePtr st v s.budget)
    (head : st.globals.globals[0]? = some (.i64 old)) (f : StackMap s size) (room : 0 < size/8)
    (text : start + code.length ≤ s.code + im.code.size) (ok : setTrapOK code new = true) :
    Body X f start code s.outputs 1 (fun w => tableCell s X w new) 7 v := by
  simp only [setTrapOK, Bool.and_eq_true] at ok
  obtain ⟨⟨fill, set⟩, exit⟩ := ok
  intro ws a w live
  refine (fillDF (arg := .literal new) live.atPC trivial room fill).bind ?_
  intro b u loaded
  have writes := Scratch.localWrites live loaded
  have phys := placed.table ((loaded.2.1 _ (by decide) (by decide)).trans live.instanceReg) data writes
  obtain ⟨cells, remote⟩ := placed.tableCell data head text writes loaded.1
  have sep := remote.separate f
  rw [← show addr s.instancePtr.globals 0 = s.instancePtr.globals by simp [addr, disp, Bits.ofNat]] at sep
  refine (Global.setWord loaded.1 phys cells (by decide : 0 < 1) room sep set).bind ?_
  rintro c t ⟨after, saved, same, post, out⟩
  refine (Copy.exitToRefund after (Copy.statusDF 1) exit).mono ?_
  rintro d z ⟨last, kept, df, result, rfl⟩
  refine leave live last ((loaded.2.1.trans saved).trans kept)
    (df.trans (same.trans loaded.2.2.1)) result ?_ ?_
  · exact ((scratchWrites (f := f) loaded.2.2.2).weaken fun _ e => .inl e).trans
      ((writeFirst (s := s) out).weaken fun _ e => .inr (.inl e))
  · exact firstCell post (by decide)

#print axioms setTrap

end LeanExe.X86.Execution
